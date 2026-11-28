import OMAStatements.S_oeis_a270008

/-!
# The five formulas for OEIS A270008

The array counts and the generating function are those in Colin Barker's
March 2016 conjectures (https://oeis.org/A270008). The recurrence starts at
n = 8: at n = 7, a(7) = 404 and the homogeneous recurrence gives 403.
The numerator of the published generating function has a nonzero x^7 term.

Rule 5 has a uniform two-cycle after the second update. The argument for
the states also appeared in our proof for the related row sequence A277928.
Counting every cell of the square here and summing over the stages gives
the three closed forms, the recurrence, and the generating function.
-/

namespace A270008Proof

open OMA.S_oeis_a270008

private theorem coord (x : ℤ) : x = -1 ∨ x = 0 ∨ x = 1 ∨
    (x ≠ 0 ∧ x + 1 ≠ 0 ∧ x - 1 ≠ 0) := by omega

private theorem first (x y : ℤ) :
    state 5 1 x y = if x = 0 ∧ y = 0 then false else true := by
  rcases coord x with rfl | rfl | rfl | ⟨hx,hxp,hxm⟩ <;>
    rcases coord y with rfl | rfl | rfl | ⟨hy,hyp,hym⟩ <;>
    norm_num [state, *] <;> rfl

private theorem uniform_succ (t : ℕ) (b : Bool) (h : ∀ x y, state 5 t x y = b)
    (x y : ℤ) : state 5 (t+1) x y = !b := by
  simp only [state, h]
  cases b <;> decide

private theorem second (x y : ℤ) : state 5 2 x y = false := by
  by_cases h : x=0 ∧ y=0
  · obtain ⟨rfl,rfl⟩ := h
    decide +kernel
  · rw [show (2:ℕ)=1+1 by decide, state, first x y, if_neg h]
    generalize state 5 1 (x-1) y = a
    generalize state 5 1 (x+1) y = b
    generalize state 5 1 x (y-1) = c
    generalize state 5 1 x (y+1) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem states (k : ℕ) :
    (∀ x y, state 5 (2*k+2) x y = false) ∧ ∀ x y, state 5 (2*k+3) x y = true := by
  induction k with
  | zero => exact ⟨second, uniform_succ 2 false second⟩
  | succ k ih =>
    have off := uniform_succ (2*k+3) true ih.2
    have on' := uniform_succ (2*k+3+1) false off
    rw [show 2*(k+1)+2 = 2*k+3+1 by omega, show 2*(k+1)+3 = 2*k+3+1+1 by omega]
    exact ⟨by simpa using off, by simpa using on'⟩

private theorem counts (k : ℕ) :
    countOn 5 (2*k+2) = 0 ∧ countOn 5 (2*k+3) = (2*(2*(k:ℤ)+3)+1)^2 := by
  constructor
  · simp [countOn,(states k).1]
  · simp [countOn,(states k).2] <;> ring

private theorem next_sum (n : ℕ) : a (n+1) = a n + countOn 5 (n+1) := by
  exact Finset.sum_range_succ _ _

private theorem values (k : ℕ) :
    (6 * a (2*k+1) = 4*(2*(k:ℤ)+1)^3 + 18*(2*(k:ℤ)+1)^2 + 23*(2*(k:ℤ)+1) + 9) ∧
    (6 * a (2*k+2) = 4*(2*(k:ℤ)+2)^3 + 6*(2*(k:ℤ)+2)^2 - (2*(k:ℤ)+2)) := by
  induction k with
  | zero =>
    have h : a 1 = 9 := by decide +kernel
    have h' : a 2 = 9 := by rw [show (2:ℕ) = 1+1 by decide, next_sum, h, (counts 0).1]; decide
    norm_num [h,h']
  | succ k ih =>
    have ho := next_sum (2*k+2)
    rw [(counts k).2] at ho
    have he := next_sum (2*k+3)
    rw [show 2*k+3+1=2*(k+1)+2 by omega, (counts (k+1)).1, add_zero] at he
    rw [show 2*(k+1)+1=2*k+3 by omega, he]
    push_cast
    constructor <;> linarith [ih.2, congrArg (fun z : ℤ => 6*z) ho]

end A270008Proof

namespace A270008Proof

open OMA.S_oeis_a270008 PowerSeries

-- The coefficient of X^7 in the numerator is 1, so the homogeneous recurrence starts at 8.
set_option maxHeartbeats 3000000 in
theorem corrected (hz : a 0 = 1)
    (ho : ∀ k : ℕ, 6*a (2*k+1) = 4*(2*(k:ℤ)+1)^3 + 18*(2*(k:ℤ)+1)^2 + 23*(2*(k:ℤ)+1)+9)
    (he : ∀ k : ℕ, 6*a (2*k+2) = 4*(2*(k:ℤ)+2)^3 + 6*(2*(k:ℤ)+2)^2 - (2*(k:ℤ)+2)) :
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1)^n + (22 - 24 * (-1)^n) * (n:ℚ) -
      12 * (-2 + (-1)^n) * (n:ℚ)^2 + 8*(n:ℚ)^3)/12) ∧
    (∀ n : ℕ, 0 < n → n%2 = 0 → (a n : ℚ) = (4*(n:ℚ)^3 + 6*(n:ℚ)^2 - (n:ℚ))/6) ∧
    (∀ n : ℕ, 0 < n → n%2 = 1 → (a n : ℚ) = (4*(n:ℚ)^3 + 18*(n:ℚ)^2 + 23*(n:ℚ)+9)/6) ∧
    (∀ n : ℕ, 7 < n → a n = a (n-1) + 3*a (n-2) - 3*a (n-3) - 3*a (n-4) +
      3*a (n-5) + a (n-6) - a (n-7)) ∧
    (mk a * ((1-X)^4*(1+X)^3) = 1+8*X-3*X^2+25*X^3+3*X^4-2*X^5-X^6+X^7) := by
  have val (n : ℕ) (hn : 0 < n) : 6*a n = if n%2=0
      then 4*(n:ℤ)^3+6*(n:ℤ)^2-(n:ℤ) else 4*(n:ℤ)^3+18*(n:ℤ)^2+23*(n:ℤ)+9 := by
    by_cases hp : n%2=0
    · obtain ⟨k,hk⟩ : ∃ k, n=2*k+2 := ⟨(n-2)/2, by omega⟩
      rw [if_pos hp,hk]
      push_cast
      exact he k
    · obtain ⟨k,hk⟩ : ∃ k, n=2*k+1 := ⟨n/2, by omega⟩
      rw [if_neg hp,hk]
      push_cast
      exact ho k
  have evenVal (n : ℕ) (hn : 0<n) (hp : n%2=0) :
      (a n : ℚ) = (4*(n:ℚ)^3+6*(n:ℚ)^2-(n:ℚ))/6 := by
    have h := val n hn
    rw [if_pos hp] at h
    apply (eq_div_iff (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast h
  have oddVal (n : ℕ) (hn : 0<n) (hp : n%2=1) :
      (a n : ℚ) = (4*(n:ℚ)^3+18*(n:ℚ)^2+23*(n:ℚ)+9)/6 := by
    have h := val n hn
    rw [if_neg (by omega)] at h
    apply (eq_div_iff (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast h
  have rec' (n : ℕ) (hn : 7<n) : a n = a (n-1)+3*a (n-2)-3*a (n-3)-3*a (n-4)+
      3*a (n-5)+a (n-6)-a (n-7) := by
    have h0 := val n (by omega)
    have h1 := val (n-1) (by omega)
    have h2 := val (n-2) (by omega)
    have h3 := val (n-3) (by omega)
    have h4 := val (n-4) (by omega)
    have h5 := val (n-5) (by omega)
    have h6 := val (n-6) (by omega)
    have h7 := val (n-7) (by omega)
    by_cases hp : n%2=0 <;>
      simp (disch := omega) only [if_pos, if_neg, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 h7 <;>
      linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
  refine ⟨?_, evenVal, oddVal, rec', ?_⟩
  · intro n hn
    by_cases hp : n%2=0
    · rw [evenVal n hn hp]
      obtain ⟨k,hk⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
      simp [hk,pow_mul]
      ring
    · rw [oddVal n hn (by omega)]
      obtain ⟨k,hk⟩ : ∃ k, n=2*k+1 := ⟨n/2, by omega⟩
      simp [hk,pow_add,pow_mul]
      ring
  · let A := mk a
    change A * _ = _
    rw [show A*((1-X)^4*(1+X)^3) = A-A*X^1-C 3*(A*X^2)+C 3*(A*X^3)+C 3*(A*X^4)-
        C 3*(A*X^5)-A*X^6+A*X^7 by simp only [map_ofNat]; ring,
      show (1+8*X-3*X^2+25*X^3+3*X^4-2*X^5-X^6+X^7 : ℤ⟦X⟧) = C 1*X^0+C 8*X^1-
        C 3*X^2+C 25*X^3+C 3*X^4-C 2*X^5-X^6+X^7 by simp only [map_ofNat, map_one]; ring]
    ext n
    simp only [map_add,map_sub,coeff_C_mul_X_pow,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_C,A,coeff_mk]
    by_cases hn : n ≤ 7
    · have h1 := ho 0
      have h2 := he 0
      have h3 := ho 1
      have h4 := he 1
      have h5 := ho 2
      have h6 := he 2
      have h7 := ho 3
      norm_num at h1 h2 h3 h4 h5 h6 h7
      interval_cases n <;> norm_num [hz] <;> omega
    · simp (disch := omega) only [if_pos,if_neg]
      linarith only [rec' n (by omega)]

end A270008Proof

namespace A270008Proof
open OMA.S_oeis_a270008 PowerSeries

theorem correctedConjectures :
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1) ^ n + (22 - 24 * (-1) ^ n) * (n : ℚ) - 12 * (-2 + (-1) ^ n)
      * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6) ∧
    (∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n
      - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
      1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7) :=
  corrected (by decide +kernel) (fun k => (values k).1) (fun k => (values k).2)

end A270008Proof

#print axioms A270008Proof.correctedConjectures
