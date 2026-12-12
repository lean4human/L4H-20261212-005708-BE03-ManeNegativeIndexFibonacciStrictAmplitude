import Mathlib

open Polynomial
open scoped BigOperators

/--
Backward recurrence at the source index (n = 1 - m).
Adapted from Trureturing, revision 8ff18b5bb20073454eec2875d51f97adc16e5973,
D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.lean.
-/
noncomputable def maneBackwardPolynomial (k m : ℕ) : Polynomial ℤ :=
  if m = 0 then 1
  else if k = 0 ∨ m < k then 0
  else maneBackwardPolynomial k (m - k) -
    ∑ j : Fin (k - 1), X ^ (k - (j.val + 1)) *
      maneBackwardPolynomial k (m - k + (j.val + 1))
termination_by m
decreasing_by
  · omega
  · have hj := Fin.isLt j
    omega

noncomputable def manePolynomial (k : ℕ) (n : ℤ) : Polynomial ℤ :=
  maneBackwardPolynomial k (1 - n).toNat

noncomputable def maneRootAmplitude (k : ℕ) (p : Polynomial ℤ) : ℝ := by
  classical
  exact if p = 0 then 0 else
    sSup ((fun z : ℂ => ‖z‖ ^ k) ''
      {z | z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval z = 0})

def wishpool_target_prop : Prop :=
  ∀ (k q r : ℕ) (n : ℤ),
    3 ≤ k → n < 0 → 1 ≤ r → r < k →
    1 - n = (q : ℤ) * (k : ℤ) + (r : ℤ) →
    k + r + 1 < q →
    maneRootAmplitude k (manePolynomial k n) < (q : ℝ) / (r : ℝ)
