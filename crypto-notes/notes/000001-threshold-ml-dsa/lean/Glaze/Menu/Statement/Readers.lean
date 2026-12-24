import Mathlib

/-!
# How many signers must read a proof

A set `S` of `T' ≥ T` parties signs. The proof of signer `j` is
read whole by a set `R` of other signers. A false proof is missed if a coalition of `T - 1` holds `j` and all of `R`.

The set `R` has any distribution `μ` on sets of other signers, so it may be fixed, tossed or secret. That it is drawn apart
from the coalition is the order of the quantifiers: `μ` comes first, and the coalition does not change it. The cap `v` binds
each draw. `MeanClaim` has no cap, and serves sets whose size varies. The count of pairs is for fixed sets alone.

Not in Lean: that a missed proof frees a release, how small the chance of a miss must be, and checks
that several signers share.
-/

noncomputable section

namespace Glaze.Menu

open Finset

variable {N : ℕ}

/-- `C` is a coalition of `T - 1` signers of `S` that holds `j`. -/
def Coalition (S : Finset (Fin N)) (T : ℕ) (j : Fin N) (C : Finset (Fin N)) : Prop := C ⊆ S ∧ C.card = T - 1 ∧ j ∈ C

/-- The chance that `C` holds all readers. -/
def holdsAll (μ : PMF (Finset (Fin N))) (C : Finset (Fin N)) : ℝ := (μ.toOuterMeasure {R | R ⊆ C}).toReal

/-- **The chance.** Let at most `v` other signers read the proof of `j`. Then some coalition holds `j` and all
readers with chance `C(T - 2, v)/C(T' - 1, v)` or more. For `v > T - 2` this number is 0, and the claim says nothing. -/
def ReadersClaim : Prop :=
  ∀ (N T v : ℕ) (S : Finset (Fin N)) (j : Fin N) (μ : PMF (Finset (Fin N))), 2 ≤ T → T ≤ S.card → j ∈ S →
    (∀ R ∈ μ.support, R ⊆ S.erase j ∧ R.card ≤ v) →
    ∃ C, Coalition S T j C ∧ ((T - 2).choose v : ℝ) / (S.card - 1).choose v ≤ holdsAll μ C

/-- **The same with no cap.** Some coalition meets the mean of `C(T - 2, |R|)/C(T' - 1, |R|)` over the readers `R`. -/
def MeanClaim : Prop :=
  ∀ (N T : ℕ) (S : Finset (Fin N)) (j : Fin N) (μ : PMF (Finset (Fin N))), 2 ≤ T → T ≤ S.card → j ∈ S →
    (∀ R ∈ μ.support, R ⊆ S.erase j) →
    ∃ C, Coalition S T j C ∧
      ∑ R, (μ R).toReal * (((T - 2).choose R.card : ℝ) / (S.card - 1).choose R.card) ≤ holdsAll μ C

/-- No coalition holds `j` and all of the fixed set `R`. -/
def Safe (S : Finset (Fin N)) (T : ℕ) (j : Fin N) (R : Finset (Fin N)) : Prop := ∀ C, Coalition S T j C → ¬ R ⊆ C

/-- **Fixed sets.** Let `R j` be the fixed readers of signer `j`. They are safe just if they number `T - 1` or
more. If all are safe, the numbers of proofs that the `T'` signers read add up to `(T - 1) T'` or more. -/
def FixedClaim : Prop :=
  ∀ (N T : ℕ) (S : Finset (Fin N)) (R : Fin N → Finset (Fin N)), 2 ≤ T → T ≤ S.card → (∀ j ∈ S, R j ⊆ S.erase j) →
    (∀ j ∈ S, Safe S T j (R j) ↔ T - 1 ≤ (R j).card) ∧
    ((∀ j ∈ S, Safe S T j (R j)) → (T - 1) * S.card ≤ ∑ i ∈ S, (S.filter fun j => i ∈ R j).card)

/-- **The figures.** At `T = 17` with 15 readers the chance is `2^-7.1` or more for 18 signers and `2^-20.4` or more for 25. -/
def ReaderFigures : Prop :=
  (2 : ℝ) ^ (-7.1 : ℝ) ≤ ((17 - 2).choose 15 : ℝ) / (18 - 1).choose 15 ∧
  (2 : ℝ) ^ (-20.4 : ℝ) ≤ ((17 - 2).choose 15 : ℝ) / (25 - 1).choose 15

end Glaze.Menu

end
