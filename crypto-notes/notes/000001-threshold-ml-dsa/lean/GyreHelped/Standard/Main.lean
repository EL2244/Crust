import GyreHelped.Standard.Statement
import GyreHelped.Approved.Main
import Gyre.Standard.Proof.Bridge
/-! # Helped Gyre down to FIPS 204 as written: the theorems -/
namespace GyreHelped.Standard
open Finset

theorem step {X : Fips204.Xof} {b : Fips204.Bound} (hb : b.ball ≤ 256) (pre S) (k n : ℕ) (B : Fips204.Fixed.IdealForger)
    (hB : ∀ pk, (B pk).Calls Sum.isRight n) : (Fips204.Fixed.plain X b).euf65 true b.tries B ≤ Gyre.Standard.forging X b pre S k false B n ∧
      Gyre.Standard.Requests X b pre S k B n := by
  have := Gyre.Standard.toStandard (X := X) hb pre S k n false B hB
  rwa [Fips204.Fixed.ideal, if_neg Bool.false_ne_true] at this
theorem onLinks : OnLinks := fun p lock sl κ cap X b 𝒜 count n Q Nn Qc QG Qb Rk k pre S hp hℓ hc hL hb => by
  have st (g : ℕ) := step (X := X) hb pre S k n _ (@placesAsks' p lock sl κ cap X.out (Fips204.matrixOf X.G b) 𝒜 g n Q Nn Qc QG Qb Rk b.tries hp hℓ hc)
  have h := placesUnforgeable65' p lock sl κ cap X.out (Fips204.matrixOf X.G b) 𝒜 count n Q Nn Qc QG Qb Rk b.tries hp hℓ hc hL
  dsimp only at h ⊢
  refine ⟨h.trans (add_le_add (add_le_add (sum_le_sum fun g _ => ?_) le_rfl) le_rfl), fun g => (st g).2⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add (st g).1 le_rfl) le_rfl) le_rfl) le_rfl
theorem atApproval : AtApproval := fun p lock sl X b 𝒜 count n Qc QG Qb Rk k pre S hp hℓ hc hL hb => by
  have st g := step (X := X) hb pre S k n _ (cellsAsks' p lock sl X.out (Fips204.matrixOf X.G b) (Approved.toEngine 𝒜) n Qc QG Qb Rk b.tries g hp hℓ
    ((Approved.reduces' p lock sl X.out (Fips204.matrixOf X.G b) 𝒜 count n).2 Qc QG Qb Rk hc))
  refine ⟨(Approved.unforgeable65' p lock sl X.out (Fips204.matrixOf X.G b) 𝒜 count n Qc QG Qb Rk b.tries hp hℓ hc hL).trans ?_, fun g => (st g).2⟩
  exact add_le_add_left (sum_le_sum fun g _ =>
    add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (st g).1 _) _) _) _) _
end GyreHelped.Standard
