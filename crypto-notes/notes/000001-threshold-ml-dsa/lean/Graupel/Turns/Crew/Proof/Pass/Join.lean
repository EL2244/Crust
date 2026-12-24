import Graupel.Release.Main
import Graupel.Turns.Crew.Main
import Graupel.Turns.Crew.Proof.Pass.Follow
import Graupel.Turns.Crew.Proof.Pass.Keyed
import Graupel.Turns.Crew.Proof.Pass.Masks
import Graupel.Turns.Crew.Proof.Pass.Named
import Graupel.Turns.Crew.Proof.Pass.Openers
import Graupel.Turns.Crew.Proof.Pass.Placed
import Graupel.Turns.Crew.Proof.Pass.Random
/-! # Graupel by turns, the count at a pass: the claims from the hops -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold

theorem fromGraupel : FromGraupel := fun E F Z C A qH M h => by
  have a := random_functions F Z C A
  have b := named F Z C (passing F Z) A
  have c := masks (C := C) (passing F Z) Sealed.near h
  have d := openers (C := C) (passing F Z) Sealed.near h
  have e := placed_le (C := C) (passing F Z) oneSet A
  have f := follows (C := C) keeps oneSet (fun _ _ _ => Follow.sim_all Follow.oracles Follow.openings Follow.approvings Follow.others
    Follow.pure_step keeps oneSet) A
  have g : (prf F.toPrimitives false).chance (fun _ => (Release.toPrf F.toPrimitives (Z.f + 1) Z.N C).run (wrapped F Z C A) ()) ≤
      (prf F.toPrimitives true).chance (fun _ => (Release.toPrf F.toPrimitives (Z.f + 1) Z.N C).run (wrapped F Z C A) ()) +
        Release.advPrf F.toPrimitives (Z.f + 1) Z.N C (wrapped F Z C A) :=
    sub_le_iff_le_add'.1 ((le_abs_self _).trans_eq (abs_sub_comm ..))
  have k := Release.Up.keyed_le F.toPrimitives (Z.f + 1) Z.N C (wrapped F Z C A)
  unfold search
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = x at d ⊢
  dsimp only
  linarith
theorem unforgeable : Unforgeable := fun E F Z C ε A qH M room most all few pos right h => by
  have a := fromGraupel E F Z C A qH M h
  have b := Graupel.unforgeable_at_release E F.toPrimitives (Z.f + 1) Z.N C ε _ _ _ (room.trans most) all
    (Nat.lt_succ_of_le few) pos right (counted E F Z C A qH M h)
  unfold limit
  unfold bound at b ⊢
  dsimp only at a ⊢
  linarith
end Graupel.Turns.Crew.Pass
