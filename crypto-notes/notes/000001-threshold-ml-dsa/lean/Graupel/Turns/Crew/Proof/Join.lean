import Graupel.Main
import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Turns.Crew.Proof.Keyed
/-! # Graupel by turns: the claims from the hops -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α : Type}

theorem forging_goal (moment : Moment) : (forging F Z moment).goal = goal F Z moment := by
  funext f g
  simp only [Aim.goal, forging, goal, Model.forged, Model.valid, Common.via_bind, Common.via_pure, via_accepts', Common.via_call,
    LawfulMonad.bind_assoc, pure_bind, and_assoc]
  rfl
/-- The hops that hold for each verdict, joined. -/
theorem to_late (near : Sealed.Near) (random : Random) (named : Named) (masks : Masks) (openers : Openers) (aim : Aim F Z α)
    (A : Adversary F Z α) {qH M : ℕ} (h : Bounded F Z A qH M) :
    chance F Z aim.goal C A ≤ advPrfs F Z C aim.goal A + search qH M + (late F Z C aim true).chance A := by
  have a := random E F Z C α aim A
  have b := named E F Z C α aim A
  have c := masks near E F Z C α aim A qH M h
  have d := openers near E F Z C α aim A qH M h
  unfold search
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = e at d ⊢
  linarith
theorem approvals_of (near : Sealed.Near) (random : Random) (named : Named) (masks : Masks) (openers : Openers) (never : Never) :
    Approvals := fun E F Z C A qH M h => by
  obtain ⟨aim, e, zero⟩ := never E F Z C
  have := to_late F Z C near random named masks openers aim A h
  rwa [zero A, add_zero, e] at this
theorem fromGraupel_of (near : Sealed.Near) (random : Random) (named : Named) (masks : Masks) (openers : Openers)
    (counted : Counted) (wraps : Wraps) : FromGraupel := fun E F Z C moment A qH M room h => by
  refine ⟨counted E F Z C A qH M h, ?_⟩
  have a := to_late F Z C near random named masks openers (forging F Z moment) A h
  rw [forging_goal] at a
  have b := wraps E F Z C moment A room
  have c : (prf F.toPrimitives false).chance (fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run (wrapped F Z C A) ()) ≤
      (prf F.toPrimitives true).chance (fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run (wrapped F Z C A) ()) +
        advPrf F.toPrimitives (Z.f + 1) Z.N C (wrapped F Z C A) .answered :=
    sub_le_iff_le_add'.1 ((le_abs_self _).trans_eq (abs_sub_comm ..))
  have d := keyed_le F.toPrimitives (Z.f + 1) Z.N .answered C (wrapped F Z C A)
  linarith
theorem unforgeable_of (from' : FromGraupel) : Unforgeable := fun E F Z C moment ε A qH M room most all few pos right h => by
  obtain ⟨calls, a⟩ := from' E F Z C moment A qH M room h
  have b := Graupel.unforgeable_at_last_message E F.toPrimitives (Z.f + 1) Z.N C ε _ _ _ (room.trans most) all
    (Nat.lt_succ_of_le few) pos right calls
  unfold bound at b ⊢
  dsimp only at a ⊢
  linarith
end Graupel.Turns.Crew
