import Refine.RimeEarned.Proof.Coordinator.Middle
import Refine.RimeEarned.Proof.Coordinator.Ask
import Refine.RimeEarned.Proof.Coordinator.Respond
/-! # The coordinator from Reveal on -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : coordinator.Coordinator} {F : File} {u : coordinator.Session} {t : Desk}
theorem desk_reveal_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (ctx msg : Slice U8) (hm : msg.length < 2 ^ 31) :
    coordinator.Session.reveal u y ctx msg ⦃ (Gives (Asks (IsDesk φ g F)) · (t.reveal φ g (bytes ctx.val) (bytes msg.val))) ⦄ :=
  Co.reveal_spec C h hu ctx msg hm
theorem revealed_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) :
    coordinator.Session.revealed u y v ⦃ (Gives (Asks (IsDesk φ g F)) · (t.revealed φ g (owned v.val))) ⦄ :=
  Co.revealed_spec C h hu v
theorem flagged_spec (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) :
    coordinator.Session.flagged u y v ⦃ (Gives (IsDesk φ g F) · (t.flagged g (owned v.val))) ⦄ :=
  Co.flagged_spec h hu v
theorem ask_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) :
    coordinator.Session.ask u y ⦃ (Option.Rel (Asks (IsDesk φ g F)) · (t.ask φ g)) ⦄ :=
  Co.ask_spec C h hu
theorem responded_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) : coordinator.Session.responded u y v
    ⦃ (Gives (fun r z => IsDesk φ g F r.1 z.1 ∧ answer r.2 = z.2) · (t.responded φ g (owned v.val))) ⦄ :=
  Co.responded_spec C h hu v
theorem again_spec (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) :
    coordinator.Session.again u y ⦃ (Gives (Asks (IsDesk φ g F)) · t.again) ⦄ :=
  Co.again_spec h hu
end Refine.RimeEarned
