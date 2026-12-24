import Refine.RimeEarned.Proof.Coordinator.Start
import Refine.RimeEarned.Proof.Coordinator.Committed
import Refine.RimeEarned.Proof.Coordinator.Opened
import Refine.RimeEarned.Proof.Coordinator.Refined
/-! # The coordinator up to Refine -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : coordinator.Coordinator} {F : File} {u : coordinator.Session} {t : Desk}
theorem new_spec (h : IsGroup gx g) {f} (hf : IsFile f F) (hk : F.Fits g.gid g.ρ) : coordinator.Coordinator.new gx f
    ⦃ (Gives (fun y _ => IsCoordinator y g F ∧ y.g = gx ∧ y.file = f) · (need (F.gid = g.gid) .refused)) ⦄ := Co.new_spec h hf hk
theorem refill_spec (h : IsCoordinator y g F) : coordinator.Coordinator.refill y ⦃ (·.val = g.refill) ⦄ := Co.refill_spec h
theorem begin_spec (C : Laws φ) (h : IsCoordinator y g F) (set : U64) (fresh) : coordinator.Coordinator.begin y set fresh
    ⦃ (Gives (Asks (IsDesk φ g F)) · (Desk.begin φ g F set.val (bytes fresh.val))) ⦄ := Co.begin_spec C h set fresh
theorem shows_spec (h : IsDesk φ g F u t) : coordinator.Session.in_play u ⦃ (·.val = (t.playing g).count true) ⦄ ∧
    coordinator.Session.impl.signers u ⦃ (nats ·.val = g.ρ.members t.set) ⦄ ∧
    (∀ a, coordinator.Session.handle u a ⦃ r => r.map (bytes ·.val) = t.handle a.val ⦄) ∧
    ∀ a (b : Slice U8), coordinator.Session.answers u a b ⦃ r => r = true ↔ t.Answers a.val (bytes b.val) ⦄ :=
  ⟨Co.in_play_spec h, (spec_ok _).2 h.party.1, Co.handle_spec h, Co.answers_spec h⟩
theorem committed_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) :
    coordinator.Session.committed u y v ⦃ (Gives (Asks (IsDesk φ g F)) · (t.committed φ g (owned v.val))) ⦄ :=
  Co.committed_spec C h hu v
theorem opened_spec (C : Laws φ) (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) :
    coordinator.Session.opened u y v ⦃ (Gives (Asks (IsDesk φ g F)) · (t.opened φ g F (owned v.val))) ⦄ :=
  Co.opened_spec C h hu v
theorem refined_spec (h : IsCoordinator y g F) (hu : IsDesk φ g F u t) (v) :
    coordinator.Session.refined u y v ⦃ (Gives (IsDesk φ g F) · (t.refined g (owned v.val))) ⦄ := Co.refined_spec h hu v
theorem foreign_spec (h : IsCoordinator y g F) (u : coordinator.Session) (v ctx msg) (e : bytes u.fd.val ≠ F.fd) :
    u.committed y v = ok (.Err .Refused) ∧ u.opened y v = ok (.Err .Refused) ∧ u.refined y v = ok (.Err .Refused) ∧
    u.reveal y ctx msg = ok (.Err .Refused) ∧ u.revealed y v = ok (.Err .Refused) ∧ u.flagged y v = ok (.Err .Refused) ∧
    u.ask y = ok none ∧ u.responded y v = ok (.Err .Refused) ∧ u.again y = ok (.Err .Refused) := Co.foreign_spec h u v ctx msg e
end Refine.RimeEarned
