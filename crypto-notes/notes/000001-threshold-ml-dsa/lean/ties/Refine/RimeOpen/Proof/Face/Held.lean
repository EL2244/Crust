import Refine.RimeOpen.Proof.Face.Asked
/-! # open_link.rs: how the coordinator holds a table, and the ends of a batch -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}
/-- The coordinator holds the table, and its batch is a session of Judges on the signers. -/
structure IsFace (O : Oracles φ κ) (g : Group (G φ κ)) (J : OpenSession → Record φ κ → Prop) (k : OpenCoordinator) (u : Table ℓ) : Prop where
  desk : IsDesk O g k.d u
  batch : k.batch = u.batch
  counts : k.counts = u.counts
  inner : ∀ x ∈ u.batch, ∃ t, J x t ∧ t.S.1 = u.signers
  idle : u.batch = none → ∀ w ∈ u.waits, ∀ j ∈ u.signers, ∀ z, w j = .held z → z = [] ∨ z.length = 64
  unpaired : u.batch = none → ∀ j, ¬ u.Peer j
variable {O : Oracles φ κ} {g : Group (G φ κ)} [X : rime.Ext] {J : OpenSession → Record φ κ → Prop} {y : group.Group} (hℓ : ℓ ∈ lines) (hJ : Judges O g J y)
  {k : OpenCoordinator} {u : Table ℓ}
set_option linter.unusedSectionVars false
include hℓ hJ
theorem close_spec (h : IsDesk O g k.d u) (hw : u.waits = none) {x t} (hb : k.batch = some x) (hx : J x t) :
    OpenCoordinator.close k ⦃ k' => Closed (IsFace O g J) k' u x ⦄ := by
  obtain ⟨c, e, -⟩ := spec_imp_exists (hJ.attempts x t hx)
  unfold OpenCoordinator.close
  rw [hb]
  dsimp only
  rw [e, bind_tc_ok]
  refine (spec_ok _).2 ⟨c, e, h.with _ _, rfl, rfl, fun _ a => ?_, fun _ w a => ?_, fun _ j ⟨_, w, a, _⟩ => ?_⟩
  · cases a
  · cases hw.symm.trans a
  · cases hw.symm.trans a
/-- failed, at a desk that holds u and a session x that holds a record on the signers of u. -/
theorem failed_spec (h : IsDesk O g k.d u) (hc : k.counts = u.counts) {x t} (hb : k.batch = some x) (hx : J x t) (ht : t.S.1 = u.signers) (e : rime.Abort) :
    OpenCoordinator.failed k e ⦃ e' k' => e' = e ∧ Failed (IsFace O g J) k' u e x ⦄ := by
  obtain ⟨s, es, hs⟩ := spec_imp_exists (hJ.suspects x t hx)
  unfold OpenCoordinator.failed open_link.suspects_of
  rw [hb]
  dsimp only
  rw [es, bind_tc_ok]
  obtain ⟨⟨b, d⟩, ef, h1, h2, h3⟩ := spec_imp_exists (fail_spec hℓ h e s hs)
  rw [ef, bind_tc_ok]
  cases b with
  | true =>
    have ends := h2.1 rfl
    have hw : (u.failed e t.suspects).waits = none := by
      cases e with
      | Party _ => rfl
      | Nobody => rfl
      | _ => simp at ends
    refine spec_bind (close_spec hℓ hJ (k := ⟨d, some x, k.counts⟩) h1 hw rfl hx) fun k' hk => (spec_ok _).2 ⟨rfl, ?_⟩
    exact (if_pos ends).mpr ⟨s, es, by rwa [parts_setNo hs]⟩
  | false =>
    obtain rfl : d = k.d := h3 rfl
    refine (spec_ok _).2 ⟨rfl, (if_neg fun a => nomatch h2.2 a).mpr ⟨h.with _ _, rfl, hc, fun _ a => ?_, fun a => ?_, fun a => ?_⟩⟩ <;> cases a
    exact ⟨t, hx, ht⟩
omit hJ in
theorem failed_none (h : IsDesk O g k.d u) (hb : k.batch = none) : OpenCoordinator.failed k .Refused = ok (.Refused, k) := by
  obtain ⟨d, b, c⟩ := k
  cases hb
  simp [OpenCoordinator.failed, open_link.suspects_of, link.Desk.fail]
end Rime.Tie.OpenTie.Face
