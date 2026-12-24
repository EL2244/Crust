import Refine.GlazeSamples.Statement.SetupParty
import Refine.GlazeSamples.Proof.Setup.Request
import Refine.GlazeLasting.Proof.Setup.Party
/-! # Steps that refuse or draw, and the message of a round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

export GlazeLasting.Setup (Go Plan Kept tested drawn engined owed dealt branch_ok branch_err due_some due_none absorb_eq others_length mem_others size_spec packMod_length all_loop
  lanes_length)
export GlazeLasting (residual_err check_eq)
export Shape.Own (common_spec keyed_spec places_spec handed_spec base_val differences_spec)
export Plan (KeptIs Awaited Stages)
export Transfers (End EndIs)
export Keys (OwnIs PartIs HeldIs listOf)

variable [X : glaze_lasting_samples.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L}
/-- A step of round k gave the message of the text, and a run that reads as the text's once its round is raised. -/
def Went (B : Box I L En σ) (q : setup.Request) (k : ℕ) (x : core.result.Result (alloc.vec.Vec U8) glaze_lasting.error.Abort × setup.Run E) :
    Except glaze_lasting.error.Abort (Bytes × Run ε ω) → Prop
  | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1) ∧
      (k < 9 ∨ 18 ≤ k → z.1.length = len ((Shape.fields z.2.ask En (k + 1)).flatMap (·.sent z.2.ch.parties z.2.ch.place))) ∧ x.2.request = q ∧ x.2.round.val = k ∧
      ∀ i : Usize, i.val = k + 1 → RunIs B { x.2 with round := i } { z.2 with round := k + 1 }
  | .error e => x.1 = .Err e
omit X in
theorem src_ne [moulin_unaided.Ext] {I : moulin_mpc.engine.Engine E} (B : Box I L En σ) {a : Ask} (sg : σ.signers = a.indices) (k : ℕ) : ∀ f ∈ Shape.fields a En k, f.src ≠ .new := by
  have old := GlazeLasting.Setup.src_ne B sg k
  unfold Shape.fields
  dsimp only
  split_ifs <;> first | exact old | simp [plain, echo]
/-- send changes the channel alone. -/
theorem send_spec' (w : Wide) (B : Box I L En σ) {a : Ask} (sg : σ.signers = a.indices) {c : setup.Run E} (hs : ShapeIs c.request.shape a) (lay : c.prep.layout = L)
    {ch : Chan} (hc : ChannelIs c.channel ch) (hp : ch.party) (ps : ch.parties = ⟨false, a.indices, 0⟩) (k : Usize) (d : alloc.vec.Vec (alloc.vec.Vec U8)) {data}
    (hd : owned d.val = data) (sized : List.Forall₂ (Sized ch) (Shape.fields a En k.val) data) :
    setup.Run.send I c k d ⦃ x => ∃ y n, x = (.Ok y, { c with channel := n }) ∧ text y = ch.message calls ⟨Shape.fields a En k.val, data⟩ ∧
      ChannelIs n ch.sent ∧ Awaits n ch.sent ⟨Shape.fields a En k.val, data⟩ ⦄ := by
  unfold setup.Run.send moulin_mpc.prep.Prep.impl.layout moulin_mpc.channel.Round.new
  simp only [bind_tc_ok, lay]
  refine spec_bind (fields_spec w B sg hs k) fun fs hfs => ?_
  refine spec_bind (send_spec w answers hc hp (R := ⟨fs, d⟩) (r := ⟨Shape.fields a En k.val, data⟩) ⟨ps ▸ hfs, hd, sized⟩) ?_
  rintro ⟨o, n⟩ ⟨h1, h2, h3⟩
  have mine : ch.place ∈ ch.parties.places (senders (Shape.fields a En k.val)) := by
    have all := (hc.keys hp).1
    have ne := src_ne B sg k.val
    have (s : Wire.Side) (h : s ≠ .new) : ch.place ∈ ch.parties.places s := by rw [ps] at all ⊢; cases s <;> simp_all [Parties.places]
    generalize Shape.fields a En k.val = l at ne
    cases l with
    | nil => exact this _ nofun
    | cons f l => rw [senders]; split; exacts [this _ (ne f (.head _)), all]
  rw [if_pos mine] at h3
  obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 h3
  simp only [Std.uncurry_apply_pair, due_some, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
  exact ⟨y, n, rfl, hy, h1, h2⟩
end Refine.GlazeSamples.Setup
