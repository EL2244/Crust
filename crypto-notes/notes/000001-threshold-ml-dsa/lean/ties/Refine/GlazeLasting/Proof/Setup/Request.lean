import Refine.GlazeLasting.Proof.Setup.Shape
import Refine.MoulinUnaided.Proof.PrepCode
import Refine.MoulinUnaided.Proof.Program.Layout
import Refine.GlazeJoined.Proof.Pool.Session
/-! # The request of a set-up: task, seed, layout and fields -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (P)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (cshake draw_new_spec fill_spec back_val)
variable [X : glaze_lasting.Ext] {s : setup.shape.Shape} {a : Ask} {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L}

def Ask.parties (a : Ask) : Parties := ⟨false, a.indices, 0⟩
omit X in
theorem parties_fine (h : a.Fits) : a.parties.Fine := ⟨by simp [Ask.parties, Ask.indices]; have := h.2.2.2; omega, by simp [Ask.parties], fun _ => rfl⟩
omit X in
theorem places_eq (a : Ask) : a.parties.places .signers = List.range a.N ∧ a.parties.places .all = List.range a.N := by
  simp [Ask.parties, Parties.places, Ask.indices]
theorem listed_one {ps} (n : Usize) (h : n.val ≤ 23) :
    setup.shape.listed n ⦃ f => One ps f (plain .listed [.bytes ((132 * n.val + 7) / 8)] .signers .signers) ⦄ := by
  unfold setup.shape.listed
  refine spec_bind (size_spec n (by omega)) fun i hi => spec_bind (vector_bytes i) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  exact new_one .Listed nofun nofun (by simp [formsOf, hv, hi]) (by simp) (by simpa using (sane_small (by omega)).1)
theorem fields_spec (w : Wide) (B : Box I L En σ) (sg : σ.signers = a.indices) (hs : ShapeIs s a) (r : Usize) :
    s.fields I r L ⦃ v => FieldsAre v.val a.parties (a.fields En r.val) ⦄ := by
  have hp := parties_fine hs.2.2.2
  have hN := hs.2.2.1
  have hm : s.parties.val = σ.signers.length ∧ a.parties.signers.length = s.parties.val := by simp [sg, Ask.parties, Ask.indices, hN]
  have none : FieldsAre [] a.parties [] := ⟨rfl, by simp, nofun, nofun⟩
  have kc := (check_fields w hp (e := .KeyCommit) (a := "key-commit") rfl nofun).1
  have ko := (check_fields w hp (e := .KeyOpen) (a := "key-open") rfl nofun).2
  have big := big32
  unfold setup.shape.Shape.fields setup.shape.HASHED Ask.fields
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i hi => spec_bind (vector_bytes i) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (new_one (ps := a.parties) (entry := [.bytes 96]) .Handed nofun nofun (by simp [formsOf, hv, hi]) (by simp)
    (by simpa using (sane_small (by omega)).1)) fun hashes hh => ?_
  split <;> rename_i e
  · rw [e]; exact nonces_spec w hp .Signers
  · rw [e, ← hN]; exact spec_bind (commitments_one (ps := a.parties) _ (by simp)) fun f hf => around_spec w hp B hm (listed_val _ _) rfl hf none (by simp; rfl)
  · rw [e, ← hN]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => around_spec w hp B hm (listed_val _ _) rfl hf none (by simp; rfl)
  · rw [e, ← hN]; exact B.fields .Multiply _ _ hm.1 hm.2 hp
  · rw [e, hs.1]; unfold setup.shape.Shape.masks; rw [hs.1]
    have := tie_lanes_val
    step as ⟨i1, h1⟩; step as ⟨k, hk⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    refine spec_bind (values_one (ps := a.parties) (by omega)) fun f hf => (spec_ok _).2 ?_
    rw [listed_val, show 143360 + 3 * 8203 = i5.val by omega]; exact hf
  · rw [e, hs.1]
    step as ⟨i1, h1⟩
    refine spec_bind (values_one (ps := a.parties) (by omega)) fun f hf => spec_bind (commitments_one (ps := a.parties) _ (by simp)) fun g hg => (spec_ok _).2 ?_
    rw [listed_val, ← h1]; exact hf.join hg (by simp)
  · rw [e]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)
  · rw [e]
    have := tie_lanes_val
    refine spec_bind (listed_one (ps := a.parties) _ (by simp)) fun f hf => ?_
    step as ⟨i1, h1⟩
    simp only [moulin_core.pack.Vector.integers, bind_tc_ok]
    refine spec_bind (new_one (ps := a.parties) (entry := [⟨36, 44, 0⟩]) .Summed nofun nofun (by simp [formsOf, formOf, h1]) (by simp)
      (by simp [Form.Sane])) fun g hg => (spec_ok _).2 ?_
    rw [listed_val]; rw [width_val] at hf; exact (hf.join (hg.join hh (by simp)) (by simp) :)
  · rw [e]; exact spec_bind (toss_one (ps := a.parties) _ (by simp)) fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)
  · rw [e]
    refine spec_bind kc fun f hf => spec_bind opened_spec fun i1 h1 => spec_bind (listed_one (ps := a.parties) _ h1.le) fun g hg => (spec_ok _).2 ?_
    rw [listed_val]; rw [h1] at hg; exact (hf.join (hg.join hh (by simp)) (by simp) :)
  · rename_i n0 n1 n2 n3 n4 n10 n19 n20 n21
    have opens : ∀ Q : Prop, (do let f ← moulin_mpc.rounds.check_open .KeyOpen; ok (alloc.slice.Slice.into_vec (Array.make 1#usize [f]).to_slice)) ⦃ v =>
        FieldsAre v.val a.parties [echo "key-open" [.bytes 64] .signers .signers] ⦄ := fun _ => spec_bind ko fun f hf => (spec_ok _).2 (by rw [listed_val]; exact hf)
    simp only [imp_false] at *
    rw [if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n10, if_neg n19, if_neg n20, if_neg n21, if_neg e]
    by_cases c10 : r.val < 10
    · rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_pos c10]
      step as ⟨i1, h1⟩
      rw [← hN, show r.val - 5 = i1.val by scalar_tac]; exact final_check_fields w hp B hm
    · rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_neg c10]
      by_cases c19 : r.val < 19
      · rw [if_pos (by scalar_tac), if_pos c19]; exact (spec_ok _).2 none
      · rw [if_neg (by scalar_tac), if_neg c19]; exact opens True

variable {q : setup.Request} (hq : RequestIs q a)
include hq
theorem seed_spec : q.seed ⦃ x => bytes x.val = a.seed ⦄ := by
  unfold setup.Request.seed
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (draw_new_spec (l := "glaze-joined/engine-crs") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp)) fun d hd =>
    spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => (spec_ok _).2 ?_
  rw [back_val (N := 64#usize) _ y (by simpa using g1), g2]
  simp [parts, Glaze.digest, Ask.seed, hq.2]
theorem task_spec : q.task ⦃ t => partsOf t = a.task ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ⦄ := by
  have ⟨⟨hf, hT, hN, _, _, _, h32⟩, hk⟩ := hq
  have big := big32
  unfold setup.Request.task
  simp only [Std.lift, bind_tc_ok]
  generalize hc : (Std.Array.make 11#usize _ _ : Std.Array Usize 11#usize) = c
  refine spec_bind (Pₘ := fun v => bytes v.val = (c.val.map (·.val)).flatMap Glaze.two ∧ v.val.length = 22) ?_ fun v hv => ?_
  · unfold setup.Request.task_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((c.val.take k).map (·.val)).flatMap Glaze.two ∧ v.val.length = 2 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [setup.Request.task_loop0.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
    · have hk : k.val < 11 := by simpa using hk
      step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_, by simp [hu, hv.2]; omega⟩
      have two : Rust.le 2 (UScalar.cast .U16 x).val = Glaze.two x.val := by rw [UScalar.cast_val_eq]; exact GlazeJoined.le_mod 2 _
      rw [hu, bytes_append, hv.1, to_slice_val, u16_to_le, two, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, List.flatMap_append, hx]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hv; exact ⟨hv.1, by simpa using hv.2⟩⟩
  have counts : c.val.map (·.val) = [256, 132, 10239, 1, 12, 31, 12, 24, 13, 18, 216] := by
    rw [← hc]; simp [Std.Array.make, zq.BITS, setup.ETA, params.TIE_BITS, params.LIFT, params.TIE, UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  step as ⟨u, hu⟩
  rw [hf]
  step as ⟨b, hb⟩
  refine spec_bind (draw_new_spec (l := "glaze-lasting/setup-task") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp [hu, hv.2])) fun d hd => ?_
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => ?_
  have l64 : y.val.length = 64 := by simpa using g1
  refine spec_bind (Pₘ := fun s => nats s.val = a.indices) ?_ fun s hs => ?_
  · unfold setup.Request.task_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = List.range' 1 k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' s hk e hs
      have ls : s.val.length = k.val := by simpa [nats] using congrArg List.length hs
      simp only [setup.Request.task_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      have : (UScalar.cast .U8 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)
      step as ⟨x, hx⟩; step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [List.range'_1_concat, ← hs, hs']; simp [nats]; omega⟩
    · intro it it' s e hs
      simp only [setup.Request.task_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hs, hN]; rfl⟩
  have ls : s.val.length = a.N := by simpa [nats, Ask.indices] using congrArg List.length hs
  have nm : bytes setup.DESIGN.val = ascii "glaze/ls" := by unfold setup.DESIGN; decide
  have seven : (IScalar.hcast .U64 setup.shape.SEVEN_WIDTHS).val = 13254327155855343 := by unfold setup.shape.SEVEN_WIDTHS; decide
  have one : [byte (UScalar.cast .U8 q.shape.threshold)] = Rust.le 1 a.T := by
    rw [← hT, ← GlazeJoined.le_mod, ← Rust.le_one, UScalar.cast_val_eq]; rfl
  refine (spec_ok _).2 ⟨?_, rfl, hs⟩
  simp only [partsOf, Ask.task, nm, hs, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil,
    back_val (N := 64#usize) _ y l64, g2, ← counts, ← hv.1, hk, ← seven, ← u64_to_le, ← one]
  simp [parts, Glaze.digest, funext₂ le_eq, hu, hb, bytes]
  rfl
end Refine.GlazeLasting.Setup
