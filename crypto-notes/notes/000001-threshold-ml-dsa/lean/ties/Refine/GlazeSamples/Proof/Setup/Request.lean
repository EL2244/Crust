import Refine.GlazeSamples.Statement.SetupDesk
import Refine.GlazeSamples.Proof.Shape
import Refine.GlazeLasting.Proof.Setup.Task
/-! # The request of a set-up: task, seed, layout and fields -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open _root_.Moulin (P)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (cshake draw_new_spec fill_spec back_val)
variable [X : glaze_lasting_samples.Ext] {s : setup.shape.Shape} {a : Ask} {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L}

omit X in
theorem lift_val : setup.shape.LIFT.val = 10 := by simp [setup.shape.LIFT]
omit X in
theorem lists_val : setup.shape.LISTS.val = 12 := by simp [setup.shape.LISTS]
omit X in
theorem toss_val : setup.shape.TOSS.val = 19 := by simp [setup.shape.TOSS]
omit X in
theorem claims_val : setup.shape.CLAIMS.val = 20 := by simp [setup.shape.CLAIMS]
omit X in
theorem toss_b_val : setup.shape.TOSS_B.val = 21 := by simp [setup.shape.TOSS_B]
omit X in
theorem tied_val : setup.shape.TIED.val = 22 := by simp [setup.shape.TIED]
omit X in
theorem last_val : setup.shape.LAST.val = 23 := by simp [setup.shape.LAST]
omit X in
theorem handed_le (hs : ShapeIs s a) (h) : a.handed h ≤ 32 * 1296 := (offset_le h a.N).trans (Nat.mul_le_mul_right _ hs.2.2.2.2.2.2)
omit X in
theorem partner_spec (own k : Usize) (h : k.val < 2 ^ 16) : setup.tie.partner own k ⦃ r => r.val = partner own.val k.val ⦄ :=
  GlazeLasting.Setup.partner_spec own k h
omit X in
theorem summed_spec (hs : ShapeIs s a) (r h : Usize) : setup.summed s r h ⦃ n => n.val = a.summed r.val h.val ⦄ := by
  unfold setup.summed Ask.summed
  have := handed_le hs h.val
  split <;> rename_i e
  · rw [e, if_pos rfl]; exact spec_bind (handed_spec hs h) fun i hi => hi ▸ values_len i (by omega)
  · rw [e, if_neg (by simp), if_pos rfl]
    exact spec_bind (sums_spec hs) fun i hi => hi ▸ size_spec i (by rw [hi, Ask.sums]; split <;> omega)
  · rename_i e'; rw [if_neg e', if_neg e]; simp
omit X in
theorem span_wide (hs : ShapeIs s a) (r x y : Usize) (b : Slice U8) (i : Usize) (hi : i.val + 2 ^ 21 ≤ Usize.max) :
    s.span r x y b i ⦃ o => o.map (fun p => (p.1.val, p.2.val)) = Shape.span r.val x.val y.val (bytes b.val) i.val ⦄ := by
  unfold setup.shape.Shape.span Shape.span
  have := big32; have := linked_le r.val x.val y.val
  refine spec_bind (linked_spec hs r x y) fun n hn => spec_bind (proves_spec r x y) fun p hp => ?_
  rw [← hn] at this ⊢
  rw [bytes_length]
  cases p
  · rw [if_neg (by simp), if_neg (show ¬ r.val = _ by simpa using hp)]
    step as ⟨e, he⟩
    split
    · step as ⟨f, hf⟩; rw [if_pos (by scalar_tac)]; simp [hf]
    · rw [if_neg (by scalar_tac)]; simp
  · rw [if_pos rfl, if_pos (hp.1 rfl)]
    step as ⟨e, he⟩
    split
    · rw [if_neg (by scalar_tac)]; simp
    step as ⟨f, hf⟩; step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨v, hv⟩
    simp only [Std.lift, bind_tc_ok]
    have l : i.val + 1 < b.val.length := by scalar_tac
    have c : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [u, v]))).val = number (((bytes b.val).drop i.val).take 2) := by
      rw [show ∀ w : U16, (UScalar.cast .Usize w).val = w.val from fun w => by scalar_tac, u16_from_le, hu, hv]
      congr 1
      rw [show (bytes b.val).drop i.val = bytes (b.val.drop i.val) from List.map_drop.symm, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons l]
      simp only [hj]; rfl
    have c16 : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [u, v]))).val < 2 ^ 16 := by scalar_tac
    rw [← c]
    generalize UScalar.cast .Usize _ = w at *
    step as ⟨z, hz⟩; step as ⟨t, ht⟩
    split
    · step as ⟨q, hq⟩; rw [if_pos (by scalar_tac)]; simp [hf, hq, hz, add_assoc]
    · rw [if_neg (by scalar_tac)]; simp


variable {q : setup.Request} (hq : RequestIs q a)
include hq
theorem seed_spec : q.seed ⦃ x => bytes x.val = a.seed ⦄ := by
  unfold setup.Request.seed
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (draw_new_spec (l := "glaze-joined/engine-crs") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp)) fun d hd =>
    spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => (spec_ok _).2 ?_
  rw [back_val (N := 64#usize) _ y (by simpa using g1), g2]
  simp [parts, Glaze.digest, Ask.seed, hq.2]
theorem task_spec : q.task ⦃ t => partsOf t = (task a) ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ⦄ := by
  have ⟨⟨hf, hT, hN, _, _, _, h32⟩, hk⟩ := hq
  have big := big32
  unfold setup.Request.task setup.cut
  simp only [Std.lift, bind_tc_ok]
  generalize hc : (Std.Array.make 16#usize _ _ : Std.Array Usize 16#usize) = c
  refine spec_bind (Pₘ := fun v => bytes v.val = (c.val.map (·.val)).flatMap Glaze.two ∧ v.val.length = 32) ?_ fun v hv => ?_
  · unfold setup.Request.task_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((c.val.take k).map (·.val)).flatMap Glaze.two ∧ v.val.length = 2 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [setup.Request.task_loop0.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
    · have hk : k.val < 16 := by simpa using hk
      step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_, by simp [hu, hv.2]; omega⟩
      have two : Rust.le 2 (UScalar.cast .U16 x).val = Glaze.two x.val := by rw [UScalar.cast_val_eq]; exact GlazeJoined.le_mod 2 _
      rw [hu, bytes_append, hv.1, to_slice_val, u16_to_le, two, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, List.flatMap_append, hx]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hv; exact ⟨hv.1, by simpa using hv.2⟩⟩
  have counts : c.val.map (·.val) = [256, 132, 10239, 1, 20, 12, 24, 13, 18, 216, 28, 97, 14, 24, 117, 28] := by
    rw [← hc]; simp [Std.Array.make, glaze_lasting.zq.BITS, glaze_lasting.zq.FOLD, setup.ETA, params.TIE_BITS, params.LIFT, params.TIE, params.DEGREE, params.COLUMNS, params.TIE_LANES,
      params.BASE, params.CHUNK, params.STRIDE, params.DIFFERENCE_BITS, params.LONG_BITS, moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CUT,
      glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CUT, UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  step as ⟨u0, hu0⟩
  step as ⟨u1, hu1⟩
  obtain ⟨-, -, -, -, -, -, -, c0, c1, c2, c3⟩ := Params.Own.numbers
  refine spec_bind c1 fun x1 e1 => spec_bind c2 fun x2 e2 => spec_bind c3 fun x3 e3 => ?_
  have e0 := (spec_ok _).1 c0
  generalize hx : (Std.Array.make 4#usize _ _ : Std.Array glaze_lasting.params.Chain 4#usize) = x
  have low {y : glaze_lasting.params.Chain} {n : ℕ} (h : MoulinUnaided.Ring.big y.extra = n) (b : n < 2 ^ 64) : (y.extra.val[0]!).val = n := by
    have := Int.bmod_emod (x := (y.extra.val[0]!).val + 2 ^ 64 * (y.extra.val[1]!).val + 2 ^ 128 * (y.extra.val[2]!).val) (m := 2 ^ 192)
    rw [show Int.bmod _ _ = _ from h] at this
    have : (y.extra.val[0]!).val < 2 ^ 64 := (y.extra.val[0]!).hBounds
    omega
  have xs : x.val.map (fun y => (y.draws.val, (y.extra.val[0]!).val)) = [(1, 0), (1, 10), (6, 70400), (11, 305 * 10 ^ 6)] := by
    rw [← hx]
    simp only [Array.make_val, List.map_cons, List.map_nil, e0.1, e1.1, e2.1, e3.1, low (n := 0) e0.2 (by norm_num), low (n := 10) e1.2 (by norm_num),
      low (n := 70400) e2.2 (by norm_num), low (n := 305 * 10 ^ 6) e3.2 (by norm_num)]
  clear low e0 e1 e2 e3 c0 c1 c2 c3 hx hc
  generalize hdt : 305 * 10 ^ 6 = dt at xs
  refine spec_bind (Pₘ := fun z => bytes z.val = bytes u1.val ++ (x.val.map fun y => (y.draws.val, (y.extra.val[0]!).val)).flatMap (fun p => Rust.le 1 p.1 ++ Rust.le 8 p.2) ∧
    z.val.length = 84) ?_ fun u hu => ?_
  · unfold setup.Request.task_loop1
    refine index_loop _ (fun k (z : alloc.vec.Vec U8) => bytes z.val = bytes u1.val ++ ((x.val.take k).map fun y => (y.draws.val, (y.extra.val[0]!).val)).flatMap
      (fun p => Rust.le 1 p.1 ++ Rust.le 8 p.2) ∧ z.val.length = 48 + 9 * k) _ _ _ _ (by simp)
      ⟨by simp, by simp [hu1, hu0, hv.2]⟩ (fun k it it' z hk e hz => ?_) fun it it' z e hz => ?_ <;>
      simp only [setup.Request.task_loop1.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
    · have hk : k.val < 4 := by simpa using hk
      step as ⟨y, hy⟩; step as ⟨z1, h1⟩; step as ⟨y', hy'⟩; step as ⟨t, ht⟩
      have lz : z1.val.length = 49 + 9 * k.val := by simp [h1, hz.2]; omega
      refine spec_bind (extend_spec z1 _ (by simp [lz]; omega)) fun z2 h2 => (spec_ok _).2 ?_
      refine ⟨_, rfl, ?_, by simp [h2, h1, hz.2]; omega⟩
      have one : [byte (UScalar.cast .U8 y.draws)] = Rust.le 1 y.draws.val := by rw [← GlazeJoined.le_mod, ← Rust.le_one, UScalar.cast_val_eq]; rfl
      rw [h2, h1, bytes_append, bytes_append, hz.1, to_slice_val, u64_to_le, bytes_cons, bytes_nil, one, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append,
        List.flatMap_append, ht, hy', hy]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hz; exact ⟨hz.1, by simpa using hz.2⟩⟩
  rw [xs] at hu
  rw [hf]
  refine spec_bind Params.Own.formed.2.2.2.2.2.2.2.1 fun b hb => ?_
  refine spec_bind (draw_new_spec (l := "glaze-samples/setup-task") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp [hu.2])) fun d hd => ?_
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => ?_
  have l64 : y.val.length = 64 := by simpa using g1
  refine spec_bind (Pₘ := fun s => nats s.val = a.indices) ?_ fun s hs => ?_
  · unfold setup.Request.task_loop2
    refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = List.range' 1 k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' s hk e hs
      have ls : s.val.length = k.val := by simpa [nats] using congrArg List.length hs
      simp only [setup.Request.task_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      have : (UScalar.cast .U8 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)
      step as ⟨x, hx⟩; step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [List.range'_1_concat, ← hs, hs']; simp [nats]; omega⟩
    · intro it it' s e hs
      simp only [setup.Request.task_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hs, hN]; rfl⟩
  have ls : s.val.length = a.N := by simpa [nats, Ask.indices] using congrArg List.length hs
  have nm : bytes setup.DESIGN.val = ascii "glaze/ss" := by unfold setup.DESIGN; decide
  have seven : (IScalar.hcast .U64 setup.shape.SEVEN_WIDTHS).val = 13254327155855343 := by unfold setup.shape.SEVEN_WIDTHS; decide
  have one : [byte (UScalar.cast .U8 q.shape.threshold)] = Rust.le 1 a.T := by
    rw [← hT, ← GlazeJoined.le_mod, ← Rust.le_one, UScalar.cast_val_eq]; rfl
  have wd : (IScalar.hcast .U64 params.MARGIN).val = 47 * 10 ^ 9 := by unfold params.MARGIN; decide
  have rc : bytes u1.val = [256, 132, 10239, 1, 20, 12, 24, 13, 18, 216, 28, 97, 14, 24, 117, 28].flatMap Glaze.two ++ Rust.le 8 13254327155855343 ++ Rust.le 8 (47 * 10 ^ 9) := by
    rw [hu1, hu0, bytes_append, bytes_append, hv.1, counts, to_slice_val, to_slice_val, u64_to_le, u64_to_le, seven, wd]
  refine (spec_ok _).2 ⟨?_, rfl, hs⟩
  simp only [parts, to_slice_val, Array.make_val, List.map_cons, List.map_nil, deref_val, hb, hu.1, rc, bytes_cons, bytes_nil, one] at hd g2
  simp only [partsOf, task, nm, hs, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil,
    back_val (N := 64#usize) _ y l64, g2, hk, hdt]
  simp [Glaze.digest, funext₂ le_eq]
end Refine.GlazeSamples.Setup
