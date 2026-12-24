import Refine.PingoHelped.Proof.Plans.Tables
import Refine.PingoHelped.Proof.Plans.Read
/-! # new, ahead, dealt and close -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem array_eq {T : Type} {n : Usize} (i : core.cmp.PartialEq T T) (h : ∀ x y, i.ne x y ⦃ b => (b = true ↔ ¬ x = y) ⦄) (a b : Std.Array T n) :
    core.array.equality.PartialEqArray.eq i a b = ok (decide (a = b)) := by
  obtain ⟨r, e, q⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec i a.to_slice b.to_slice h)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq i a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', Bool.eq_iff_iff.2 ((q.trans this).trans decide_eq_true_iff.symm)]
theorem row_same (a b : rows.Row) : rows.Row.Insts.CoreCmpPartialEqRow.eq a b = ok (decide (a = b)) := by
  have u (x y : U64) : core.cmp.PartialEqU64.ne x y ⦃ b => (b = true ↔ ¬ x = y) ⦄ := by simp
  have v (x y : I64) : core.cmp.PartialEqI64.ne x y ⦃ b => (b = true ↔ ¬ x = y) ⦄ := by simp
  have est (x y : rows.Estimate) : rows.Estimate.Insts.CoreCmpPartialEqEstimate.eq x y = ok (decide (x = y)) := by
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y
    simp only [rows.Estimate.Insts.CoreCmpPartialEqEstimate.eq, array_eq _ u, array_eq _ v, bind_tc_ok, rows.Estimate.mk.injEq, decide_eq_true_eq]
    split_ifs <;> simp [*]
  have est' (x y : rows.Estimate) : rows.Estimate.Insts.CoreCmpPartialEqEstimate.ne x y ⦃ b => (b = true ↔ ¬ x = y) ⦄ := by
    have : rows.Estimate.Insts.CoreCmpPartialEqEstimate.ne x y = ok (!decide (x = y)) := by
      simp [core.cmp.PartialEq.ne.default, est]
    rw [this]; simp
  have base (x y : pingo.params.Row) : pingo.params.Row.Insts.CoreCmpPartialEqRow.eq x y = ok (decide (x = y)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := x; obtain ⟨_, _, _, _, _, _, _, _, _⟩ := y
    simp only [pingo.params.Row.Insts.CoreCmpPartialEqRow.eq, pingo.params.Row.mk.injEq]
    split_ifs <;> simp [*]
  obtain ⟨_, _, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _, _⟩ := b
  simp only [rows.Row.Insts.CoreCmpPartialEqRow.eq, base, kind_eq, array_eq _ u, array_eq _ est', bind_tc_ok,
    rows.Row.mk.injEq, decide_eq_true_eq]
  split_ifs <;> simp [*]
theorem found_eq (o : Option rows.Row) (r) : core.option.Option.Insts.CoreCmpPartialEqOption.eq rows.Row.Insts.CoreCmpPartialEqRow o (some r) =
    ok (decide (o = some r)) := by
  cases o <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, row_same]
theorem bare_at (r a) (v : alloc.vec.Vec U64) : rows.Plan.bare r a v.deref = ok ⟨r, a, false, v, 0#usize, 0#u8⟩ := by
  obtain ⟨w, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 v.deref fun _ _ => rfl)
  rw [rows.Plan.bare, e, bind_tc_ok, show w = v from vec_ext (by rw [← deref_val v, h]; rfl)]
/-- The plan of the text that p holds on the row l. -/
def planOn (p : rows.Plan) (l : Line) : Plan := ⟨l, p.approvers.val, p.closed, nats p.lists.val, p.receivers.val, p.forms.val⟩
theorem built_on {V : Plan → Prop} {p l} (h : IsLine p.row l) (hl : l ∈ allLines) (hV : ∀ z, V z → z.Valid) {y}
    (e : y = if V (planOn p l) then .Ok p else .Err .Refused) : Built V p y :=
  have hp : IsPlan p (planOn p l) := ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  e.trans (if_congr ⟨fun b => ⟨_, hp, b⟩, fun ⟨z, a, b⟩ => hp.same a hl (hV z b).line ▸ b⟩ rfl rfl)
theorem built_off {V : Plan → Prop} {p : rows.Plan} {L : List Line} (hV : ∀ z, V z → z.line ∈ L) (h : ¬ ∃ l ∈ L, IsLine p.row l) :
    Built V p (.Err .Refused) := (if_neg fun ⟨z, a, b⟩ => h ⟨_, hV z b, a.1⟩).symm

theorem new_builds (r a) (v : alloc.vec.Vec U64) : rows.Plan.new r a v.deref ⦃ Built Plan.Online ⟨r, a, false, v, 0#usize, 0#u8⟩ ⦄ := by
  unfold rows.Plan.new
  rw [bare_at, bind_tc_ok]
  step with find_spec as ⟨o, ho⟩
  rw [found_eq, bind_tc_ok]
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (built_off (fun _ b => b.1) fun z => c (decide_eq_true ((ho r).2 ⟨z, rfl, rfl, rfl, rfl⟩)))
  rename_i c
  obtain ⟨⟨l, m, q⟩, -⟩ := (ho r).1 (of_decide_eq_true c)
  have hl := mem_all.2 (.inl m)
  have b {y} := built_on (V := Plan.Online) (p := ⟨r, a, false, v, 0#usize, 0#u8⟩) q hl (fun _ => .inl) (y := y)
  obtain ⟨-, n, f, -⟩ := id q.1
  rw [parted_eq (x := planOn ⟨r, a, false, v, 0#usize, 0#u8⟩ l) ⟨q, rfl, rfl, rfl, rfl, rfl⟩ (fine_all _ hl)]
  simp only [bind_tc_ok, decide_eq_true_eq]
  split_ifs with c1 c2 c3 <;> refine (spec_ok _).2 (b ?_)
  · rw [if_pos ⟨m, rfl, rfl, show l.base.f < a.val by scalar_tac, show a.val ≤ l.base.N by scalar_tac, c3, fun z => by cases z⟩]
  · rw [if_neg fun z => c3 z.2.2.2.2.2.1]
  · rw [if_neg fun z => c2 (by have : a.val ≤ l.base.N := z.2.2.2.2.1; scalar_tac)]
  · rw [if_neg fun z => c1 (by have : l.base.f < a.val := z.2.2.2.1; scalar_tac)]
theorem ahead_builds (r c) (v : alloc.vec.Vec U64) : rows.Plan.ahead r c v.deref ⦃ Built Plan.Ahead ⟨r, 0#usize, false, v, 0#usize, c⟩ ⦄ := by
  unfold rows.Plan.ahead
  rw [bare_at, bind_tc_ok]
  step with ahead_are as ⟨all, ha⟩
  have lp : rows.Plan.ahead_loop ⟨0#usize, all.len⟩ r all false ⦃ b => (b = true ↔ r ∈ all.val) ⦄ := by
    unfold rows.Plan.ahead_loop
    refine index_loop _ (fun n (b : Bool) => b = true ↔ r ∈ all.val.take n) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' b hi e q
      have hi : i.val < all.val.length := by simpa using hi
      simp only [rows.Plan.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, row_same]
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, Bool.or_eq_true, q, decide_eq_true_iff, hy, eq_comm]⟩
    · rintro it it' b e q
      simp only [rows.Plan.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
  step with lp as ⟨b, hb⟩
  rw [listed_iff ha] at hb
  split
  swap
  · rename_i k
    exact (spec_ok _).2 (built_off (fun _ b => b.1) fun z => k (hb.2 z))
  obtain ⟨l, m, q⟩ := hb.1 ‹_›
  have hl := mem_all.2 (.inr (.inl m))
  have b {y} := built_on (V := Plan.Ahead) (p := ⟨r, 0#usize, false, v, 0#usize, c⟩) q hl (fun _ z => .inr (.inl z)) (y := y)
  rw [parted_eq (x := planOn ⟨r, 0#usize, false, v, 0#usize, c⟩ l) ⟨q, rfl, rfl, rfl, rfl, rfl⟩ (fine_all _ hl)]
  simp only [bind_tc_ok, decide_eq_true_eq]
  split_ifs with c1 c2 c3 <;> refine (spec_ok _).2 (b ?_)
  · rw [if_pos ⟨m, show 1 ≤ c.val by scalar_tac, show c.val ≤ 3 by scalar_tac, rfl, rfl, c3, rfl⟩]
  · rw [if_neg fun z => c3 z.2.2.2.2.2.1]
  · rw [if_neg fun z => c2 (by have : c.val ≤ 3 := z.2.2.1; scalar_tac)]
  · rw [if_neg fun z => c1 (by have : 1 ≤ c.val := z.2.1; scalar_tac)]
theorem dealt_builds (r a b) : rows.Plan.dealt r a b ⦃ Built Plan.Dealt ⟨r, a, false, .new _, b, 0#u8⟩ ⦄ := by
  unfold rows.Plan.dealt rows.MOST_RECEIVERS
  step with find_dealt_spec as ⟨o, ho⟩
  rw [found_eq, bind_tc_ok]
  simp only [lift, bind_tc_ok, bare_eq, decide_eq_true_eq]
  by_cases c : o = some r
  swap
  · simp only [if_neg c, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (built_off (fun _ b => b.1) fun z => c ((ho r).2 ⟨z, rfl, rfl⟩))
  obtain ⟨⟨l, m, q⟩, -⟩ := (ho r).1 c
  have hl := mem_all.2 (.inr (.inr m))
  have k {y} := built_on (V := Plan.Dealt) (p := ⟨r, a, false, .new _, b, 0#u8⟩) q hl (fun _ z => .inr (.inr z)) (y := y)
  obtain ⟨-, n, f, -⟩ := id q.1
  have f12 := ((fine_all _ hl).2.2.2.1 (dealt_iff.2.2 _ m)).2
  rw [if_pos c]
  by_cases c0 : r.base.f < a
  swap
  · simp only [if_neg c0, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (k (by rw [if_neg fun z => c0 (by have : l.base.f < a.val := z.2.2.2.2.1; scalar_tac)]))
  simp only [if_pos c0, bind_tc_ok, decide_eq_true_eq]
  split_ifs with c1 c2 c3 c4 <;> refine (spec_ok _).2 (k ?_)
  · rw [if_pos ⟨m, rfl, show 1 ≤ b.val by scalar_tac, show b.val ≤ 6 by scalar_tac, show l.base.f < a.val by scalar_tac,
      show a.val ≤ l.base.N by scalar_tac, rfl, rfl⟩]
  · rw [if_neg fun z => c4 (by have : b.val ≤ 6 := z.2.2.2.1; scalar_tac)]
  · rw [if_neg fun z => c3 (by have : b.val ≤ 6 := z.2.2.2.1; scalar_tac)]
  · rw [if_neg fun z => c2 (by have : 1 ≤ b.val := z.2.2.1; scalar_tac)]
  · rw [if_neg fun z => c1 (by have : a.val ≤ l.base.N := z.2.2.2.2.2.1; scalar_tac)]
theorem close_builds {p x} (h : IsPlan p x) (hv : x.Valid) : rows.Plan.close p ⦃ Built Plan.Online { p with closed := true } ⦄ := by
  have k {y} := built_on (V := Plan.Online) (p := { p with closed := true }) h.1 hv.line (fun _ => .inl) (y := y)
  have e : planOn { p with closed := true } x.line = { x with closed := true } := by
    obtain ⟨-, a, -, b, c, d⟩ := h
    simp only [planOn, a, b, c, d]
  rw [e] at k
  have := h.nums; have := h.2.1; have := h.2.2.2.2.2
  unfold rows.Plan.close
  split_ifs with c1 c2 c3 <;> refine (spec_ok _).2 (k ?_)
  · have on : x.Online := by
      rcases hv with z | z | z
      · exact z
      · have := z.2.1; scalar_tac
      · have : ∀ l ∈ dealtLines, l.base.T = l.base.N := by decide +kernel
        have : x.row.T = x.row.N := this _ z.1
        scalar_tac
    rw [if_pos ⟨on.1, on.2.1, on.2.2.1, on.2.2.2.1, on.2.2.2.2.1, on.2.2.2.2.2.1,
      fun _ => ⟨show x.approvers ≤ x.row.T by scalar_tac, show x.row.T < x.row.N by scalar_tac⟩⟩]
  · rw [if_neg fun z => c3 (by have : x.approvers ≤ x.row.T := (z.2.2.2.2.2.2 rfl).1; scalar_tac)]
  · rw [if_neg fun z => c2 (by have : x.row.T < x.row.N := (z.2.2.2.2.2.2 rfl).2; scalar_tac)]
  · rw [if_neg fun z => c1 (by have : x.forms = 0 := z.2.1; scalar_tac)]
theorem builds : Builds := fun _ r a b c v => ⟨new_builds r a v, ahead_builds r c v, dealt_builds r a b, fun _ _ => close_builds⟩

end Refine.PingoHelped
