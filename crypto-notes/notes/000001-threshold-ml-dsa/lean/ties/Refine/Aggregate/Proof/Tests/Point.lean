import Refine.Aggregate.Proof.Field.Cmp
import Refine.Aggregate.Proof.Table.Eval
import Refine.Aggregate.Proof.Table.Lib
import Refine.Aggregate.Proof.Tests.Shake
import Rust.AggregateVerify.Funs.TableOwn
open aggregate_verify.pins.fields aggregate_verify.pins.pin aggregate_verify.systems.pinned

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Messages ControlFlow

theorem br_some {α : Type} (x : α) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
theorem br_none {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option α) = ok (.Break none) := rfl
theorem res_none (α : Type) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual α none = ok none := rfl
theorem then_some_ok (b : Bool) : core.bool.Bool.then_some b () ⦃ _ => True ⦄ := by
  cases b <;> simp [core.bool.Bool.then_some]
theorem deref_eq {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
  cases v; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
theorem slice_eq_ok (a b : Slice U64) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a b ⦃ _ => True ⦄ :=
  spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b (by intro x y; simp)) fun _ _ => trivial

theorem element_ok (w : Slice U64) (h : w.length = 4) : element 4#usize w ⦃ _ => True ⦄ := by
  unfold element
  step as ⟨s, back, hs⟩
  have : s.length = w.length := by simp [hs, h]
  step*

end Refine.Aggregate.Load.Tie

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Messages ControlFlow Refine.Aggregate.Load.Tie

@[step] theorem drawn_words_spec (key : Slice U64) (tag : Slice U8) (n : Usize) (hk : key.length ≤ 2 ^ 16)
    (ht : tag.length ≤ 2 ^ 16) : drawn_words key tag n ⦃ v => v.val.length = n.val ⦄ := by
  unfold drawn_words drawn_words_loop
  step as ⟨v0, h0⟩
  have l0 : v0.val.length = tag.length := by rw [h0]
  refine spec_bind (range_loop _ key.len (fun k v => v.val.length = tag.length + 8 * k) (fun _ => True) ?_ ?_ _ _
    (by simpa using l0)) fun v _ => ?_
  · intro i it it' v hi hv e
    unfold drawn_words_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, lift]
    have : i.val < key.length := by scalar_tac
    step as ⟨w, hw⟩
    have l8 : (core.num.U64.to_le_bytes w).to_slice.val.length = 8 := by simp
    refine spec_bind (Table.extend_spec _ v _ (fun _ => rfl) (by rw [l8]; scalar_tac)) fun y hy =>
      (spec_ok _).2 (.inl ⟨y, rfl, by rw [hy, List.length_append, l8]; omega⟩)
  · intro it it' s k _ _ e
    unfold drawn_words_loop.body
    dsimp only; rw [e]; simp
  · step as ⟨out, h1, h2⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (shake256_of_spec _ _) fun r hr => (spec_ok _).2 (hr.trans ?_)
    show out.val.length = _
    simp [h1]

@[step] theorem table_point_spec (key : Slice U64) (nv : Usize) (tag : Slice U8) (hk : key.length ≤ 2 ^ 16)
    (ht : tag.length ≤ 2 ^ 16) (hn : nv.val ≤ 2 ^ 16) :
    table_point 4#usize key nv tag ⦃ v => v.val.length = nv.val ⦄ := by
  unfold table_point table_point_loop
  step as ⟨n, hn4⟩
  step as ⟨out, ho⟩
  refine range_loop _ nv (fun k v => v.val.length = k ∧ k ≤ nv.val) _ ?_ ?_ _ _
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩
  · rintro i it it' v hi ⟨hv, -⟩ e
    unfold table_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp only [alloc.vec.Vec.index]
    have : out.slice.length = n.val := ho
    step as ⟨s, hs, hs'⟩
    refine spec_bind (element_ok s (by scalar_tac)) fun x _ => ?_
    step as ⟨w, hw⟩
    exact .inl ⟨w, rfl, by simp [hw, hv], by omega⟩
  · rintro it it' v k hk ⟨h1, h2⟩ e
    unfold table_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega⟩

theorem key_holds_spec [X : aggregate_verify.Ext] (p : Pin) (pre : Slice U64)
    (hw : base.words (X.files p.files).2.2 ⦃ r => ∀ v, r = .Ok v → pre.length + v.val.length ≤ Usize.max ⦄) :
    key_holds 4#usize p pre ⦃ _ => True ⦄ := by
  unfold key_holds
  simp only [Pin.pieces, pins.fields.Pin.key, bind_tc_ok, deref_eq]
  refine spec_bind hw fun r hr => ?_
  rcases r with v | e
  swap
  · simp
  step as ⟨w, hw⟩
  have : w.val.length = pre.length := by rw [hw]; rfl
  refine spec_bind (Table.extend_spec _ w _ (fun _ => rfl) (this ▸ hr v rfl)) fun y _ => ?_
  refine spec_bind (hash_spec _ _ _) fun r _ => ?_
  rcases r with d | e
  swap
  · simp
  refine spec_bind (Pₘ := fun _ => True) ?_ fun s _ => slice_eq_ok _ _
  unfold shake.Digest.words
  simp only [Shake.hw_eq, bind_tc_ok]
  step*

theorem list_test_spec (t : table.terms.Terms 4#usize) (p : Pin) (h : (absTerms t).Formed)
    (hn : p.nv.val ≤ 2 ^ 16) :
    list_test t p ⦃ _ => True ⦄ := by
  unfold list_test
  simp only [pins.fields.Pin.value, pins.fields.Pin.key, pins.fields.Pin.nv, bind_tc_ok, deref_eq, lift]
  split
  · simp
  refine spec_bind (element_ok _ (by scalar_tac)) fun x _ => ?_
  refine spec_bind (table_point_spec _ _ _ (by simp) (by unfold POINT_TAG; simp) (by simpa using hn)) fun q _ => ?_
  refine spec_bind (Table.eval_spec t _ h) fun r _ => ?_
  rcases r with v | e <;> simp only [core.result.Result.ok, br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (Field.E_ne_default_spec _ _) fun b _ => ?_
  split <;> simp

end Refine.Aggregate.Load
