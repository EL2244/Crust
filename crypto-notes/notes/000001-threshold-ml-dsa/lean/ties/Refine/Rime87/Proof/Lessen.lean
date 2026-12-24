import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.Keycheck
/-! # estimate.rs: with no estimates nothing is taken off -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime

theorem lessen_poly_zero (acc : Array I64 256#usize) (h : ∀ j < 256, (acc.val[j]!).val = 0) (p : Poly) :
    estimate.lessen_poly acc p ⦃ r => r = p ⦄ := by
  unfold estimate.lessen_poly estimate.lessen_poly_loop
  refine index_loop _ (fun _ x => x = p) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' x hi e rfl
    unfold estimate.lessen_poly_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index _ i hi) fun a ha => spec_bind (Key.shr_val a _ 16 rfl (by decide)) fun b hb => ?_
    have hb : b.val = 0 := by rw [hb, ha, h _ hi]; rfl
    have z : (IScalar.cast .I32 b).val = 0 := by rw [Kern.cast_64_32 b (by omega), hb]
    generalize IScalar.cast .I32 b = b' at z
    refine spec_bind (array_index _ i hi) fun c hc => spec_bind (I32.sub_spec (by scalar_tac) (by scalar_tac)) fun d hd => ?_
    obtain rfl : d = c := by scalar_tac
    refine spec_bind (Array.update_spec x i d (by simpa using hi)) fun q hq => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hq, hc]
    refine Aeneas.Std.Array.ext _ _ ?_
    rw [Array.set_val_eq, getElem!_pos x.val i.val (by simpa using hi), List.set_getElem_self]
  · rintro it it' _ e rfl
    unfold estimate.lessen_poly_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem keep_at (v : alloc.vec.Vec Poly) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Poly) v i ⦃ r => r.2 r.1 = v ⦄ := by
  step as ⟨y, h1, h2⟩
  rw [h2, h1]; exact alloc.vec.Vec.ext _ _ (by simp)
/-- A share with no estimates is left as it is. -/
theorem lessen_none (row : params.Row) (hl : Is87 row.level) (a : share.Share) (ha : a.estimates.val = []) (s : U16)
    (x : arith.Pair) (hx : Sized x) : estimate.lessen row a s x ⦃ r => r = x ⦄ := by
  have k6 := hl.k
  have l5 := hl.l'
  have hx1 := hx.1
  have hx2 := hx.2
  unfold estimate.lessen
  step as ⟨n, hn⟩
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64) fun _ _ => rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ _ n e) fun v hv => ?_
  have z : ∀ j < 15, ∀ k < 256, ((v.val[j]!).val[k]!).val = 0 := fun j hj k hk => by
    rw [hv.1, getElem!_pos (List.replicate ..) j (by simp; omega), List.getElem_replicate,
      Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk)]; rfl
  have hlen : v.val.length = 15 := by rw [hv.1, List.length_replicate]; omega
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold estimate.lessen_loop0 estimate.lessen_loop1 estimate.lessen_loop2
  refine spec_bind (index_loop _ (fun _ y => y = v) (fun y => y = v) _ _ _ (by simp) rfl ?_ ?_) ?_
  · intro i _ _ _ hi; rw [vec_len_val, ha] at hi; simp at hi
  · rintro it it' _ e rfl
    unfold estimate.lessen_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  intro v' hv'
  rw [hv']
  refine spec_bind (index_loop _ (fun _ y => y = (x, v)) (fun y => y = (x, v)) _ _ _ (by simp) rfl ?_ ?_) ?_
  · rintro i it it' _ hi e rfl
    unfold estimate.lessen_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index _ i (by omega)) fun w hw => spec_bind (keep_at x.one i (by omega)) ?_
    rintro ⟨y, back⟩ hb
    refine spec_bind (lessen_poly_zero w (hw ▸ z _ (by omega)) y) fun y' hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, show back y = x.one from hb]
  · rintro it it' _ e rfl
    unfold estimate.lessen_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rintro _ rfl
  refine index_loop _ (fun _ y => y = (x, v)) (fun y => y = x) _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' _ hi e rfl
    unfold estimate.lessen_loop2.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun j hj => ?_
    refine spec_bind (vec_index _ j (by omega)) fun w hw => spec_bind (keep_at x.two i (by omega)) ?_
    rintro ⟨y, back⟩ hb
    refine spec_bind (lessen_poly_zero w (hw ▸ z _ (by omega)) y) fun y' hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, show back y = x.two from hb]
  · rintro it it' _ e rfl
    unfold estimate.lessen_loop2.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
end Rime.Mldsa87.MaskedForm.Tie
