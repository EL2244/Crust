import Refine.NunatakCores.Proof.Pool.Base
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
theorem sum_take {α : Type} (f : α → ℕ) (l : List α) {i : ℕ} (h : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] ∧ ((l.take (i + 1)).map f).sum ≤ (l.map f).sum := by
  refine ⟨by rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton], ?_⟩
  conv_rhs => rw [← List.take_append_drop (i + 1) l, List.map_append, List.sum_append]
  omega

theorem bytes_planes (v : alloc.vec.Vec (alloc.vec.Vec U64)) (bits : Usize) (h : bits.val + (v.val.map fun b => 64 * b.val.length).sum ≤ Usize.max) :
    pool.Pool.bytes_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ bits v ⦃ r => r.val = bits.val + (v.val.map fun b => 64 * b.val.length).sum ⦄ := by
  unfold pool.Pool.bytes_loop0_loop0
  refine index_loop _ (fun k (x : Usize) => x.val = bits.val + ((v.val.take k).map fun b => 64 * b.val.length).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := sum_take (fun b : alloc.vec.Vec U64 => 64 * b.val.length) v.val hi
    simp only [pool.Pool.bytes_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e hx
    simp only [pool.Pool.bytes_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩

theorem bytes_items (v : alloc.vec.Vec pool.Held) (h : (v.val.map fun h => itemBits h.item).sum ≤ Usize.max) :
    pool.Pool.bytes_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ v 0#usize ⦃ r => r.val = (v.val.map fun h => itemBits h.item).sum ⦄ := by
  unfold pool.Pool.bytes_loop0
  refine index_loop _ (fun k (x : Usize) => x.val = ((v.val.take k).map fun h => itemBits h.item).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := sum_take (fun h : pool.Held => itemBits h.item) v.val hi
    rw [h1, ← hx] at h2 ⊢
    replace h2 := h2.trans h
    clear h h1 hx
    simp only [pool.Pool.bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    generalize v.val[i.val] = y at h2 ⊢
    have hb := bytes_planes y.item.bits
    simp only [itemBits] at h2 ⊢
    generalize (y.item.bits.val.map fun b => 64 * b.val.length).sum = s at h2 hb ⊢
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    obtain ⟨g, eg, hg⟩ := spec_imp_exists (hb f (by scalar_tac))
    simp only [eg, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e hx
    simp only [pool.Pool.bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩

theorem bytes_attempts (v : alloc.vec.Vec pool.Open) (w bits : Usize) (hw : ∀ a ∈ v.val, a.data.w.val ≠ [])
    (h : bits.val + (v.val.map fun a => attemptBits w.val a.data).sum ≤ Usize.max) :
    pool.Pool.bytes_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ v w bits ⦃ r => r.val = bits.val + (v.val.map fun a => attemptBits w.val a.data).sum ⦄ := by
  unfold pool.Pool.bytes_loop1
  refine index_loop _ (fun k (x : Usize) => x.val = bits.val + ((v.val.take k).map fun a => attemptBits w.val a.data).sum) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := sum_take (fun a : pool.Open => attemptBits w.val a.data) v.val hi
    have h0 : (0#usize).val < v.val[i.val].data.w.val.length := List.length_pos_iff.2 (hw _ (List.getElem_mem hi))
    have e0 : v.val[i.val].data.w.val.head? = some v.val[i.val].data.w.val[(0#usize).val] := by
      rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem h0
    rw [h1] at h2 ⊢
    generalize ((v.val.take i.val).map fun a => attemptBits w.val a.data).sum = s at hx h2
    generalize (v.val.map fun a => attemptBits w.val a.data).sum = t at h h2
    simp only [attemptBits, e0, Option.elim] at h2 ⊢
    simp only [pool.Pool.bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, index_eq _ _ h0]
    generalize v.val[i.val].data.w.val[(0#usize).val] = y at h2 ⊢
    step as ⟨a, ha⟩
    rw [vec_len_val] at ha
    rw [← ha] at h2 ⊢
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨j, hj⟩
    have hj' : j = 256#usize := by scalar_tac
    subst hj'
    step as ⟨k, hk⟩
    step as ⟨l, hl⟩
    step as ⟨m, hm⟩
    step as ⟨n, hn⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e hx
    simp only [pool.Pool.bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
end Pool

@[step] theorem pool_default_spec : pool.Pool.Insts.CoreDefaultDefault.default ⦃ p => p.items.val = [] ∧ p.attempts.val = [] ⦄ := by
  unfold pool.Pool.Insts.CoreDefaultDefault.default
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  exact ⟨hv, hw⟩

theorem counts_holds : Counts := by
  refine ⟨spec_mono pool_default_spec fun p h => by simp [memory, h.1, h.2], fun p w hw h => ?_⟩
  unfold pool.Pool.bytes
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (Pool.bytes_items p.items (by omega))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Pool.bytes_attempts p.attempts w a hw (by omega))
  simp only [ea, eb, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

end Refine.NunatakCores
