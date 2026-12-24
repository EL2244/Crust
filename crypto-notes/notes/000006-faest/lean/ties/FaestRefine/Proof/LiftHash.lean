import FaestRefine.Proof.Basic
import Faest.Proof.HashLin
/-! vole.rs: VOLEHash -/
namespace FaestRefine.Lift
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem bang {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
theorem tab_bang {α : Type} [Inhabited α] {n i : Nat} (f : Nat → α) (h : i < n) : (tab n f)[i]! = f i := by simp [tab, h]
theorem repeat_bang {α : Type} [Inhabited α] (n : Usize) (a : α) {i : Nat} (h : i < n.val) : (Array.repeat n a).val[i]! = a := by
  simp [-List.reduceReplicate, h]
theorem list_ext {α : Type} [Inhabited α] {n : Nat} {l : List α} {v : Vector α n} (hl : l.length = n)
    (h : ∀ j (hj : j < n), l[j]! = v[j]) : l = v.toList :=
  List.ext_getElem (by simpa) fun j h1 _ => by rw [bang, h j (hl ▸ h1), Vector.getElem_toList]
theorem vec_bang {n : Nat} (v : Vector K n) (j : Nat) : v.toList[j]! = v.getD j 0 := by
  by_cases h : j < n <;> simp [Vector.getD, h]; rfl

theorem ofBits_drop {n : Nat} (x : BitVec n) (s k : Nat) : ofBits k ((toBits x).drop s) = x.extractLsb' s k :=
  bv_ext fun i hi => by
    rw [getLsbD_ofBits, BitVec.getLsbD_extractLsb', ← toBits_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getD_eq_getElem?_getD]
/-- The last point of a challenge has 64 bits, and zeros follow. -/
theorem chT_eq {i : Nat} (ch : BitVec (i * 128 + 64)) : E.C.chT ch i = E.C.chF ch i :=
  congrArg GF.mk (bv_ext fun j (hj : j < 128) => by
    by_cases h : j < 64
    · simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', h]
    · simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', h, hj, BitVec.getLsbD_of_ge ch (i * 128 + j) (by omega)])

theorem horner_row_spec (sums points : Std.Array K 5#usize) (rows : Slice K) (row : Usize) (h : row.val < rows.length) :
    vole.horner_loop0_loop0 ⟨0#usize, 5#usize⟩ sums points rows row
      ⦃ r => ∀ j < 5, r.val[j]! = sums.val[j]! * points.val[j]! + rows.val[row.val]! ⦄ := by
  refine spec_mono (fill_loop _ (fun j v => v = sums.val[j]! * points.val[j]! + rows.val[row.val]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro i it it' x _ hi e _ hx
    simp only [vole.horner_loop0_loop0.body, e, bind_tc_ok]
    step*
    simp only [bang, ← hx i.val (.inr le_rfl), *]
  · intro it it' x e
    simp [vole.horner_loop0_loop0.body, e]

theorem horner_spec (sums points : Std.Array K 5#usize) (rows : Slice K) :
    vole.horner sums points rows ⦃ r => ∀ j < 5, r.val[j]! = rows.val.foldl (fun acc a => acc * points.val[j]! + a) sums.val[j]! ⦄ := by
  unfold vole.horner vole.horner_loop0
  refine index_loop _ (fun k (r : Std.Array K 5#usize) => ∀ j < 5,
    r.val[j]! = (rows.val.take k).foldl (fun acc a => acc * points.val[j]! + a) sums.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [vole.horner_loop0.body, e, bind_tc_ok]
    step with horner_row_spec as ⟨y, hy⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hy j hj, hx j hj, List.take_succ_eq_append_getElem (by scalar_tac), List.foldl_append, getElem!_pos rows.val _ (by scalar_tac)]
    rfl
  · intro it it' x e hx
    simpa [vole.horner_loop0.body, e] using hx

theorem _root_.FaestRefine.vole_hash_spec (b : Bytes 136#usize) (ch : E.C.Ch1) (h : Enc b.val ch) (rows : Slice K) (x : Vector K E.ell)
    (hx : rows.val = x.toList) (masks : Std.Array K 10#usize) (m : Vector K 10) (hm : masks.val = m.toList) :
    vole.vole_hash b rows masks ⦃ r => r.val = (E.C.voleHash ch x m).toList ⦄ := by
  unfold vole.vole_hash
  simp only [params.DEGREE]
  step*
  step with horner_spec as ⟨a, ha⟩
  step*
  step with horner_spec as ⟨sums, hs⟩
  have hw : ∀ j < 4, weights.val[j]! = E.C.chF ch j := fun j hj => by
    rw [weights_post, tab_bang _ hj, s_post, List.slice, List.drop_zero, bits_take, List.drop_take, ofBits_take _ (by omega)]
    exact congrArg GF.mk (by rw [Array.val_to_slice, h, ofBits_drop, Nat.mul_comm 128])
  have hp : ∀ j < 5, points.val[j]! = E.C.vhS ch j := fun j hj => by
    have : E.C.vhS ch j = E.C.chF ch (4 + j) := by
      unfold vhS; split
      · rfl
      · rw [chT_eq, show j = 4 by omega]
    rw [points_post, tab_bang _ hj, s1_post, bits_drop, List.drop_drop, this]
    exact congrArg GF.mk (by rw [Array.val_to_slice, h, ofBits_drop, show 8 * 64 + 128 * j = (4 + j) * 128 by omega])
  have hh : ∀ j < 5, sums.val[j]! = horner (E.C.vhS ch j) (E.C.vh0 x m) := fun j hj => by
    rw [hs j hj, ha j hj, hp j hj, s2_post, i_post, hx, Array.val_to_slice, hm, horner, vh0, List.foldl_append, g_post,
      repeat_bang _ _ hj]
    rfl
  refine spec_mono (fill_loop _ (fun j v => ∀ hj : j < 4, v = (E.C.voleHash ch x m)[j]) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => list_ext (by simp) fun j hj => hr.1 j (by simp) hj hj
  · intro j it it' y _ hj e _ _
    simp only [vole.vole_hash_loop.body, e, bind_tc_ok]
    step*
    refine ⟨g6, fun hj => ?_, by rw [a_post]⟩
    rw [voleHash_getElem _ _ _ _ _ hj, ← hw _ hj, ← hh 0 (by omega), ← hh _ (by omega), ← vec_bang, ← hm]
    simp only [bang, *]
  · intro it it' x e
    simp [vole.vole_hash_loop.body, e]

end FaestRefine.Lift
