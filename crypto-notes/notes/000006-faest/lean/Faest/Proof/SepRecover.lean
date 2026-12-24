import Faest.Proof.SepDefs
/-! The hidden leaf key gives the signing key. -/
namespace Faest.Sep
open Ctx

theorem recovers {C : Ctx} (hP : ParamsOK C.P) (pre : ∀ x k, (C.ext x k).setWidth C.P.lam = k) : Recovers C := by
  intro k pk σ z uh i _ hs hi
  have hn : σ.nodes.toList.take (C.revealed z.δ).length = (C.revealed z.δ).map fun α => (C.fullKeys z.iv z.r).getD α 0 := by
    have := pad_take (T := C.P.Topen) ((C.revealed z.δ).map fun α => (C.fullKeys z.iv z.r).getD α 0)
      (by simpa [Narrow] using hs.narrow)
    rw [List.length_map] at this
    rw [hs.nodes]; exact this
  have size : (C.openedKeys z.iv z.δ σ.nodes.toList).size = 2 * C.P.L - 1 := by
    unfold openedKeys expandTree
    have a (l : List (Nat × C.Key)) (k : Array C.Key) : (l.foldl (fun k an => k.setIfInBounds an.1 an.2) k).size = k.size := by
      induction l generalizing k with
      | nil => rfl
      | cons x l ih => rw [List.foldl_cons, ih]; simp
    rw [← show C.noKeys.size = 2 * C.P.L - 1 by simp [noKeys], ← a ((C.revealed z.δ).zip σ.nodes.toList) C.noKeys]
    generalize List.foldl _ C.noKeys _ = k
    generalize List.range (C.P.L - 1) = l
    induction l generalizing k with
    | nil => rfl
    | cons x l ih => rw [List.foldl_cons, ih]; split <;> simp
  have row : (C.streams z.iv (C.leaves uh z.iv ((C.openedKeys z.iv z.δ σ.nodes.toList).setIfInBounds
      (C.P.pos i (C.idx z.δ i)) (leafKey C z i)))).getD i [] =
      (C.streams z.iv (C.leaves uh z.iv (C.fullKeys z.iv z.r))).getD i [] := by
    rw [streams_leaves, streams_leaves, range_map_getD _ _ hi, range_map_getD _ _ hi]
    refine range_map_congr fun j hj => ?_
    by_cases e : j = C.idx z.δ i
    · subst e
      simp only [leafAt, getD_setIfInBounds, size, Params.pos_lt hP hi hj, and_self, ite_true, leafKey]
    · rw [← leafAt_honest uh z.iv hP z.r z.δ hn hi hj e]
      simp only [leafAt, getD_setIfInBounds]
      rw [ite_eq_right fun h => e (Params.pos_inj hP hi (idx_lt z.δ i) hi hj h.1).2.symm]
  have hR := shaped_streams uh z.iv (C.fullKeys z.iv z.r)
  simp only [keyOfLeaf, ← hs.chal, row]
  rw [hs.c, hs.d]
  generalize C.streams z.iv (C.leaves uh z.iv (C.fullKeys z.iv z.r)) = R at hR
  have us (j) (hj : j < C.P.tau) : ((R.zipIdx.map fun (l, i) => convert (C.P.d i) l).map (·.1)).getD j 0 =
      (convert (C.P.d j) (R.getD j [])).1 := by
    have : j < R.length := hR.1 ▸ hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  refine Eq.trans (congrArg _ ?_) (pre pk.x k)
  simp only [signerPre]
  split
  · subst i
    rw [us 0 hi]; simp [BitVec.xor_assoc]
  · rw [vector_ofFn_getD _ _ (show i - 1 < C.P.tau - 1 by omega)]
    simp only [show i - 1 + 1 = i by omega, us i hi]
    generalize (convert (C.P.d i) (R.getD i [])).1.setWidth C.P.ell = y
    generalize BitVec.setWidth C.P.ell (List.getD _ 0 0) = u
    ext; simp

end Faest.Sep
