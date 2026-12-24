import Ml87.Fips204.Proof.Ntt
import Ml87.Fips204.Proof.Ring
-- A copy of `Fips204.Proof.Products` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Az - c t1 2^d is w - c s2 + c t0, and c s is short -/
namespace Fips204
open Finset Common
variable {n k l : ℕ}

theorem add_get (v w : Vector Rq n) (i : ℕ) (h : i < n) : (add v w)[i].get = v[i].get + w[i].get := by
  simp only [add, Vector.getElem_zipWith]; exact funext fun _ => Vector.getElem_zipWith ..
theorem sub_get (v w : Vector Rq n) (i : ℕ) (h : i < n) : (sub v w)[i].get = v[i].get - w[i].get := by
  simp only [sub, Vector.getElem_zipWith]; exact funext fun _ => Vector.getElem_zipWith ..
theorem scalar_get (c : Rq) (v : Vector Rq n) (i : ℕ) (h : i < n) : (scalarVectorNTT c v)[i].get = c.get * v[i].get := by
  simp only [scalarVectorNTT, Vector.getElem_map, multiplyNTT_get]
theorem matrix_get (M : Vector (Vector Rq l) k) (v : Vector Rq l) (i : ℕ) (h : i < k) :
    (matrixVectorNTT M v)[i].get = ∑ j : Fin l, M[i][j.val].get * v[j.val].get := matrixVectorNTT_get M v ⟨i, h⟩
theorem nadd (a c : Fin 256 → Fq) : Ntt.ntt (a + c) = Ntt.ntt a + Ntt.ntt c := funext fun k => by simp [Ntt.ntt, add_mul, sum_add_distrib]
theorem nsub (a c : Fin 256 → Fq) : Ntt.ntt (a - c) = Ntt.ntt a - Ntt.ntt c := funext fun k => by simp [Ntt.ntt, sub_mul]
theorem approx (A : Vector (Vector Rq l) k) (y s1 : Vector Rq l) (s2 t0 T : Vector Rq k) (c : Rq)
    (hT : add ((matrixVectorNTT A (s1.map ntt)).map intt) s2 = add T t0) :
    (sub (matrixVectorNTT A ((add y ((scalarVectorNTT c (s1.map ntt)).map intt)).map ntt)) (scalarVectorNTT c (T.map ntt))).map intt =
      add (sub ((matrixVectorNTT A (y.map ntt)).map intt) ((scalarVectorNTT c (s2.map ntt)).map intt)) ((scalarVectorNTT c (t0.map ntt)).map intt) := by
  refine Vector.ext fun i hi => get_ext ?_
  have e := congrArg (fun v : Vector Rq k => Ntt.ntt v[i].get) hT
  simp only [add_get, sub_get, scalar_get, matrix_get, Vector.getElem_map, intt_get, ntt_get, nadd, Ntt.ntt_intt] at e ⊢
  refine Ntt.intt_eq ?_
  simp only [nadd, nsub, Ntt.ntt_intt, mul_add, sum_add_distrib, mul_left_comm _ c.get, ← mul_sum]
  rw [eq_sub_of_add_eq e]
  ring
theorem short (a : R) (s : Vector R n) (eta : ℕ) (hs : norm s ≤ eta) (i : ℕ) (hi : i < n) (j : Fin 256) : ∃ x : ℤ,
    x.natAbs ≤ (∑ e : Fin 256, a[e].natAbs) * eta ∧ ((scalarVectorNTT (ntt (toRq a)) ((modq s).map ntt)).map intt)[i].get j = x := by
  refine ⟨mul1 a.get s[i].get j, ?_, ?_⟩
  · rw [mul1, ← Equiv.sum_comp (Equiv.subLeft j), sum_mul]
    rw [Equiv.sum_comp (Equiv.subLeft j) fun e => (if e ≤ j then a.get (j - e) else -a.get (j - e)) * s[i].get e,
      ← Equiv.sum_comp (Equiv.subLeft j) fun e => a[e].natAbs * eta]
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
    have := (norm_le s eta).1 hs ⟨i, hi⟩ e
    rw [Int.natAbs_mul, apply_ite Int.natAbs, Int.natAbs_neg, ite_self]
    exact Nat.mul_le_mul le_rfl this
  · have e := congrArg (Ntt.elt · ⟨i, hi⟩) (scaled a (modq s))
    simp only [elt_flat, elt_scale] at e
    refine (congrFun e j).trans (Eq.symm ((map_mul1 (Int.castRingHom Fq) _ _ j).trans ?_))
    congr 1
    funext e
    simp [modq, toRq, Vector.get_eq_getElem]
end Fips204
