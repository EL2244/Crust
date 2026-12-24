import Refine.NunatakCores.Statement.Forms
import Refine.NunatakCores.Proof.View.Place
import Fips204.Proof.Transform
/-! # The transpose of the matrix is its adjoint -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Refine.SeedEngine Refine.NunatakCores.Proof Finset
open Fips204 (Rq ntt intt multiplyNTT ringProduct matrixVector untransform ntt_eval ntt_intt intt_ntt intt_multiply matrixVectorNTT_intt)

theorem conj_get (a : Rq) (j : Fin 256) : (conj a)[j] = (if j = 0 then 1 else -1) * a[-j] := by
  simp only [conj, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  by_cases h : j = 0
  · subst h; simp
  · have h0 : j.val ≠ 0 := fun e => h (Fin.ext e)
    have e : (-j).val = 256 - j.val := by rw [Fin.neg_def]; show (256 - j.val) % 256 = _; omega
    rw [if_neg h, if_neg h, getElem!_pos a _ (by omega), neg_one_mul]
    simp only [e]
theorem signs (j c : Fin 256) : ((if j = 0 then 1 else -1) * (if -c ≤ -j then 1 else -1) * (if -c = 0 then 1 else -1) : Fq) =
    if j ≤ c then 1 else -1 := by
  have e (x : Fin 256) : (-x).val = (256 - x.val) % 256 := by rw [Fin.neg_def]
  have := j.isLt
  have := c.isLt
  simp only [Fin.le_def, Fin.ext_iff, e, Fin.val_zero]
  split_ifs <;> first | omega | simp
/-- The product with a has the adjoint x ↦ conj (a conj x). -/
theorem adjoint (a w v : Rq) : ∑ j : Fin 256, (conj (ringProduct a (conj w)))[j] * v[j] = ∑ c : Fin 256, w[c] * (ringProduct a v)[c] := by
  have p (x y : Rq) (k : Fin 256) : (ringProduct x y)[k] = ∑ e : Fin 256, (if e ≤ k then 1 else -1) * x[k - e] * y[e] := by
    simp only [ringProduct, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  simp only [conj_get, p, mul_sum, sum_mul]
  rw [sum_comm, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun c _ => sum_congr rfl fun j _ => ?_
  have e : -j - -c = c - j := by abel
  simp only [Equiv.neg_apply, neg_neg, e]
  rw [← signs j c]; ring
/-- The inverse transform of a sum of products. -/
theorem intt_sum (x : Fq) (a b : Fin 6 → Rq) : intt (Vector.ofFn fun i => x * ∑ r, (a r)[i] * (ntt (b r))[i]) =
    Vector.ofFn fun j => x * ∑ r, (ringProduct (intt (a r)) (b r))[j] := by
  have one (r : Fin 6) (i : Fin 256) : (ntt (ringProduct (intt (a r)) (b r)))[i] = (a r)[i] * (ntt (b r))[i] := by
    rw [← intt_multiply, ntt_intt, ntt_intt, Fips204.multiplyNTT_form]; exact Vector.getElem_zipWith ..
  refine (congrArg intt (Vector.ext fun i hi => ?_)).trans (intt_ntt _)
  have := ntt_eval (Vector.ofFn fun j => x * ∑ r, (ringProduct (intt (a r)) (b r))[j]) ⟨i, hi⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
  rw [this]
  simp only [← Fin.getElem_fin, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun r _ => (one r ⟨i, hi⟩).symm.trans (ntt_eval _ ⟨i, hi⟩))
theorem dot_range (n : ℕ) (f g : ℕ → Fq) : dot ((List.range n).map f) ((List.range n).map g) = ∑ l ∈ range n, f l * g l := by
  rw [dot, List.zipWith_map, List.zipWith_self]; rfl
theorem flat_polysAt (n : ℕ) (v : List Fq) (h : v.length = 256 * n) : flat (polysAt n v 0) = v := by
  refine List.ext_getElem (by simp [flat, h]) fun l h1 h2 => ?_
  simp only [flat, polysAt, List.getElem_map, List.getElem_range]
  rw [place_byPlace _ (by omega), Nat.mul_zero, Nat.zero_add, getElem!_pos v l h2]
theorem dot_flat {n : ℕ} (x y : Vector Rq n) : dot (flat x) (flat y) = ∑ i : Fin n, ∑ j : Fin 256, x[i][j] * y[i][j] := by
  rw [flat, flat, dot_range, mul_comm 256 n, ← Fin.sum_univ_eq_sum_range (fun l => place x l * place y l), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := j.isLt
  have e1 : (j.val + 256 * i.val) / 256 = i.val := by omega
  have e2 : (j.val + 256 * i.val) % 256 = j.val := by omega
  simp only [finProdFinEquiv_apply_val, place, e1, e2, getElem!_pos x i.val i.isLt, getElem!_pos y i.val i.isLt,
    getElem!_pos x[i.val] j.val j.isLt, getElem!_pos y[i.val] j.val j.isLt, Fin.getElem_fin]
theorem transposes_holds : Transposes := by
  intro A w v hw hv
  have e1 : transposed A w = flat (Vector.ofFn fun s : Fin 5 => conj (Vector.ofFn fun j =>
      -eighth * ∑ r : Fin 6, (ringProduct (intt A[r][s]) (conj (polysAt 6 w 0)[r]))[j])) := by
    simp only [transposed, hw, Nat.div_self (by decide : 0 < 1536), List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact congrArg flat (congrArg Vector.ofFn (funext fun s => congrArg conj (intt_sum _ (fun r => A[r][s]) _)))
  have e2 : times A v = flat (matrixVector (untransform A) (polysAt 5 v 0)) := by
    simp only [times, hv, Nat.div_self (by decide : 0 < 1280), List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      matrixVectorNTT_intt]
  rw [e1, e2]
  generalize hW : polysAt 6 w 0 = W
  generalize hV : polysAt 5 v 0 = V
  rw [← flat_polysAt 5 v hv, ← flat_polysAt 6 w hw, hW, hV, dot_flat, dot_flat]
  have left (s : Fin 5) (j : Fin 256) : (Vector.ofFn fun s : Fin 5 => conj (Vector.ofFn fun j =>
      -eighth * ∑ r : Fin 6, (ringProduct (intt A[r][s]) (conj W[r]))[j]))[s][j] =
      -eighth * ∑ r : Fin 6, (conj (ringProduct (intt A[r][s]) (conj W[r])))[j] := by
    simp only [conj_get, ← mul_sum]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [← Fin.getElem_fin, conj_get]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    ring
  have right (r : Fin 6) (c : Fin 256) : (matrixVector (untransform A) V)[r][c] = ∑ s : Fin 5, (ringProduct (intt A[r][s]) V[s])[c] := by
    simp only [matrixVector, untransform, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  simp only [left, right, mul_assoc, ← mul_sum]
  refine congrArg (-eighth * ·) ?_
  simp only [sum_mul, mul_sum]
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun (c : Fin 256) (s : Fin 5) => W[r][c] * (ringProduct (intt A[r][s]) V[s])[c])]
  exact sum_congr rfl fun s _ => adjoint _ _ _

end Refine.NunatakCores.Prep
