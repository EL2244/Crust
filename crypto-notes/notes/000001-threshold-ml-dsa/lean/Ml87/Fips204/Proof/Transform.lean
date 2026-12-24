import Ml87.Fips204.Proof.Ntt
-- A copy of `Fips204.Proof.Transform` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The transform and the products of the ring, in the terms of the claims -/
namespace Fips204
open Finset Common
variable {n k l : ℕ}

theorem ringProduct_get (a b : Rq) : (ringProduct a b).get = mul1 a.get b.get := funext fun _ => Vector.getElem_ofFn ..
/-- Evaluation at a root of X^256 + 1 in any ring turns mul1 into a product. -/
theorem eval_mul1 {S : Type} [CommRing S] {x : S} (hx : x ^ 256 = -1) (a b : Fin 256 → S) :
    ∑ k, mul1 a b k * x ^ (k : ℕ) = (∑ k, a k * x ^ (k : ℕ)) * ∑ k, b k * x ^ (k : ℕ) := by
  simp only [mul1, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => a m * x ^ (m : ℕ) * (b e * x ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hm := m.isLt
  have he := e.isLt
  by_cases h : (m : ℕ) + e < 256
  · rw [if_pos (by rw [Fin.le_def, Fin.val_add]; omega), show ((m + e : Fin 256) : ℕ) = m + e by rw [Fin.val_add]; omega]
    ring
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    have h2 : x ^ (m : ℕ) * x ^ (e : ℕ) = -x ^ ((m + e : Fin 256) : ℕ) := by rw [← pow_add, ← h1, pow_add, hx]; ring
    rw [if_neg (by rw [Fin.le_def]; omega)]
    linear_combination (-a m * b e) * h2
theorem ntt_mul1 (a b : Fin 256 → Fq) : Ntt.ntt (mul1 a b) = Ntt.ntt a * Ntt.ntt b := funext fun i => eval_mul1 (Ntt.root_pow i) a b
theorem intt_multiply (a b : Rq) : intt (multiplyNTT (ntt a) (ntt b)) = ringProduct a b :=
  get_ext (by rw [intt_get, multiplyNTT_get, ntt_get, ntt_get, ringProduct_get]; exact Ntt.intt_eq (ntt_mul1 _ _))
/-- The product with a challenge or any other ring element, on each element of a vector. -/
theorem scalar_intt (c : Rq) (v : Vector Rq n) : (scalarVectorNTT (ntt c) (v.map ntt)).map intt = v.map (ringProduct c) :=
  Vector.ext fun i hi => by simp only [scalarVectorNTT, Vector.getElem_map, intt_multiply]
theorem flat_matrixVector (A : Vector (Vector Rq l) k) (v : Vector Rq l) :
    flat (matrixVector A v) = fun x => ∑ j : Fin l, ringMul A[x.divNat][j].get (flat v) j x.modNat := by
  funext x
  simp only [flat, matrixVector, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  refine sum_congr rfl fun j _ => ?_
  rw [ringMul_eq, elt_flat]
  exact congrFun (ringProduct_get _ _) x.modNat
theorem matrixVectorNTT_intt (A : Vector (Vector Rq l) k) (v : Vector Rq l) :
    (matrixVectorNTT A (v.map ntt)).map intt = matrixVector (untransform A) v := by
  refine flat_ext ?_
  rw [applied, flat_matrixVector]
  simp only [untransform, Fin.getElem_fin, Vector.getElem_map, intt_get]

end Fips204
