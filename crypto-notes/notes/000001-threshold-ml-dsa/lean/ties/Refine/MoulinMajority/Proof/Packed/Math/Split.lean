import Refine.MoulinMajority.Proof.Packed.Math.Lagrange
/-! # A Lagrange weight as a product of two parts -/
namespace Refine.Moulin.Pk
open Rust moulin_core
open Finset
variable {K : Type} [_root_.Field K]

theorem prod_filter_ne (n a : ℕ) (h : ℕ → K) :
    (((List.range n).filter (· ≠ a)).map h).prod = ∏ b ∈ (range n).erase a, h b := by
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _)]
  congr 1; ext b; simp [and_comm]

theorem list_prod_range (B : List K) (f : K → K) : (B.map f).prod = ∏ i ∈ range B.length, f (B.getD i 0) := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, prod_range_succ']; simp [mul_comm]

theorem weightG_split (A B : List K) {s : ℕ} (hs : s < A.length) (x : K) :
    weightG (A ++ B) s x = (∏ r ∈ (range A.length).erase s, (x - A.getD r 0) * (A.getD s 0 - A.getD r 0)⁻¹) *
      (B.map fun z => (x - z) * (A.getD s 0 - z)⁻¹).prod := by
  unfold weightG belowG
  rw [prod_filter_ne, prod_filter_ne, ← prod_inv_distrib, mul_comm, ← prod_mul_distrib, list_prod_range]
  have hsplit : (range (A ++ B).length).erase s = ((range A.length).erase s).disjUnion
      ((range B.length).map (addLeftEmbedding A.length)) (by
        rw [Finset.disjoint_left]; intro b h1 h2
        simp at h1 h2; omega) := by
    ext b
    simp only [mem_erase, mem_range, List.length_append, mem_disjUnion, mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hb : b < A.length
      · exact Or.inl ⟨h1, hb⟩
      · exact Or.inr ⟨b - A.length, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, by omega⟩
  rw [hsplit, prod_disjUnion, prod_map]
  have hA : ∀ r ∈ (range A.length).erase s, (x - (A ++ B).getD r 0) * ((A ++ B).getD s 0 - (A ++ B).getD r 0)⁻¹ =
      (x - A.getD r 0) * (A.getD s 0 - A.getD r 0)⁻¹ := by
    intro r hr; simp at hr
    rw [List.getD_append _ _ _ _ hr.2, List.getD_append _ _ _ _ hs]
  rw [prod_congr rfl hA]
  congr 1
  apply prod_congr rfl; intro i hi; simp at hi
  simp only [addLeftEmbedding_apply]
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ hs]
  simp
end Refine.Moulin.Pk
