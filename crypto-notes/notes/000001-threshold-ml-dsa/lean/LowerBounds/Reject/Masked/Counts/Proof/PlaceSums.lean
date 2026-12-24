import LowerBounds.Reject.Masked.Counts.Proof.PlaceTable
import LowerBounds.Reject.Masked.Counts.Proof.PlaceMean
/-! # Sums over the coalitions of the chain -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Place
open Finset

/-- A coalition of the chain: the places that it misses, inside the block of 8 or of 9, and the outsiders that it lacks. -/
@[ext] structure Idx where
  A : Finset (Fin 17)
  O : Finset (Fin 8)
  some : A.Nonempty
  inside : ∀ i ∈ A, ∀ j ∈ A, blk 3 i = blk 3 j
  nine : #A + #O = 9

instance : Finite Idx := Finite.of_injective (fun p : Idx => (p.A, p.O)) fun _ _ h =>
  Idx.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Fintype Idx := Fintype.ofFinite _

instance : DecidableEq Idx := Classical.decEq _

theorem mem_cell {r β : ℕ} {i : Fin 17} : i ∈ cell r β ↔ blk r i = β := by simp [cell]

theorem sum_idx {r β : ℕ} (hr : r ∈ range 4) (hβ : β ∈ range (blocks r)) (G : Finset (Fin 17) → Finset (Fin 8) → ℝ) :
    ∑ p : Idx, (if p.A ⊆ cell r β then G p.A p.O else 0) =
      ∑ a ∈ Icc 1 (size r β), ∑ A ∈ powersetCard a (cell r β), ∑ O ∈ powersetCard (9 - a) univ, G A O := by
  obtain ⟨h1, h2, -⟩ := card_cell r hr β hβ
  simp_rw [← sum_product']
  rw [← sum_filter, sum_sigma']
  have key : ∀ q ∈ (Icc 1 (size r β)).sigma fun a => powersetCard a (cell r β) ×ˢ powersetCard (9 - a) (univ : Finset (Fin 8)),
      1 ≤ q.1 ∧ q.1 ≤ 9 ∧ q.2.1 ⊆ cell r β ∧ #q.2.1 = q.1 ∧ #q.2.2 = 9 - q.1 := fun q hq => by
    obtain ⟨a, b⟩ := mem_sigma.1 hq
    obtain ⟨b, c⟩ := mem_product.1 b
    exact ⟨(mem_Icc.1 a).1, (mem_Icc.1 a).2.trans h2, (mem_powersetCard.1 b).1, (mem_powersetCard.1 b).2, (mem_powersetCard.1 c).2⟩
  refine sum_bij' (fun p _ => ⟨#p.A, (p.A, p.O)⟩) (fun q hq => ⟨q.2.1, q.2.2, card_pos.1 (by have := key q hq; omega),
    fun i hi j hj => blk_mono ⟨r, mem_range.1 hr⟩ 3 (Fin.le_last _) i j
      ((mem_cell.1 ((key q hq).2.2.1 hi)).trans (mem_cell.1 ((key q hq).2.2.1 hj)).symm), by have := key q hq; omega⟩)
    (fun p hp => ?_) (fun q hq => mem_filter.2 ⟨mem_univ _, (key q hq).2.2.1⟩) (fun p hp => rfl)
    (fun q hq => Sigma.ext (key q hq).2.2.2.1 HEq.rfl) fun p hp => rfl
  have h3 := (mem_filter.1 hp).2
  exact mem_sigma.2 ⟨mem_Icc.2 ⟨card_pos.2 p.some, (card_le_card h3).trans_eq h1⟩, mem_product.2
    ⟨mem_powersetCard.2 ⟨h3, rfl⟩, mem_powersetCard.2 ⟨subset_univ _, by have := p.nine; show #p.O = 9 - #p.A; omega⟩⟩⟩

theorem sum_one {r β : ℕ} (hr : r ∈ range 4) (hβ : β ∈ range (blocks r)) (F : ℕ → ℝ) :
    ∑ p : Idx, (if p.A ⊆ cell r β then F #p.A else 0) = ∑ a ∈ Icc 1 (size r β), many r β a * F a := by
  rw [sum_idx hr hβ fun A _ => F #A]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => (Nat.choose 8 (9 - a) : ℝ) * F a) fun A hA => by
    rw [(mem_powersetCard.1 hA).2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul], sum_const,
    card_powersetCard, (card_cell r hr β hβ).1, nsmul_eq_mul, many]
  push_cast; ring

theorem sum_meets {r β β' : ℕ} (hr : r ∈ range 4) (hβ : β ∈ range (blocks r)) (hβ' : β' ∈ range (blocks r)) (a : ℕ) {a' : ℕ}
    (ha' : a' < 10) (f : ℕ → ℝ) : ∑ A ∈ powersetCard a (cell r β), ∑ A' ∈ powersetCard a' (cell r β'), f #(A ∩ A') =
      ∑ i ∈ range 10, meets r β β' a a' i * f i := by
  by_cases e : β = β'
  · subst e
    rw [sum_pairs _ a a' 10 ha', (card_cell r hr β hβ).1]
    simp only [meets, if_true, pairs]
  · have : ∀ A ∈ powersetCard a (cell r β), ∀ A' ∈ powersetCard a' (cell r β'), f #(A ∩ A') = f 0 := fun A hA A' hA' => by
      rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun i hi => e ((mem_cell.1 ((mem_powersetCard.1 hA).1
        (mem_inter.1 hi).1)).symm.trans (mem_cell.1 ((mem_powersetCard.1 hA').1 (mem_inter.1 hi).2))))]
    rw [sum_congr rfl fun A hA => sum_congr rfl (this A hA), sum_eq_single_of_mem (s := range 10) 0 (by simp) fun i _ hi => by
      simp [meets, e, hi]]
    simp [meets, e, card_powersetCard, (card_cell r hr β hβ).1, (card_cell r hr β' hβ').1, mul_assoc]

theorem sum_diag (u v : ℕ → ℕ) (hu : ∀ i, 10 ≤ i → u i = 0) (hv : ∀ j, 10 ≤ j → v j = 0) (φ : ℕ → ℝ) :
    ∑ i ∈ range 10, u i * ∑ j ∈ range 10, v j * φ (i + j) =
      ∑ c ∈ range 19, (∑ i ∈ range (c + 1), u i * v (c - i) : ℕ) * φ c := by
  have : ∀ c ∈ range 19, (∑ i ∈ range (c + 1), u i * v (c - i) : ℕ) * φ c =
      ∑ i ∈ range (c + 1), (fun i j => (u i : ℝ) * (v j * φ (i + j))) i (c - i) := fun c _ => by
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_assoc]
  rw [sum_congr rfl this, sum_range_diag_flip 19 fun i j => (u i : ℝ) * (v j * φ (i + j))]
  rw [← sum_subset (range_subset_range.2 (show 10 ≤ 19 by norm_num)) fun i _ hi => by
    simp [hu i (by simpa using hi)]]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, ← sum_subset (range_subset_range.2 (show 10 ≤ 19 - i by have := mem_range.1 hi; omega)) fun j _ hj => by
    simp [hv j (by simpa using hj)]]

theorem sum_two {r β β' : ℕ} (hr : r ∈ range 4) (hβ : β ∈ range (blocks r)) (hβ' : β' ∈ range (blocks r))
    (F : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) :
    ∑ p : Idx, ∑ p' : Idx, (if p.A ⊆ cell r β then if p'.A ⊆ cell r β' then
      F #p.A #p'.A * φ (#(p.A ∩ p'.A) + #(p.O ∩ p'.O)) else 0 else 0) =
    ∑ a ∈ Icc 1 (size r β), ∑ a' ∈ Icc 1 (size r β'), F a a' * ∑ c ∈ range 19,
      (∑ i ∈ range (c + 1), meets r β β' a a' i * pairs 8 (9 - a) (9 - a') (c - i) : ℕ) * φ c := by
  simp_rw [sum_ite_irrel, sum_const_zero]
  rw [sum_idx hr hβ fun A O => ∑ p' : Idx, if p'.A ⊆ cell r β' then F #A #p'.A * φ (#(A ∩ p'.A) + #(O ∩ p'.O)) else 0]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [fun A O => sum_idx hr hβ' fun A' O' => F #A #A' * φ (#(A ∩ A') + #(O ∩ O'))]
  simp_rw [sum_comm (s := powersetCard (9 - a) univ) (t := Icc 1 (size r β'))]
  rw [sum_comm]
  refine sum_congr rfl fun a' ha' => ?_
  have h9 : a' ≤ 9 := (mem_Icc.1 ha').2.trans (card_cell r hr β' hβ').2.1
  rw [← sum_diag (meets r β β' a a') (pairs 8 (9 - a) (9 - a')) (fun i hi => by
      simp only [meets, pairs]; split_ifs <;> first | rfl | omega) (fun j hj => if_neg (by omega)),
    ← sum_meets hr hβ hβ' a (by omega) fun i => ∑ j ∈ range 10, pairs 8 (9 - a) (9 - a') j * φ (i + j), mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A' hA' => ?_
  rw [(mem_powersetCard.1 hA).2, (mem_powersetCard.1 hA').2]
  simp_rw [← mul_sum]
  rw [sum_pairs univ (9 - a) (9 - a') 10 (by omega) fun j => φ (#(A ∩ A') + j), card_univ, Fintype.card_fin]
  rfl

end LowerBounds.Reject.Masked.Counts.Place
