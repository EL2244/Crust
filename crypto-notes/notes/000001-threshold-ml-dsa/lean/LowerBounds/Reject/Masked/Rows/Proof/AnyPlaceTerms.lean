import LowerBounds.Reject.Masked.Rows.Proof.AnyPlacePlan
/-! # The terms of the dual bound for a chain given by tables -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Place.Plan
open Finset

variable {T o L : ℕ} {p : Plan T o L}

/-- All places of `A` lie in one block of level `r`. -/
def Within (p : Plan T o L) (r : ℕ) (A : Finset (Fin T)) : Prop := ∀ i ∈ A, ∀ j ∈ A, p.blk r i = p.blk r j

open Classical in
/-- The first level on which the missed places lie in one block. -/
def lvl (q : p.Idx) : Fin (L + 1) :=
  ({r : Fin (L + 1) | p.Within r q.A} : Finset _).min' ⟨Fin.last L, mem_filter.2 ⟨mem_univ _, q.inside⟩⟩

open Classical in
theorem within_lvl (q : p.Idx) : p.Within (lvl q) q.A :=
  (mem_filter.1 (min'_mem ({r : Fin (L + 1) | p.Within r q.A} : Finset _) _)).2

open Classical in
theorem lvl_le_iff (g : p.Good) {q : p.Idx} {r : Fin (L + 1)} : lvl q ≤ r ↔ p.Within r q.A :=
  ⟨fun h i hi j hj => g.2.2.1 _ _ h i j (within_lvl q i hi j hj), fun h =>
    min'_le ({r : Fin (L + 1) | p.Within r q.A} : Finset _) r (mem_filter.2 ⟨mem_univ _, h⟩)⟩

theorem within_iff {r : ℕ} {A : Finset (Fin T)} {i : Fin T} (hi : i ∈ A) : p.Within r A ↔ A ⊆ p.cell r (p.blk r i) :=
  ⟨fun h j hj => mem_cell.2 (h j hj i hi), fun h _ hj _ hk => (mem_cell.1 (h hj)).trans (mem_cell.1 (h hk)).symm⟩

theorem sum_cell (g : p.Good) (r : Fin (L + 1)) {A : Finset (Fin T)} {i : Fin T} (hi : i ∈ A) (F : ℕ → ℝ) :
    ∑ β ∈ range (p.blocks r), (if A ⊆ p.cell r β then F β else 0) =
      if A ⊆ p.cell r (p.blk r i) then F (p.blk r i) else 0 :=
  sum_eq_single_of_mem _ (g.2.1 r i) fun _ _ hβ => if_neg fun h => hβ (mem_cell.1 (h hi)).symm

/-- The test vector of level `r` and place `h`. -/
def vec (r : ℕ) (h : Fin T) (q : p.Idx) : ℝ :=
  ∑ β ∈ range (p.blocks r), if q.A ⊆ p.cell r β then (p.test r β #q.A h : ℝ) else 0

theorem vec_zero (g : p.Good) {r : Fin (L + 1)} {q : p.Idx} (hr : r < lvl q) (h : Fin T) : vec r h q = 0 := by
  obtain ⟨i, hi⟩ := q.some
  rw [vec, sum_cell g r hi, if_neg fun e => hr.not_ge ((lvl_le_iff g).2 ((within_iff hi).2 e))]

theorem sum_linear (g : p.Good) (i : p.Idx → Fin T) (hi : ∀ q, i q ∈ q.A) :
    ∑ r : Fin (L + 1), ∑ h, ∑ q, vec r h q * p.proj r (p.blk r (i q)) h = p.linear := by
  rw [linear, sum_range]
  push_cast
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  rw [← sum_congr rfl fun β hβ => sum_one g (mem_range.2 r.2) hβ fun a => p.test r β a h * p.proj r β h, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [vec, sum_cell g r (hi q), sum_cell g r (hi q), ite_mul, zero_mul]

theorem sum_padded (g : p.Good) : ∑ r : Fin (L + 1), ∑ h, ∑ q : p.Idx, vec r h q ^ 2 * padding o #q.A = p.padded := by
  rw [padded, sum_range]
  push_cast
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  rw [← sum_congr rfl fun β hβ => sum_one g (mem_range.2 r.2) hβ fun a => p.test r β a h ^ 2 * padding o a, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨i, hi⟩ := q.some
  rw [vec, sum_cell g r hi, sum_cell g r hi]
  split_ifs <;> simp

theorem sum_weight (g : p.Good) (φ : ℕ → ℝ) : ∑ q : p.Idx, ∑ q' : p.Idx, (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') *
    φ (#(q.A ∩ q'.A) + #(q.O ∩ q'.O)) = ∑ c ∈ range (2 * (o + 1) + 1), p.weight c * φ c := by
  have e : ∀ q q' : p.Idx, (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') * φ (#(q.A ∩ q'.A) + #(q.O ∩ q'.O)) =
      ∑ r ∈ range (L + 1), ∑ β ∈ range (p.blocks r), ∑ β' ∈ range (p.blocks r), if q.A ⊆ p.cell r β then
        if q'.A ⊆ p.cell r β' then (p.cross r β #q.A β' #q'.A : ℝ) * φ (#(q.A ∩ q'.A) + #(q.O ∩ q'.O)) else 0 else 0 :=
    fun q q' => by
    rw [sum_range, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [vec, sum_mul_sum]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun β hβ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun β' hβ' => ?_
    rw [cross]
    split_ifs <;> simp
  simp_rw [e, sum_comm (s := (univ : Finset p.Idx)) (t := range _)]
  rw [sum_congr rfl fun r hr => sum_congr rfl fun β hβ => sum_congr rfl fun β' hβ' =>
    sum_two g hr hβ hβ' (fun a a' => p.cross r β a β' a') φ]
  simp_rw [weight, Int.cast_sum, sum_mul, mul_sum, sum_comm (s := range (2 * (o + 1) + 1)), Int.cast_mul, Int.cast_natCast,
    mul_assoc]

theorem sum_crowd (g : p.Good) :
    ∑ r : Fin (L + 1) with r ≠ 0, ∑ q : p.Idx with lvl q ≤ r, (1 + 1 / ((padding o #q.A : ℝ) / 200)) = p.crowd := by
  have e : ∀ r : Fin (L + 1), ∑ q : p.Idx with lvl q ≤ r, (1 + 1 / ((padding o #q.A : ℝ) / 200)) =
      ∑ β ∈ range (p.blocks r), ∑ a ∈ Icc 1 (p.top r β), (p.many r β a : ℝ) * (1 + 200 / padding o a) := fun r => by
    rw [← sum_congr rfl fun β hβ => sum_one g (mem_range.2 r.2) hβ fun a => 1 + 200 / padding o a, sum_comm, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨i, hi⟩ := q.some
    rw [sum_cell g r hi, one_div_div]
    exact if_congr ((lvl_le_iff g).trans (within_iff hi)) rfl rfl
  simp_rw [e]
  rw [sum_filter, Fin.sum_univ_succ, crowd, sum_range (n := L)]
  push_cast
  simp [Fin.succ_ne_zero]

end LowerBounds.Reject.Masked.Rows.Place.Plan
