import LowerBounds.Reject.Masked.Counts.Proof.PlaceSums
/-! # The terms of the dual bound -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Place
open Finset

/-- All places of `A` lie in one block of level `r`. -/
def Within (r : ℕ) (A : Finset (Fin 17)) : Prop := ∀ i ∈ A, ∀ j ∈ A, blk r i = blk r j

open Classical in
/-- The first level on which the missed places lie in one block. -/
def lvl (p : Idx) : Fin 4 := if Within 0 p.A then 0 else if Within 1 p.A then 1 else if Within 2 p.A then 2 else 3

theorem within_lvl (p : Idx) : Within (lvl p) p.A := by
  unfold lvl; split_ifs with h0 h1 h2
  exacts [h0, h1, h2, p.inside]

theorem lvl_le_iff {p : Idx} {r : Fin 4} : lvl p ≤ r ↔ Within r p.A := by
  refine ⟨fun h i hi j hj => blk_mono _ _ h i j (within_lvl p i hi j hj), fun h => ?_⟩
  unfold lvl
  fin_cases r <;> split_ifs <;> first | decide | contradiction

theorem within_iff {r : ℕ} {A : Finset (Fin 17)} {i : Fin 17} (hi : i ∈ A) : Within r A ↔ A ⊆ cell r (blk r i) :=
  ⟨fun h j hj => mem_cell.2 (h j hj i hi), fun h j hj k hk => (mem_cell.1 (h hj)).trans (mem_cell.1 (h hk)).symm⟩

theorem sum_cell (r : Fin 4) {A : Finset (Fin 17)} {i : Fin 17} (hi : i ∈ A) (F : ℕ → ℝ) :
    ∑ β ∈ range (blocks r), (if A ⊆ cell r β then F β else 0) = if A ⊆ cell r (blk r i) then F (blk r i) else 0 :=
  sum_eq_single_of_mem _ (blk_lt r i) fun _ _ hβ => if_neg fun h => hβ (mem_cell.1 (h hi)).symm

/-- The test vector of level `r` and place `h`, in units of `10^-9 / 360`. -/
def vec (r : ℕ) (h : Fin 17) (p : Idx) : ℝ := ∑ β ∈ range (blocks r), if p.A ⊆ cell r β then (test r β #p.A h : ℝ) else 0

theorem vec_zero {r : Fin 4} {p : Idx} (hr : r < lvl p) (h : Fin 17) : vec r h p = 0 := by
  obtain ⟨i, hi⟩ := p.some
  rw [vec, sum_cell r hi, if_neg fun e => hr.not_ge (lvl_le_iff.2 ((within_iff hi).2 e))]

theorem sum_linear (i : Idx → Fin 17) (hi : ∀ p, i p ∈ p.A) :
    ∑ r : Fin 4, ∑ h, ∑ p, vec r h p * proj r (blk r (i p)) h = linear := by
  rw [linear, sum_range]
  push_cast
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  rw [← sum_congr rfl fun β hβ => sum_one (mem_range.2 r.2) hβ fun a => test r β a h * proj r β h, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [vec, sum_cell r (hi p), sum_cell r (hi p), ite_mul, zero_mul]

theorem sum_padded : ∑ r : Fin 4, ∑ h, ∑ p, vec r h p ^ 2 * padding #p.A = padded := by
  rw [padded, sum_range]
  push_cast
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  rw [← sum_congr rfl fun β hβ => sum_one (mem_range.2 r.2) hβ fun a => test r β a h ^ 2 * padding a, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨i, hi⟩ := p.some
  rw [vec, sum_cell r hi, sum_cell r hi]
  split_ifs <;> simp

theorem sum_weight (φ : ℕ → ℝ) : ∑ p : Idx, ∑ p' : Idx, (∑ r : Fin 4, ∑ h, vec r h p * vec r h p') *
    φ (#(p.A ∩ p'.A) + #(p.O ∩ p'.O)) = ∑ c ∈ range 19, weight c * φ c := by
  have e : ∀ p p' : Idx, (∑ r : Fin 4, ∑ h, vec r h p * vec r h p') * φ (#(p.A ∩ p'.A) + #(p.O ∩ p'.O)) =
      ∑ r ∈ range 4, ∑ β ∈ range (blocks r), ∑ β' ∈ range (blocks r), if p.A ⊆ cell r β then if p'.A ⊆ cell r β' then
        (cross r β #p.A β' #p'.A : ℝ) * φ (#(p.A ∩ p'.A) + #(p.O ∩ p'.O)) else 0 else 0 := fun p p' => by
    rw [sum_range, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [vec, sum_mul_sum]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun β hβ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun β' hβ' => ?_
    rw [← cross_eq (mem_range.2 r.2) hβ hβ']
    split_ifs <;> simp
  simp_rw [e, sum_comm (s := (univ : Finset Idx)) (t := range _)]
  rw [sum_congr rfl fun r hr => sum_congr rfl fun β hβ => sum_congr rfl fun β' hβ' =>
    sum_two hr hβ hβ' (fun a a' => cross r β a β' a') φ]
  simp_rw [weight, Int.cast_sum, sum_mul, mul_sum, sum_comm (s := range 19), Int.cast_mul, Int.cast_natCast, mul_assoc]

theorem sum_crowd : ∑ r : Fin 4 with r ≠ 0, ∑ p with lvl p ≤ r, (1 + 1 / ((padding #p.A : ℝ) / 200)) ≤ 88400 := by
  have e : ∀ r : Fin 4, ∑ p with lvl p ≤ r, (1 + 1 / ((padding #p.A : ℝ) / 200)) =
      ∑ β ∈ range (blocks r), ∑ a ∈ Icc 1 (size r β), (many r β a : ℝ) * (1 + 200 / padding a) := fun r => by
    rw [← sum_congr rfl fun β hβ => sum_one (mem_range.2 r.2) hβ fun a => 1 + 200 / padding a, sum_comm, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨i, hi⟩ := p.some
    rw [sum_cell r hi, one_div_div]
    exact if_congr (lvl_le_iff.trans (within_iff hi)) rfl rfl
  have h := (Rat.cast_le (K := ℝ)).2 crowd_sum
  push_cast at h
  simp_rw [e]
  rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, sum_insert (by decide), sum_pair (by decide)] at h
  rw [show ({r | r ≠ 0} : Finset (Fin 4)) = {1, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide)]
  exact h

end LowerBounds.Reject.Masked.Counts.Place
