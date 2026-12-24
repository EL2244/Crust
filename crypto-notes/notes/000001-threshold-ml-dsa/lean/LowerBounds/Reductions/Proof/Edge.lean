import LowerBounds.Reductions.Proof.Shown
import LowerBounds.Reductions.Statement.Edge
/-! # The mass near the edge -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset
open scoped ENNReal
variable {W e j : ℕ}

theorem near_card (h : W + 2 * j ≤ 2 * e) (y : ℤ) :
    #{m : Fin W | e - j ≤ (y - m).natAbs ∧ (y - m).natAbs ≤ e} ≤ j + 1 := by
  refine (card_le_card_of_injOn (t := range (j + 1)) (fun m : Fin W => e - (y - (m.val : ℤ)).natAbs) (fun m hm => ?_)
    fun m hm m' hm' e' => Fin.ext ?_).trans (card_range _).le
  · have := (mem_filter.1 hm).2; simp only [coe_range, Set.mem_Iio]; omega
  · have := (mem_filter.1 hm).2; have := (mem_filter.1 hm').2; have := m.2; have := m'.2
    simp only at e'; omega

theorem safe_card (h : W + 2 * j ≤ 2 * e) (hW : 0 < W) (y : ℤ) (hs : ∀ m : Fin W, (y - m).natAbs ≤ e) :
    #{m : Fin W | e - j ≤ (y - m).natAbs ∧ (y - m).natAbs ≤ e} ≤
      ∑ s ∈ range (j + 1), (s + 1) * ((if y = e - j + s then 1 else 0) + if y = W - 1 - e + j - s then 1 else 0) := by
  rcases ({m : Fin W | e - j ≤ (y - m).natAbs ∧ (y - m).natAbs ≤ e} : Finset _).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
  · rw [h0]; exact Nat.zero_le _
  have a := (mem_filter.1 hm₀).2
  have b := hs ⟨0, hW⟩
  have c := hs ⟨W - 1, by omega⟩
  have d := m₀.2
  simp only at b c
  rcases le_or_gt 0 (y - m₀) with p | p
  · obtain ⟨s, hs'⟩ : ∃ s : ℕ, y = e - j + s := ⟨(y - e + j).toNat, by omega⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (show s < j + 1 by omega)))
    rw [if_pos hs']
    refine (card_le_card_of_injOn (t := range (s + 1)) Fin.val (fun m hm => ?_) Fin.val_injective.injOn).trans ?_
    · have := (mem_filter.1 hm).2; have := m.2; simp only [coe_range, Set.mem_Iio]; omega
    · rw [card_range]; exact Nat.le_mul_of_pos_right _ (by omega)
  · obtain ⟨s, hs'⟩ : ∃ s : ℕ, y = W - 1 - e + j - s := ⟨((W : ℤ) - 1 - e + j - y).toNat, by omega⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (show s < j + 1 by omega)))
    rw [if_pos hs']
    refine (card_le_card_of_injOn (t := range (s + 1)) (fun m => W - 1 - m.val) (fun m hm => ?_)
      fun m _ m' _ e' => Fin.ext ?_).trans ?_
    · have := (mem_filter.1 hm).2; have := m.2; simp only [coe_range, Set.mem_Iio]; omega
    · have := m.2; have := m'.2; simp only at e'; omega
    · rw [card_range]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem gauss (j : ℕ) : ∑ s ∈ range (j + 1), ((s : ℝ≥0∞) + 1) * 2 = (j + 1) * (j + 2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

theorem mean_card [NeZero W] (E : Fin W → Prop) : mean (unif (Fin W)) (fun m => ind (E m)) = #{m | E m} / W := by
  rw [mean_unif, Fintype.card_fin, card_filter]; simp [ind]

/-- One coefficient: a safe value weighs little, and any other value crosses the edge under some mask. -/
theorem one_value [NeZero W] (h : W + 2 * j ≤ 2 * e) (y : ℤ) :
    mean (unif (Fin W)) (fun m => ind (e - j ≤ (y - m).natAbs ∧ (y - m).natAbs ≤ e)) ≤
      (∑ s ∈ range (j + 1), ((s : ℝ≥0∞) + 1) * (ind (y = e - j + s) + ind (y = W - 1 - e + j - s))) / W +
        (j + 1) * mean (unif (Fin W)) fun m => ind (e < (y - m).natAbs) := by
  rw [mean_card, mean_card]
  by_cases hs : ∀ m : Fin W, (y - m).natAbs ≤ e
  · refine le_add_right (ENNReal.div_le_div_right ?_ _)
    have := (Nat.cast_le (α := ℝ≥0∞)).2 (safe_card h (NeZero.pos W) y hs)
    refine le_trans (le_of_eq (by congr)) (this.trans_eq ?_)
    push_cast [ind]
    exact sum_congr rfl fun s _ => by congr
  · obtain ⟨m, hm⟩ := not_forall.1 hs
    refine le_add_left ?_
    rw [← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    have c : 1 ≤ #{m : Fin W | e < (y - m).natAbs} := card_pos.2 ⟨m, mem_filter.2 ⟨mem_univ _, not_le.1 hm⟩⟩
    have := (near_card h y).trans (Nat.le_mul_of_pos_right (j + 1) c)
    have := (Nat.cast_le (α := ℝ≥0∞)).2 this
    push_cast at this
    exact le_trans (le_of_eq (by congr)) (this.trans_eq (by congr))

theorem edgeMass : EdgeMass := fun View n W _ X e j a h ha => by
  simp only [chance_eq, Masked.attempt, mean_bind, mean_map] at ha ⊢
  have coord : ∀ (i : Fin n) (g : Fin W → ℝ≥0∞), mean (unif (Fin n → Fin W)) (fun m => g (m i)) = mean (unif (Fin W)) g :=
    fun i g => by rw [unif_pi, mean_each_update _ i]; simp
  set out := mean X.view fun v => mean (unif (Fin n → Fin W)) fun m =>
    ind (X.passes v ∧ ∃ i, e < (X.opened v i - (X.lo + m i)).natAbs)
  have one : ∀ i : Fin n, (mean X.view fun v => mean (unif (Fin n → Fin W)) fun m => ind (X.passes v ∧
      e - j ≤ (X.opened v i - (X.lo + m i)).natAbs ∧ (X.opened v i - (X.lo + m i)).natAbs ≤ e)) ≤
      (j + 1) * (j + 2) * a / W + (j + 1) * out := fun i => by
    refine (mean_mono _ (g' := fun v => (∑ s ∈ range (j + 1), ((s : ℝ≥0∞) + 1) * (ind (X.passes v ∧
      X.opened v i = X.lo + (e - j + s)) + ind (X.passes v ∧ X.opened v i = X.lo + (W - 1 - e + j - s)))) / W + (j + 1) * mean (unif (Fin n → Fin W)) fun m =>
        ind (X.passes v ∧ ∃ i, e < (X.opened v i - (X.lo + m i)).natAbs)) fun v _ => ?_).trans ?_
    · by_cases p : X.passes v
      · simp only [p, true_and, ← sub_sub]
        refine (coord i fun m => ind (e - j ≤ (X.opened v i - X.lo - m).natAbs ∧
          (X.opened v i - X.lo - m).natAbs ≤ e)).trans_le ((one_value h _).trans (add_le_add (le_of_eq ?_) ?_))
        · simp only [sub_eq_iff_eq_add']
        · rw [← coord i]
          exact mul_le_mul_right (mean_mono _ fun m _ => ind_mono fun hm => ⟨i, hm⟩) _
      · simp [p]
    · rw [mean_add, mean_mul]
      refine add_le_add_left ?_ _
      simp only [div_eq_mul_inv, mean_mul_const, mean_sum, mean_mul, mean_add]
      refine mul_le_mul_left ((sum_le_sum fun s _ => mul_le_mul_right (add_le_add (ha i _) (ha i _)) _).trans_eq ?_) _
      simp only [← two_mul, ← mul_assoc]
      rw [← sum_mul, gauss]
  refine le_trans ?_ ((sum_le_card_nsmul univ _ _ fun i _ => one i).trans_eq (by rw [nsmul_eq_mul, card_univ, Fintype.card_fin]; norm_num))
  rw [← mean_sum]
  refine mean_mono _ fun v _ => ?_
  rw [← mean_sum]
  refine mean_mono _ fun m _ => (ind_mono ?_).trans (ind_exists_mem_le univ _)
  exact fun ⟨p, i, hi⟩ => ⟨i, mem_univ _, p, hi⟩

end LowerBounds.Reductions
