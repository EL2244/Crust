import Rime.Mldsa87.Proof.ToolLookClashBase
noncomputable section
namespace Quantum.Deep.Looks
open Classical Finset Function Matrix Quantum.Deep.Count
namespace Clashing
variable {C Y : Type} [Fintype C] [Fintype Y] [Nonempty Y] {ok : C → C → Prop} {K : DB C Y → Prop}
theorem enter_block (hK : ∀ D, K D ↔ ∃ c c' u, ok c c' ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u) (T : Finset C) {k s : ℕ}
    (hT : #T ≤ k) (w : DB C Y → ℂ) (out : ∀ D, K D → w D = 0) (few : ∀ D, w D ≠ 0 → #{c | D c ≠ none} ≤ s) :
    heft K (fun D => ∑ x ∈ T, part w D x) ≤ 2 * k * s / Fintype.card Y * heft (fun _ => True) w := by
  let G (x : C) (D : DB C Y) : ℝ := if K D then (Fintype.card Y : ℝ)⁻¹ * ‖w (update D x none)‖ ^ 2 else 0
  have one (D : DB C Y) : ‖cut K (fun D => ∑ x ∈ T, part w D x) D‖ ^ 2 ≤ 2 * ∑ x ∈ T, if D x = none then 0 else G x D := by
    rw [cut_sq]
    split_ifs with h
    · obtain ⟨c, c', u, p, ne, e, e'⟩ := (hK D).1 h
      have keep {x : C} (n : x ≠ c) (n' : x ≠ c') (o : Option Y) : w (update D x o) = 0 :=
        out _ ((hK _).2 ⟨c, c', u, p, ne, by rwa [update_of_ne n.symm], by rwa [update_of_ne n'.symm]⟩)
      refine (norm_sum_sq {c, c'} T _ (fun x _ g => by_contra fun n => g ?_) card_le_two).trans (le_of_eq ?_)
      · simp only [mem_insert, mem_singleton, not_or] at n
        simp [part, keep n.1 n.2]
      · refine congrArg _ (sum_congr rfl fun x _ => ?_)
        unfold part
        split_ifs with z
        · have n : x ≠ c := by rintro rfl; simp [z] at e
          have n' : x ≠ c' := by rintro rfl; simp [z] at e'
          simp [keep n n']
        · simp only [G, if_pos h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq]
    · exact mul_nonneg zero_le_two (sum_nonneg fun x _ => by simp [G, h])
  have two (x : C) : ∑ D, (if D x = none then 0 else G x D) ≤ s / Fintype.card Y * ∑ D, ‖w D‖ ^ 2 := by
    rw [sum_filled, mul_sum]
    refine sum_le_sum fun D _ => ?_
    split_ifs with h
    · have e0 : update D x none = D := by rw [← h, update_eq_self]
      simp only [G, update_idem, e0]
      by_cases g : w D = 0
      · simp [g]
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
      refine le_trans (card_le_card fun y hy => ?_) ((card_held D {c | D c ≠ none}).trans (few D g))
      obtain ⟨c, c', u, p, ne, e, e'⟩ := (hK _).1 (mem_filter.1 hy).2
      have held {c : C} (n : c ≠ x) (e : update D x (some y) c = some y) : y ∈ ({y | ∃ c ∈ ({c | D c ≠ none} : Finset C), D c = some y} : Finset Y) := by
        rw [update_of_ne n] at e
        exact mem_filter.2 ⟨mem_univ _, c, mem_filter.2 ⟨mem_univ _, by simp [e]⟩, e⟩
      by_cases a : c = x
      · subst a; rw [update_self] at e; cases e; exact held ne.symm e'
      by_cases a' : c' = x
      · subst a'; rw [update_self] at e'; cases e'; exact held ne e
      rw [update_of_ne a] at e; rw [update_of_ne a'] at e'
      exact absurd (out D ((hK D).2 ⟨c, c', u, p, ne, e, e'⟩)) g
    · positivity
  rw [heft_true]
  calc _ ≤ ∑ D, 2 * ∑ x ∈ T, if D x = none then 0 else G x D := sum_le_sum fun D _ => one D
    _ = 2 * ∑ x ∈ T, ∑ D, if D x = none then 0 else G x D := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * (k * (s / Fintype.card Y * ∑ D, ‖w D‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => two x).trans ?_) zero_le_two
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
    _ = _ := by ring
end Clashing
open Quantum.Deep.Looks.Clashing in
theorem enters : Enters := by
  intro B C Y U A _ _ _ _ _ _ T L k m s v hT hs hv K hK
  obtain ⟨ok, hK⟩ : ∃ ok : C → C → Prop, ∀ D, K D ↔ ∃ c c' u, ok c c' ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u := by
    rcases hK with rfl | rfl
    · exact ⟨fun c _ => c ∉ L, fun _ => Iff.rfl⟩
    · exact ⟨fun c c' => c ∉ L ∧ c' ∉ L, fun _ => by simp only [Both, and_assoc]⟩
  refine (pow_le_pow_iff_left₀ (Rot.len_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Rot.len_nonneg _)) two_ne_zero).1 ?_
  refine (size_sq K _).trans_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), len_sq_eq, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun Γ _ => ?_
  simp only [genR_apply]
  refine (enter_block hK (T b) (hT b) _ (fun D h => if_neg (not_not.2 h)) (s := s) fun D h => ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have f : #{c | c ∉ T b ∧ c ∉ L ∧ D c ≠ none} ≤ m := hv (b, D, Γ) fun e => h (by simp [e])
    have : ({c | D c ≠ none} : Finset C) ⊆ ({c | c ∉ T b ∧ c ∉ L ∧ D c ≠ none} : Finset C) ∪ T b ∪ L := fun c hc => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at hc ⊢; tauto
    have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := hT b
    omega
  · rw [heft_true, heft_true]
    exact sum_le_sum fun D _ => by split <;> simp
end Quantum.Deep.Looks
