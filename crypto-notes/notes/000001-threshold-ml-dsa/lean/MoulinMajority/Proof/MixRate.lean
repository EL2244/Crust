import MoulinMajority.Proof.MixWeight
open Compressed
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common.Walk
variable {C V T : Type} [Fintype C] [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem form_comb (a : ℝ) (om1 om2 : DB C V → ℝ) (T' : Finset C) (φ : DB C V → ℂ) :
    form (fun D => a * om1 D - om2 D) T' φ = a * form om1 T' φ - form om2 T' φ := by
  unfold form
  rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun E _ => ?_
  rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun u _ => ?_; ring
  · ring
omit [Nonempty V] in
theorem form_const (a : ℝ) (T' : Finset C) (φ : DB C V → ℂ) : form (fun _ => a) T' φ = 0 := by
  unfold form; simp

theorem rate_pair (f : C → V → T) (Q : C → Prop) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (s : ℕ) (Rc : DB C V) :
    Rate (ind (Pair f Q)) Rc s √(2 * s * γ) 0 := by
  have hsγ : (0 : ℝ) ≤ s * γ := by positivity
  refine rate_mono (Pair f Q) Rc s _ ?_ fun E j u _ hj h => (pair_put f Q hj).2 (Or.inl h)
  have := bil_count (Cre (Pair f Q) Rc s) (s * γ) 2 hsγ (fun E j u h => h.2.1) (fun E j => ?_) (fun D => ?_)
  · refine Bil.mono this (fun _ _ _ h => h) (le_of_eq ?_)
    congr 1; push_cast; ring
  · by_cases hne : ∃ u, Cre (Pair f Q) Rc s E j u
    · obtain ⟨u0, hu0⟩ := hne
      have hj : E j = none := hu0.2.1
      refine (chance_le_of_subset fun u hu => ?_).trans ((chance_meet hf hj).trans ?_)
      · obtain ⟨-, -, -, hnot, hyes⟩ := hu
        rcases (pair_put f Q hj).1 hyes with h | ⟨b, hb, he, -⟩
        · exact absurd h hnot
        · exact ⟨b, hb, he⟩
      · have := card_entries_le (enc_put u0 hj hu0.2.2.1)
        exact mul_le_mul_of_nonneg_right this hγ
    · rw [not_exists] at hne
      have : {u | Cre (Pair f Q) Rc s E j u} = (∅ : Set V) := by ext u; simp [hne u]
      rw [this]; simp [chance]; positivity
  · by_cases hD : Pair f Q D
    · obtain ⟨a, ha, b, hb, hne, he, hq⟩ := hD
      have sub : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (Pair f Q) Rc s (D.drop j) j u) ⊆ {a.1, b.1} := by
        intro j hj
        obtain ⟨u, -, hcre⟩ := (mem_filter.1 hj).2
        by_contra hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        apply hcre.2.2.2.1
        refine ⟨a, mem_entries.2 ?_, b, mem_entries.2 ?_, hne, he, hq⟩
        · simp [DB.drop, Function.update, Ne.symm hx.1, mem_entries.1 ha]
        · simp [DB.drop, Function.update, Ne.symm hx.2, mem_entries.1 hb]
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · have : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (Pair f Q) Rc s (D.drop j) j u) = ∅ := by
        refine filter_eq_empty_iff.2 fun j _ => ?_
        rintro ⟨u, hu, hcre⟩
        exact hD (put_drop hu ▸ hcre.2.2.2.2)
      rw [this]; simp

theorem wt_rate (f : C → V → T) (γ : ℝ) (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    (s : ℕ) (Rc : DB C V) : Rate (wt f Rc) (block (fun _ => True) Rc) s (4 * √(2 * s * γ)) 0 := by
  have hb : block (fun _ : C => True) Rc = Rc := by funext x; simp [block]
  rw [hb]
  intro T' φ hT hφ
  have hG : 0 ≤ √(2 * s * γ) := Real.sqrt_nonneg _
  by_cases hR : Clash f Rc
  · have e : wt f Rc = fun _ => 1 := by funext D; simp [wt, hR]
    rw [e, form_const]
    simp only [abs_zero, zero_mul, add_zero]
    positivity
  · have e : wt f Rc = fun D => 3 * ind (Clash f) D - ind (HClash f Rc) D := by funext D; simp [wt, hR]
    have r1 := rate_pair f (fun _ => True) γ hγ hf s Rc T' φ hT hφ
    have r2 := rate_pair f (fun c => Rc c ≠ none) γ hγ hf s Rc T' φ hT hφ
    have i1 : ind (Pair f fun _ => True) = ind (Clash f) := by funext D; simp [ind, clash_pair]
    have i2 : ind (Pair f fun c => Rc c ≠ none) = ind (HClash f Rc) := rfl
    rw [i1] at r1; rw [i2] at r2
    rw [e, form_comb]
    simp only [zero_mul, add_zero] at r1 r2 ⊢
    have l1 : ∀ D, ind (Clash f) D ≤ 3 * ind (Clash f) D - ind (HClash f Rc) D := fun D => by
      by_cases h1 : Clash f D
      · by_cases h2 : HClash f Rc D <;> norm_num [ind, h1, h2]
      · have h2 : ¬ HClash f Rc D := fun h => h1 (hclash_clash h)
        simp [ind, h1, h2]
    have l2 : ∀ D, ind (HClash f Rc) D ≤ 3 * ind (Clash f) D - ind (HClash f Rc) D := fun D => by
      by_cases h1 : Clash f D
      · by_cases h2 : HClash f Rc D <;> norm_num [ind, h1, h2]
      · have h2 : ¬ HClash f Rc D := fun h => h1 (hclash_clash h)
        simp [ind, h1, h2]
    have m1 : √(∑ D, ind (Clash f) D * ‖φ D‖ ^ 2) ≤ √(∑ D, (3 * ind (Clash f) D - ind (HClash f Rc) D) * ‖φ D‖ ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum fun D _ => mul_le_mul_of_nonneg_right (l1 D) (sq_nonneg _))
    have m2 : √(∑ D, ind (HClash f Rc) D * ‖φ D‖ ^ 2) ≤
        √(∑ D, (3 * ind (Clash f) D - ind (HClash f Rc) D) * ‖φ D‖ ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum fun D _ => mul_le_mul_of_nonneg_right (l2 D) (sq_nonneg _))
    set K := √(2 * s * γ) * √(bot T' φ) with hK
    have K0 : 0 ≤ K := by positivity
    have a1 := mul_le_mul_of_nonneg_right m1 K0
    have a2 := mul_le_mul_of_nonneg_right m2 K0
    have t1 : |3 * form (ind (Clash f)) T' φ - form (ind (HClash f Rc)) T' φ| ≤
        3 * |form (ind (Clash f)) T' φ| + |form (ind (HClash f Rc)) T' φ| := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have e2 : 2 * √(∑ D, (3 * ind (Clash f) D - ind (HClash f Rc) D) * ‖φ D‖ ^ 2) * (4 * √(2 * s * γ) * √(bot T' φ)) =
        8 * (√(∑ D, (3 * ind (Clash f) D - ind (HClash f Rc) D) * ‖φ D‖ ^ 2) * K) := by rw [hK]; ring
    rw [e2]
    have r1' : |form (ind (Clash f)) T' φ| ≤ 2 * (√(∑ D, ind (Clash f) D * ‖φ D‖ ^ 2) * K) := by
      rw [hK]; linarith [r1]
    have r2' : |form (ind (HClash f Rc)) T' φ| ≤ 2 * (√(∑ D, ind (HClash f Rc) D * ‖φ D‖ ^ 2) * K) := by
      rw [hK]; linarith [r2]
    linarith
end MoulinMajority.Mix
