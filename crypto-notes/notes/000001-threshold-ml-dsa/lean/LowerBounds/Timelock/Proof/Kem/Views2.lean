import LowerBounds.Timelock.Proof.Kem.Views
/-! Repeated trials record every heavy key. -/

namespace LowerBounds.Timelock.Views

open Finset
open scoped Classical

variable {Ω Pb : Type*} [Fintype Ω] [DecidableEq Pb]

noncomputable def Wm (w : Ω → ℝ) (m : ℕ) (ωs : Fin m → Ω) : ℝ := ∏ i, w (ωs i)

theorem Wm_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (m : ℕ) (ωs : Fin m → Ω) : 0 ≤ Wm w m ωs :=
  prod_nonneg fun i _ => hw _

theorem Wm_sum (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (m : ℕ) : ∑ ωs : Fin m → Ω, Wm w m ωs = 1 := by
  unfold Wm
  have := prod_univ_sum (fun _ : Fin m => (univ : Finset Ω)) (fun _ ω => w ω)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp [hw1]

theorem miss_one (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (Sg : Ω → Finset Pb) (h : Pb) (m : ℕ) :
    Pw (Wm w m) (fun ωs => ∀ i, h ∉ Sg (ωs i)) = (1 - Pw w (fun ω => h ∈ Sg ω)) ^ m := by
  have e1 : 1 - Pw w (fun ω => h ∈ Sg ω) = ∑ ω, w ω * (if h ∉ Sg ω then 1 else 0) := by
    unfold Pw; rw [← hw1, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp_all
  rw [e1]
  unfold Pw Wm
  have := prod_univ_sum (fun _ : Fin m => (univ : Finset Ω)) (fun _ ω => w ω * (if h ∉ Sg ω then (1 : ℝ) else 0))
  rw [Fintype.piFinset_univ] at this
  rw [prod_const, card_univ, Fintype.card_fin] at this
  rw [this]
  refine sum_congr rfl fun ωs _ => ?_
  beta_reduce
  rw [prod_mul_distrib]
  congr 1
  by_cases hall : ∀ i, h ∉ Sg (ωs i)
  · rw [if_pos hall, prod_eq_one fun i _ => if_pos (hall i)]
  · rw [if_neg hall]; push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact (prod_eq_zero (mem_univ i) (if_neg (not_not.2 hi))).symm

theorem round_bound (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Sg : Ω → Finset Pb) (L : Finset Pb)
    (hSg : ∀ ω, Sg ω ⊆ L) (γ : ℝ) (hγ : 0 ≤ γ) (k : ℕ) (hk : 0 < k) (hγk : γ ≤ k) (hL : L.card ≤ k)
    (auth : Finset Pb → Prop) (hmono : ∀ s t, s ⊆ t → auth s → auth t) (succ : Ω → Prop) (ε η : ℝ)
    (hε : Pw w (fun ω => ¬ succ ω) ≤ ε) (hη : Pw w (fun ω => succ ω ∧ ¬ auth (Sg ω)) ≤ η) (m : ℕ) :
    1 - ε - η - γ - k * (1 - γ / k) ^ m ≤
      Pw (Wm w m) (fun ωs => auth ((univ : Finset (Fin m)).biUnion fun i => Sg (ωs i))) := by
  have hW0 := Wm_nonneg w hw m
  have hW1 := Wm_sum w hw1 m
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 ≤ 1 - γ / k := by rw [sub_nonneg, div_le_one hk']; exact hγk
  have hPnn : 0 ≤ Pw (Wm w m) (fun ωs => auth ((univ : Finset (Fin m)).biUnion fun i => Sg (ωs i))) :=
    sum_nonneg fun ωs _ => mul_nonneg (hW0 ωs) (by split_ifs <;> norm_num)
  have hha := heavy_auth w hw hw1 Sg L hSg γ hγ k hk hL auth hmono succ ε η hε hη
  split_ifs at hha with ha
  ·
    set Hv := heavy w Sg L γ k
    have hmiss : Pw (Wm w m) (fun ωs => ∃ h ∈ Hv, ∀ i, h ∉ Sg (ωs i)) ≤ k * (1 - γ / k) ^ m := by
      refine (Pw_union (Wm w m) hW0 Hv _).trans ?_
      calc ∑ h ∈ Hv, Pw (Wm w m) (fun ωs => ∀ i, h ∉ Sg (ωs i))
          = ∑ h ∈ Hv, (1 - Pw w (fun ω => h ∈ Sg ω)) ^ m := sum_congr rfl fun h _ => miss_one w hw1 Sg h m
        _ ≤ ∑ _h ∈ Hv, (1 - γ / k) ^ m := sum_le_sum fun h hh => by
            have hp := (mem_filter.1 hh).2
            have hp1 : Pw w (fun ω => h ∈ Sg ω) ≤ 1 := by
              rw [← hw1]; exact sum_le_sum fun ω _ => by
                split_ifs <;> nlinarith [hw ω]
            exact pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = Hv.card * (1 - γ / k) ^ m := by rw [sum_const, nsmul_eq_mul]
        _ ≤ k * (1 - γ / k) ^ m := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq m)
            exact_mod_cast (card_filter_le _ _).trans hL
    have hcov := Pw_cover3 (Wm w m) hW0 hW1
      (fun ωs => auth ((univ : Finset (Fin m)).biUnion fun i => Sg (ωs i)))
      (fun ωs => ∃ h ∈ Hv, ∀ i, h ∉ Sg (ωs i)) (fun _ => False) (fun ωs => by
        by_cases hc : ∃ h ∈ Hv, ∀ i, h ∉ Sg (ωs i)
        · exact Or.inr (Or.inl hc)
        · push Not at hc
          refine Or.inl (hmono _ _ (fun h hh => ?_) ha)
          obtain ⟨i, hi⟩ := hc h hh
          exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
    have hF : Pw (Wm w m) (fun _ => False) = 0 := by simp [Pw]
    have hε0 : 0 ≤ ε := le_trans (sum_nonneg fun ω _ => mul_nonneg (hw ω) (by split_ifs <;> norm_num)) hε
    have hη0 : 0 ≤ η := le_trans (sum_nonneg fun ω _ => mul_nonneg (hw ω) (by split_ifs <;> norm_num)) hη
    linarith
  · have : 0 ≤ k * (1 - γ / k) ^ m := by positivity
    linarith

theorem exp_bound (γ lam : ℝ) (k m : ℕ) (hk : 0 < k) (hγ : 0 < γ) (hγk : γ ≤ k) (hm : lam * k / γ ≤ m) :
    (k : ℝ) * (1 - γ / k) ^ m ≤ k * Real.exp (-lam) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 ≤ 1 - γ / k := by rw [sub_nonneg, div_le_one hk']; exact hγk
  apply mul_le_mul_of_nonneg_left _ hk'.le
  calc (1 - γ / k) ^ m ≤ (Real.exp (-(γ / k))) ^ m := by
        apply pow_le_pow_left₀ hq
        have := Real.add_one_le_exp (-(γ / k)); linarith
    _ = Real.exp (-(γ / k) * m) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-lam) := by
        apply Real.exp_le_exp.2
        have : lam ≤ γ / k * m := by
          rw [div_le_iff₀ hγ] at hm
          rw [div_mul_eq_mul_div, le_div_iff₀ hk']; linarith
        linarith

end LowerBounds.Timelock.Views
