import Cost.Statement.Centres
import Cost.Proof.Noise.Gaussians
/-! # One table for each coefficient, chosen by its place -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Finset

/-- Code for each place makes code that picks by the place. -/
theorem draws_switch {N k s : ℕ} {ν : Fin (N + 1) → PMF ℤ} (h : ∀ i, Made s fun c => Draws (N + 1) (fun _ => ν i) c k) :
    Made ((N + 1) * (s + wd N + 7) + 4) fun c => Draws (N + 1) ν c (k + (N + 1) * (3 * wd N + 5) + 4) := by
  let f (t : ℕ) : Code := (h (.ofNat _ t)).code
  refine ⟨.comp (switch f N) (.pair .snd .id), fun O v i => ?_, ?_⟩
  · obtain ⟨d, hd, e⟩ := run_switch (E := O.library) (v := pair v (num i)) (f := f) N (Nat.le_of_lt_succ i.isLt)
    have x := (h (.ofNat _ i)).spec O v i
    rw [show Fin.ofNat (N + 1) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at x
    have y : Ex O.library 0 O.port (pair (num i) (pair v (num i))) (sample (ν i)) (sized 40) (switch f N) (k + d) := ⟨by
      rw [e, show f i = (h i).code from congrArg (fun j => (h j).code) (Fin.ext (Nat.mod_eq_of_lt i.isLt))]
      exact x.out.right _ fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩⟩
    exact (y.after (c' := .pair .snd .id) rfl).mono (fun _ _ => id) (by omega)
  · have := size_switch (f := f) (s := s) N fun t _ => (h _).choose_spec.2
    simp only [Code.size]; omega
theorem noiseAt_claim : NoiseAt := fun ν₁ ν₂ B k hB => by
  obtain ⟨c₁, d₁, s₁⟩ := draws_switch (N := 1279) (ν := fun i => tabled (ν₁ i) B k) fun i => table_draws _ (ν₁ i) B k hB
  obtain ⟨c₂, d₂, s₂⟩ := draws_switch (N := 1535) (ν := fun i => tabled (ν₂ i) B k) fun i => table_draws _ (ν₂ i) B k hB
  have w : wd 1279 = 12 ∧ wd 1535 = 12 := by decide +kernel
  obtain ⟨M, hM, H⟩ := widens d₁ d₂
  rw [w.1] at s₁ H; rw [w.2] at s₂ H
  refine ⟨M, by generalize (2 * B + 1) * (k + 3) = x at *; omega, fun O env matrix D => ⟨(H O env matrix D _ (by omega)).1, fun χ => ?_⟩⟩
  rw [← (H O env matrix D _ le_rfl).2 χ]
  refine (mlwe_near _ _ _ D).trans ((statDist_conv ..).trans ?_)
  refine (add_le_add (statDist_self χ).le ((statDist_indep₂ ..).trans (add_le_add
    (sum_le_sum fun i _ => statDist_tabled (ν₁ i) B k) (sum_le_sum fun i _ => statDist_tabled (ν₂ i) B k)))).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
theorem gaussiansAt_claim : GaussiansAt := fun a₁ a₂ a u h₁ h₂ g₁ g₂ ha c₁ c₂ => by
  have low : 21 ≤ a := by exact_mod_cast h₁.trans g₁
  obtain ⟨M, hM, H⟩ := noiseAt_claim (fun i => rest a₁ (u.1 i)) (fun i => rest a₂ (u.2 i)) (15 * a) 180 (by simp only [q]; omega)
  refine ⟨M, by omega, fun O env matrix D => ⟨runs_mono (H O env matrix D).1 (by omega), ?_⟩⟩
  have n := (H O env matrix D).2 Stock.key
  have d := mlwe_near (O.world env matrix) (gaussAt a₁ a₂ u) (conv Stock.key (restAt a₁ a₂ u)) D
  have v₁ := slack_anti (by norm_num) h₁; have v₂ := slack_anti (by norm_num) h₂
  have s : statDist (gaussAt a₁ a₂ u) (conv Stock.key (restAt a₁ a₂ u)) ≤ 1 / 2 ^ 143 := by
    rw [conv_restAt]
    refine (statDist_indep₂ ..).trans ((add_le_add (sum_le_sum fun i _ => (gaussians a₁ (u.1 i) (by linarith)).2.2.1)
      (sum_le_sum fun i _ => (gaussians a₂ (u.2 i) (by linarith)).2.2.1)).trans ?_)
    have := sizes.2.2.2.2.1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  have r₁ := rho_fifteen (by linarith) g₁; have r₂ := rho_fifteen (by linarith) g₂
  have t₁ := sum_le_sum fun i (_ : i ∈ univ) =>
    tail_rest (a := a₁) (by linarith) (c₁ i) (15 * a)
  have t₂ := sum_le_sum fun i (_ : i ∈ univ) =>
    tail_rest (a := a₂) (by linarith) (c₂ i) (15 * a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t₁ t₂
  have big : (a : ℝ) ≤ 2 ^ 18 := by exact_mod_cast ha.le
  have r : 2816 * (2 * ((15 * a : ℕ) : ℝ)) / 2 ^ 180 ≤ 1 / 2 ^ 145 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  refine (abs_sub_le _ _ _).trans (add_le_add (d.trans s) n |>.trans ?_)
  push_cast at t₁ t₂ r₁ r₂ r ⊢; linarith
end Cost.Ladder
