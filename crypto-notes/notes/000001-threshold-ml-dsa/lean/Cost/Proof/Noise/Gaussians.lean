import Cost.Proof.Noise.Draw
import Cost.Proof.Noise.Tail
/-! # Wide Gaussians: a table of 30 a thresholds of 180 bits for each part -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder Finset
open Data (code)

section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] {E : Library} {M : Reduction} {o : Q → Bool}
  {ρ b : ℕ} {ok : Val → Prop}
omit [Data I] [Nonempty I] [Data I'] in
theorem own_mono (a : Prog Q R α) : ∀ s n n', n ≤ n' → M.Own α' R' E o ρ b ok a s n → M.Own α' R' E o ρ b ok a s n' := by
  induction a with
  | ret a => exact fun s n n' e h => ⟨h.1, Ends.mono (fun r m u => ⟨u.1.trans e, u.2.1, u.2.2.trans (by omega)⟩) h.2⟩
  | draw l k ih => exact fun s n n' e h => ⟨h.1, fun x hx => ih x s n n' e (h.2 x hx)⟩
  | ask x k ih =>
    refine fun s n n' e h => ⟨h.1, ?_⟩
    have h2 := h.2
    change ite _ _ _ at h2 ⊢
    split_ifs at h2 ⊢
    exacts [fun r => ih r s n n' e (h2 r), Ends.mono (fun r m u => ⟨u.1.trans e, u.2.1, ih _ _ _ _ (by omega) u.2.2⟩) h2]
theorem costs_mono {A : I → Prog Q R α} {ι T T' : ℕ} (h : M.Costs I' α' R' E o ρ b A ι T ok) (e : T ≤ T') :
    M.Costs I' α' R' E o ρ b A ι T' ok := fun i hi =>
  Ends.mono (fun r m u => ⟨u.1.trans e, u.2.1, own_mono _ _ _ _ (by omega) u.2.2⟩) (h i hi)
theorem runs_mono [Nonempty α'] {O : Oracles} {A : I → Prog O.Q O.R α} {T T' : ℕ} (h : O.Runs I' α' M A T) (e : T ≤ T') :
    O.Runs I' α' M A T' := ⟨costs_mono h.1 e, h.2⟩
end

theorem gaussians_claim : Gaussians := fun a₁ a₂ a h₁ h₂ g₁ g₂ ha => by
  have low : 21 ≤ a := by exact_mod_cast h₁.trans g₁
  obtain ⟨M, hM, H⟩ := noise_claim (rest a₁ 0) (rest a₂ 0) (15 * a) 180 (by simp only [q]; omega)
  refine ⟨M, by omega, fun O env matrix D => ⟨?_, ?_⟩⟩
  · exact runs_mono (H O env matrix D).1 (by omega)
  · have n := (H O env matrix D).2 Stock.key
    have d := mlwe_near (O.world env matrix) (gauss₂ a₁ a₂) (conv Stock.key (indep₂ (fun _ => rest a₁ 0) fun _ => rest a₂ 0)) D
    have s : statDist (gauss₂ a₁ a₂) (conv Stock.key (indep₂ (fun _ => rest a₁ 0) fun _ => rest a₂ 0)) ≤ 1 / 2 ^ 143 := by
      rw [← coefficients.1]
      refine (statDist_indep₂ (fun _ => gauss a₁) _ (fun _ => gauss a₂) _).trans ?_
      have u₁ := (gaussians a₁ 0 (by linarith)).2.2.1; have u₂ := (gaussians a₂ 0 (by linarith)).2.2.1
      have v₁ := slack_anti (by norm_num) h₁; have v₂ := slack_anti (by norm_num) h₂
      have := sizes.2.2.2.2.1
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
    have t₁ := tail_rest (a := a₁) (u := 0) (by linarith) (by simp) (15 * a)
    have t₂ := tail_rest (a := a₂) (u := 0) (by linarith) (by simp) (15 * a)
    have r₁ := rho_fifteen (by linarith) g₁; have r₂ := rho_fifteen (by linarith) g₂
    have big : (a : ℝ) ≤ 2 ^ 18 := by exact_mod_cast ha.le
    have r : 2816 * (2 * ((15 * a : ℕ) : ℝ)) / 2 ^ 180 ≤ 1 / 2 ^ 145 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    refine (abs_sub_le _ _ _).trans (add_le_add (d.trans s) n |>.trans ?_)
    norm_num at *; linarith
end Cost.Ladder
