import NistP.Formulas.RunTactic
import NistP.Formulas.MultiAddScaled
import NistP.Models.Link.Lemmas
/-! # A step of the join of eight lanes

The products of step-5r4 (catalogue), none early or late, for points whose denominators share a factor c that the program does not need. -/
set_option linter.unusedVariables false

namespace NistP.Formulas.step_frame

variable {𝔽 : Type*}

/-- Inputs: X, N, z, e, x, n. Results: X', N', z', e'. -/
def prog : Slp where
  nIn := 6
  lines := [
    .sub (.mul (.var 4) (.var 2)) (.var 0),  -- h = x z - X
    .sub (.mul (.var 5) (.var 3)) (.var 1),  -- r = n e - N
    .smul 4 (.sq (.var 6)),  -- I = 4 h^2
    .sub (.sq (.var 7)) (.mul (.var 8) (.add (.var 6) (.smul 3 (.var 0)))),  -- E = r^2 - I (h + 3 X)
    .smul 2 (.mul (.var 1) (.var 6)),  -- d = 2 N h
    .mul (.var 10) (.var 8),  -- t = d I
    .mul (.var 7) (.var 9),  -- u = r E
    .sq (.var 9),  -- EE = E^2
    .mul (.var 2) (.var 13),  -- z' = z EE
    .mul (.mul (.var 3) (.var 9)) (.var 13),  -- e' = (e E) EE
    .add (.smul 2 (.var 12)) (.var 11),  -- K = 2 u + t
    .add (.mul (.var 4) (.var 14)) (.mul (.var 16) (.var 10)),  -- X' = x z' + K d
    .sub (.mul (.var 16) (.add (.var 13) (.smul 2 (.mul (.var 1) (.add (.var 12) (.var 11)))))) (.mul (.var 5) (.var 15))  -- N' = K (EE + 2 N (u + t)) - n e'
  ]
  outs := [17, 18, 14, 15]

variable [Field 𝔽] [DecidableEq 𝔽]

/-- From R and T to 2R + T. -/
theorem correct (h₂ : (2 : 𝔽) ≠ 0)
    {a b X N z e x n c X' N' z' e' : 𝔽}
    {R T : Pt a b}
    (π_R : Rep.xnzz R X N (z * c ^ 2) (e * c ^ 3))
    (π_T : Rep.jacN T x n c)
    (ε : prog.eval [X, N, z, e, x, n] = [X', N', z', e'])
    (ξ_0 : T ≠ R)
    (ξ_1 : T ≠ (-2 : ℤ) • R) :
    Rep.xnzz ((2 : ℤ) • R + T : Pt a b) X' N' (z' * c ^ 2) (e' * c ^ 3) := by
  obtain ⟨p, q, π_R, ν, ρ, rfl, rfl⟩ := π_R
  obtain ⟨s, t, π_T, hc, rfl, rfl⟩ := π_T
  obtain ⟨x', y', hS, hx, hy, hn⟩ := π_R.double_add_zsmul π_T ξ_0 ξ_1
  have hz : z ≠ 0 := left_ne_zero_of_mul ν
  obtain ⟨Z, rfl, rfl⟩ : ∃ Z, z = Z ^ 2 ∧ e = Z ^ 3 := by
    have k : z ^ 3 = e ^ 2 := mul_right_cancel₀ (pow_ne_zero 6 hc) (by linear_combination ρ)
    exact ⟨e / z, by field_simp; linear_combination k, by field_simp; linear_combination e * k⟩
  generalize hE : 4 * (Z * c) ^ 6 * daddE p q s t = E
  have hD : E ≠ 0 := hE ▸ mul_ne_zero (mul_ne_zero (by rw [show (4 : 𝔽) = 2 * 2 by norm_num]; exact mul_ne_zero h₂ h₂)
    (pow_ne_zero _ (mul_ne_zero (fun h => hz (by rw [h]; ring)) hc))) hn
  have ρ : ∀ h, h = s * c ^ 2 * Z ^ 2 - p * (Z ^ 2 * c ^ 2) → ∀ r, r = 2 * t * c ^ 3 * Z ^ 3 - 2 * q * (Z ^ 3 * c ^ 3) → ∀ I, I = ((4 : ℤ) : 𝔽) * (h * h) →
      ∀ D, D = r * r - I * (h + ((3 : ℤ) : 𝔽) * (p * (Z ^ 2 * c ^ 2))) → ∀ d, d = ((2 : ℤ) : 𝔽) * (2 * q * (Z ^ 3 * c ^ 3) * h) → ∀ f, f = d * I → ∀ u, u = r * D → ∀ EE, EE = D * D →
      ∀ z₁, z₁ = Z ^ 2 * EE → ∀ e₁, e₁ = Z ^ 3 * D * EE → ∀ K, K = ((2 : ℤ) : 𝔽) * u + f → ∀ X₁, X₁ = s * c ^ 2 * z₁ + K * d →
      ∀ N₁, N₁ = K * (EE + ((2 : ℤ) : 𝔽) * (2 * q * (Z ^ 3 * c ^ 3) * (u + f))) - 2 * t * c ^ 3 * e₁ → X' = X₁ → N' = N₁ → z' = z₁ → e' = e₁ →
      X' = 16 * (Z * c) ^ 14 * daddX p q s t ∧ N' = 128 * (Z * c) ^ 21 * daddY p q s t ∧ z' = Z ^ 2 * E ^ 2 ∧ e' = Z ^ 3 * E ^ 3 := by
    intro h _ r _ I _ D _ d _ f _ u _ EE _ z₁ _ e₁ _ K _ X₁ _ N₁ _ _ _ _ _
    subst_vars
    simp only [daddX, daddY, daddE]; push_cast
    exact ⟨by ring, by ring, by ring, by ring⟩
  have k : X' = 16 * (Z * c) ^ 14 * daddX p q s t ∧ N' = 128 * (Z * c) ^ 21 * daddY p q s t ∧ z' = Z ^ 2 * E ^ 2 ∧ e' = Z ^ 3 * E ^ 3 :=
    Slp.elimF prog ε (by kernel_exact ρ)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := k
  exact ⟨x', y', hS, mul_ne_zero (mul_ne_zero hz (pow_ne_zero _ hD)) (pow_ne_zero _ hc), by ring, by rw [← hE, ← hx]; ring, by rw [← hE, ← hy]; ring⟩

end NistP.Formulas.step_frame
