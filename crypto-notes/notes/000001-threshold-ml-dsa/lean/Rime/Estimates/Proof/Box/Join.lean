import Common.OracleGames.Proof.Chains
import Rime.Estimates.Proof.Box.Base
import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Box.Many
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
theorem near_le {a b b' x e : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (hb : b ≤ b') : a ≤ (√(b' + e) + x) ^ 2 :=
  chains.2.2.2 a b' x e ha (chains.2.2.1 a b b' x x e e (by linarith) le_rfl h)
theorem loopFactor_nonneg {F : Frame} {φ : Figures} (h : F.Fit φ) : 0 ≤ loopFactor F φ := by
  obtain ⟨c, -, -⟩ := h
  have e := c.e; have p := c.half
  have x0 : 0 ≤ φ.p0 / (8 * φ.e) := div_nonneg (by linarith) (by linarith)
  have x1 : φ.p0 / (8 * φ.e) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact div_nonneg (sq_nonneg _) (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith)))
theorem ends_of (enters : Enters) (keys : Keys) (blinds : Blinds) (loops : Loops) (guards : Guards) (flips : Flips)
    (ghosts : Ghosts) (calls : Calls) (solves : Solves) (forges : Forges) : Ends := by
  intro F φ B fit v weak hv
  have L := pow_nonneg (loopFactor_nonneg fit) F.na
  have hv' := blinds F φ B fit v hv
  have unset : (ideal F φ true (.loop .kept) .unset).chance (blind F B) ≤ unsetBound F φ v B := by
    have a := near_le (chance_nonneg _ _) (calls F φ _ fit v hv')
      (((guards F φ _ fit (.loop .called) .unset).1).trans (le_min (solves F φ B fit) (forges F φ B fit v hv)))
    exact (ghosts F φ _ fit v hv').trans (add_le_add a le_rfl)
  refine (enters F φ B fit _).1.trans (mul_le_mul_of_nonneg_left ?_ L)
  refine (enters F φ B fit _).2.trans ((keys F φ B fit _).trans (mul_le_mul_of_nonneg_left ?_ fit.2.2.2.1))
  have c := (guards F φ (blind F B) fit (.loop .kept) (.claim weak)).2.1
  suffices d : (ideal F φ true (.loop .kept) (.claim weak)).chance (blind F B) ≤ _ by
    refine le_trans (by linarith) (add_le_add le_rfl d)
  cases weak with
  | true => exact (guards F φ _ fit (.loop .kept) .unset).2.2.trans unset
  | false =>
    have e := fit.1.e; have l := fit.2.1
    refine (loops F φ _ fit _).2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    refine (flips F φ _ fit).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))) le_rfl) le_rfl)
    exact (loops F φ _ fit _).1.trans (mul_le_mul_of_nonneg_left unset L)
theorem shape {p₀ p₁ p₂ p₃ p₄ p₅ dA dE s r a x e X : ℝ} (ha : 2 ≤ a) (n₃ : 0 ≤ p₃) (n₅ : 0 ≤ p₅)
    (h₀ : p₀ ≤ p₁) (h₁ : p₁ ≤ p₂ + dA + dE) (h₂ : p₂ ≤ Real.exp s * p₃ ^ (1 - 1 / 16384 : ℝ)) (h₃ : Near p₃ p₄ x e)
    (h₄ : p₄ ≤ Real.exp r * p₅ ^ (1 - 1 / a)) (h₅ : p₅ ≤ X) :
    p₀ ≤ dA + dE + Real.exp s * ((√(Real.exp r * X ^ (1 - 1 / a) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ) := by
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have u := near_le n₃ h₃ (h₄.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow n₅ h₅ θ) (Real.exp_pos _).le))
  have w := h₂.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow n₃ u (by norm_num)) (Real.exp_pos _).le)
  linarith
theorem Many.bound_of (ends : Ends) (early : Many.Early) (guards : Many.Guards) (samples : Many.Samples)
    (freshens : Many.Freshens) (stages : Many.Stages) (rejects : Many.Rejects) (peels : Many.Peels) (joins : Many.Joins) :
    BoundFlags := by
  intro ρ W C' φ y top B weak h₁ h₂ h tries v ht hv
  have j := joins ρ W C' φ y top B weak h₁ h₂ h
  have e := h.common.e
  exact shape h.common.order (chance_nonneg _ _) (chance_nonneg _ _) (early ρ W C' φ y top B weak h₁ h₂ h)
    (guards ρ W C' φ y top B weak h₁ h₂ h) (samples ρ W C' φ y top B weak h₁ h₂ h)
    (freshens ρ W C' φ y top B weak h₁ h₂ h v hv)
    ((stages ρ W C' φ y top B weak h₁ h₂ h).trans (rejects ρ W C' φ y top B weak h₁ h₂ h))
    ((peels ρ W C' φ y top B weak h₁ h₂ h).trans (mul_le_mul_of_nonneg_left
      ((j.1 tries).trans (ends (Many.frame ρ W tries) φ _ ⟨h.common, h.above.1, ht, h.grid⟩ v weak (j.2 v hv)))
      (pow_nonneg (by linarith) _)))
end Rime.Estimates.Rest.Core
