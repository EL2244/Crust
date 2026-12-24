import Common.OracleGames.Proof.Chains
import Rime.Proof.Box.Base
import Rime.Proof.Box.End
import Rime.Proof.Box.Many
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
theorem near_le {a b b' x e : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (hb : b ≤ b') : a ≤ (√(b' + e) + x) ^ 2 :=
  chains.2.2.2 a b' x e ha (chains.2.2.1 a b b' x x e e (by linarith) le_rfl h)
theorem loopFactor_nonneg {F : Frame} {φ : Figures} (h : F.Fit φ) : 0 ≤ loopFactor F φ := by
  obtain ⟨c, -, -⟩ := h
  have e := c.e; have p := c.half
  have x0 : 0 ≤ φ.p0 / (8 * φ.e) := div_nonneg (by linarith) (by linarith)
  have x1 : φ.p0 / (8 * φ.e) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact div_nonneg (sq_nonneg _) (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith)))
theorem ends_of (loops : Loops) (guards : Guards) (keys : Keys) (flips : Flips) (ghosts : Ghosts) (calls : Calls)
    (solves : Solves) (forges : Forges) : Ends := by
  intro F φ B fit v weak hv
  have L := pow_nonneg (loopFactor_nonneg fit) F.na
  have unset : (ideal F φ false true (.loop .kept) .unset).chance B ≤ unsetBound F φ v B := by
    have a := near_le (chance_nonneg _ _) (calls F φ B fit v hv)
      (((guards F φ B fit false (.loop .called) .unset).1).trans (le_min (solves F φ B fit) (forges F φ B fit v hv)))
    exact (ghosts F φ B fit v hv).trans (add_le_add a le_rfl)
  refine (loops F φ B fit true _).1.trans (mul_le_mul_of_nonneg_left ?_ L)
  have a := (guards F φ B fit true (.loop .kept) (.claim weak)).1
  have b := keys F φ B fit (.claim weak)
  have c := (guards F φ B fit false (.loop .kept) (.claim weak)).2.1
  suffices d : (ideal F φ false true (.loop .kept) (.claim weak)).chance B ≤ _ by
    refine le_trans (by linarith) (add_le_add le_rfl d)
  cases weak with
  | true => exact (guards F φ B fit false (.loop .kept) .unset).2.2.trans unset
  | false =>
    have e := fit.1.e; have l := fit.2.1
    refine (loops F φ B fit false _).2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    refine (flips F φ B fit).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))) le_rfl) le_rfl)
    exact (loops F φ B fit false _).1.trans (mul_le_mul_of_nonneg_left unset L)
theorem passRate_nonneg (G : Setting) : 0 ≤ 1 / passRate G := by
  unfold passRate; split_ifs
  · norm_num
  · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
theorem shape {p₀ p₁ p₂ p₃ p₄ p₅ P dA dE s r a x e X : ℝ} (hP : 0 ≤ P) (ha : 2 ≤ a) (n₃ : 0 ≤ p₃) (n₅ : 0 ≤ p₅)
    (h₀ : p₀ ≤ P * p₁) (h₁ : p₁ ≤ p₂ + dA + dE) (h₂ : p₂ ≤ Real.exp s * p₃ ^ (1 - 1 / 16384 : ℝ)) (h₃ : Near p₃ p₄ x e)
    (h₄ : p₄ ≤ Real.exp r * p₅ ^ (1 - 1 / a)) (h₅ : p₅ ≤ X) :
    p₀ ≤ P * (dA + dE + Real.exp s * ((√(Real.exp r * X ^ (1 - 1 / a) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ)) := by
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have u := near_le n₃ h₃ (h₄.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow n₅ h₅ θ) (Real.exp_pos _).le))
  have w := h₂.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow n₃ u (by norm_num)) (Real.exp_pos _).le)
  exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith) hP)
theorem Single.bound_of (ends : Ends) (early : Single.Early) (guards : Single.Guards) (samples : Single.Samples)
    (freshens : Single.Freshens) (rejects : Single.Rejects) (joins : Single.Joins) : BoundOpen := by
  intro ℓ W φ dither least mark B weak h tries v ht hv
  have j := joins ℓ W φ dither least mark B weak h
  exact shape (passRate_nonneg _) h.common.order (chance_nonneg _ _) (chance_nonneg _ _) (early ℓ W φ dither least mark B weak h)
    (guards ℓ W φ dither least mark B weak h) (samples ℓ W φ dither least mark B weak h)
    (freshens ℓ W φ dither least mark B weak h v hv) (rejects ℓ W φ dither least mark B weak h)
    ((j.1 tries).trans (ends (Single.frame ℓ W least tries) φ _ ⟨h.common, h.least.1, ht⟩ v weak (j.2 v hv)))
theorem Many.bound_of (ends : Ends) (early : Many.Early) (guards : Many.Guards) (samples : Many.Samples)
    (freshens : Many.Freshens) (stages : Many.Stages) (rejects : Many.Rejects) (peels : Many.Peels) (joins : Many.Joins) :
    BoundMasked := by
  intro ρ W C' φ y top B weak h₁ h₂ h tries v ht hv
  have j := joins ρ W C' φ y top B weak h₁ h₂ h
  have e := h.common.e
  exact shape (passRate_nonneg _) h.common.order (chance_nonneg _ _) (chance_nonneg _ _) (early ρ W C' φ y top B weak h₁ h₂ h)
    (guards ρ W C' φ y top B weak h₁ h₂ h) (samples ρ W C' φ y top B weak h₁ h₂ h)
    (freshens ρ W C' φ y top B weak h₁ h₂ h v hv)
    ((stages ρ W C' φ y top B weak h₁ h₂ h).trans (rejects ρ W C' φ y top B weak h₁ h₂ h))
    ((peels ρ W C' φ y top B weak h₁ h₂ h).trans (mul_le_mul_of_nonneg_left
      ((j.1 tries).trans (ends (Many.frame ρ W tries) φ _ ⟨h.common, h.above.1, ht⟩ v weak (j.2 v hv)))
      (pow_nonneg (by linarith) _)))
end Rime.Core
