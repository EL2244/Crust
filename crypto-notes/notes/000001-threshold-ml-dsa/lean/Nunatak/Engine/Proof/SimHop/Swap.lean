import Nunatak.Engine.Proof.SimHop.Statement
import Common.Tools.Given
/-! # Swapping a draw and its redraw

Proofs of `SimHop.SwapGiven` and of the fits of keys: `BatchTagsUniform`, `FitBatchKey`, `AttemptTagsUniform` and
`FitAttemptKey`. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol
open scoped ENNReal

section General
variable {α β γ : Type}

theorem event_map_ne_zero {p : PMF α} {f : α → γ} {v : γ} (hv : v ∈ (p.map f).support) :
    p.toOuterMeasure {x | f x = v} ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  exact event_ne_zero_iff.2 ⟨x, rfl, hx⟩

/-- A mean splits into the mean over the image, of the mean given the image. -/
theorem mean_given_fiber (p : PMF α) (f : α → γ) (F : α → ℝ≥0∞) :
    mean p F = mean (p.map f) (fun v => mean (given p fun x => f x = v) F) := by
  have e (v : γ) : p.map f v * mean (given p fun x => f x = v) F = mean p fun x => if f x = v then F x else 0 := by
    have := mul_mean_given p (fun x => f x = v) F
    rw [← this, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [show mean (p.map f) (fun v => mean (given p fun x => f x = v) F) =
      ∑' v, p.map f v * mean (given p fun x => f x = v) F from rfl, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => if_neg (Ne.symm hv), if_pos rfl]

/-- **A draw and its redraw may change places** (`SwapGiven`). -/
theorem swapGiven : SwapGiven := by
  intro α β γ p q f g h
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map]
  rw [mean_given_fiber p f, mean_given_fiber q g, ← h]
  refine mean_congr _ fun v hv => ?_
  have hp := event_map_ne_zero hv
  have hq : q.toOuterMeasure {y | g y = v} ≠ 0 := event_map_ne_zero (h ▸ hv)
  rw [mean_congr (given p fun x => f x = v)
      (g' := fun x => mean (given q fun y => g y = v) fun y => φ (x, y)) fun x hx => by rw [given_passes hp hx],
    mean_congr (given q fun y => g y = v)
      (g' := fun y => mean (given p fun x => f x = v) fun x => φ (x, y)) fun y hy => by rw [given_passes hq hy]]
  exact mean_comm _ _ _

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]

theorem mean_unif_ite (b : γ) (G : γ → ℝ≥0∞) :
    mean (unif γ) (fun b' => if b' = b then G b' else 0) = (Fintype.card γ : ℝ≥0∞)⁻¹ * G b := by
  rw [mean_unif, Finset.sum_ite_eq' Finset.univ b G, if_pos (Finset.mem_univ _), ENNReal.div_eq_inv_mul]

/-- A uniform draw, given the second part of its image under a bijection onto a product, is the first part uniform. -/
theorem given_equiv_snd (e : α ≃ β × γ) (b : γ) :
    given (unif α) (fun x => (e x).2 = b) = (unif β).map fun a => e.symm (a, b) := by
  have key (φ : α → ℝ≥0∞) : mean (unif α) (fun x => if (e x).2 = b then φ x else 0) =
      (Fintype.card γ : ℝ≥0∞)⁻¹ * mean (unif β) fun a => φ (e.symm (a, b)) := by
    rw [← unif_map_equiv e.symm, mean_map, mean_unif_prod]
    simp only [Equiv.apply_symm_apply]
    rw [← mean_mul]
    refine mean_congr _ fun a _ => ?_
    exact mean_unif_ite b (fun b' => φ (e.symm (a, b')))
  have hev : (unif α).toOuterMeasure {x | (e x).2 = b} = (Fintype.card γ : ℝ≥0∞)⁻¹ := by
    rw [← mean_ind]
    have := key fun _ => 1
    simp only [mean_const, mul_one] at this
    rw [← this]
    exact mean_congr _ fun x _ => by unfold ind; split_ifs <;> rfl
  have hne : (Fintype.card γ : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hnt : (Fintype.card γ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  refine ext_mean fun φ => ?_
  have h1 := mul_mean_given (unif α) (fun x => (e x).2 = b) φ
  rw [hev, key φ] at h1
  rw [mean_map]
  exact (ENNReal.mul_right_inj hne hnt).1 h1

theorem unif_map_snd : (unif (β × γ)).map Prod.snd = unif γ := by
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_unif_prod]
  simp

/-- The second part of the image of a uniform draw under a bijection onto a product is uniform. -/
theorem unif_map_equiv_snd (e : α ≃ β × γ) : (unif α).map (fun x => (e x).2) = unif γ := by
  rw [show (fun x => (e x).2) = Prod.snd ∘ e from rfl, ← PMF.map_comp, unif_map_equiv, unif_map_snd]

end General

/-! ## Keys of a batch -/

/-- A key of a batch as its matrix and its key tags on the piece `s`. -/
def batchEquiv (s : ModPair) : BatchKey ≃ Chi × (Fin 256 → Tag) where
  toFun κ := (κ.1, keyTags κ s)
  invFun z := (z.1, keyMasks z.1 s z.2)
  left_inv κ := by
    obtain ⟨χ, K⟩ := κ
    show ((χ, keyMasks χ s (keyTags (χ, K) s)) : BatchKey) = (χ, K)
    congr 1
    funext k
    simp [keyMasks, keyTags]
  right_inv z := by
    obtain ⟨χ, U⟩ := z
    show ((χ, keyTags (χ, keyMasks χ s U) s) : Chi × (Fin 256 → Tag)) = (χ, U)
    congr 1
    funext k
    simp [keyMasks, keyTags]

theorem batchTagsUniform : BatchTagsUniform := fun s => unif_map_equiv_snd (batchEquiv s)

theorem fitBatchKey : FitBatchKey := fun s U => given_equiv_snd (batchEquiv s) U

/-! ## One-time keys of an attempt -/

/-- A one-time key of an attempt as its `Δ` and its tags under `χ` on `v` and `η`. -/
def attemptEquiv (M : EtaMac) (χ : Chi) (v : ModPair) (η : Eta) : AttemptKey M ≃ M.F × AttemptTags M where
  toFun κ := (κ.2.2.1, attemptTags χ κ v η)
  invFun z := keyFor χ v η z.2 z.1
  left_inv κ := by
    obtain ⟨k1, k2, Δ, β⟩ := κ
    simp [keyFor, attemptTags, EtaMac.tag]
  right_inv z := by
    obtain ⟨Δ, T1, T2, T3⟩ := z
    simp [keyFor, attemptTags, EtaMac.tag]

theorem attemptTagsUniform : AttemptTagsUniform := fun M χ v η => unif_map_equiv_snd (attemptEquiv M χ v η)

theorem fitAttemptKey : FitAttemptKey := fun M χ v η T => given_equiv_snd (attemptEquiv M χ v η) T

end Nunatak.Engine.SimHop
