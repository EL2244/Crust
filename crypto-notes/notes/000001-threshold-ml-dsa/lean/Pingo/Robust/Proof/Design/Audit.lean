import Pingo.Robust.Proof.Design.Exact

/-! # An audited nonce (Lemma A) -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory ProbabilityTheory Finset Classical JointTest JointTest.Proof Coin
open Common
open Common.Lattice (gaussMat)
open scoped ENNReal

/-- The nonce alone has at most `e e_s` times the masses of the centred discrete Gaussian on the kept images. -/
theorem drawn_le {d m : ℕ} {W : Type} [Finite W] {I : Images d W} {η e : ℝ} {P : Glaze.Party d m} {μ : Measure (Glaze.Vec (m + 1))}
    (h1 : η < 1) (h : Honest I η P) (b : Scores.Bounded e μ) :
    RatioLe (.ofReal (e * smoothFactor η)) (drawn I P μ) (given (gaussMat P.cov⁻¹ 0) fun y => I.image y ∈ I.good) := fun y => by
  have := b.1
  have mn := measurable_nonceLaw h.2.1 h.2.2 h1
  have s := (JointTest.cosetMass _ _ _ I η P h1 h).1
  have e0 := smooth_nonneg s h1; have e1 := zero_le_one.trans (Scores.Proof.bounded_nonneg b)
  have z := size_pos s s.2.1
  refine (mix_le b.2 mn y).trans ?_
  rw [mix_apply _ mn, ENNReal.ofReal_mul e1, mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases hy : I.image y ∈ I.good
  swap; · simp only [nonceLaw_zero h.2.1 h.2.2 h1 _ hy, lintegral_zero, zero_le]
  have t := ((JointTest.paddedNonce _ _ _ I η P h1 h).2.2 (fun _ => 1) measurable_const y hy).2
  simp only [mul_one, lintegral_one, measure_univ] at t
  rw [given_apply' h.1.1 s h1 s.2.1, if_pos hy]
  refine t.trans (le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_right (inv_over_mem s h1 s.2.1 0).1 _) _))
  have p : 0 < 1 - η := by linarith
  simp only [Pi.zero_apply, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_pos.2 p).le, ← ENNReal.ofReal_mul (normal_nonneg _ _), smoothFactor,
    ← ENNReal.ofReal_mul (div_pos (by linarith) p).le]
  congr 1; field_simp

theorem gauss_pairs (A : Mat) {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h2 : 1 ≤ s₂) :
    (given (gaussMat (twoWidths s₁ s₂)⁻¹ 0) fun y => (images A).image y ∈ (images A).good).map parts =
      given (around (s₁, s₂) 0) fun y => Inside (image A y) := by
  have wp : ∀ i, 1 ≤ width s₁ s₂ i := fun i => by unfold width; split_ifs <;> assumption
  rw [← given_map_equiv (partsEquiv ℤ), twoWidths_eq, inv_diag fun i => one_pos.trans_le (wp i), Lattice.gaussMat_diagP wp]
  · simp only [mem_good]; rfl
  · intro z
    rw [map_equiv_apply, Equiv.symm_symm, around, Gauss.indep₂_apply, prod_split (show 5 * 256 + 6 * 256 = 11 * 256 by norm_num)]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
    · exact congrArg (fun s => gauss s _ _) (congrFun (congrArg Prod.fst (parts_width s₁ s₂)) i).symm
    · exact congrArg (fun s => gauss s _ _) (congrFun (congrArg Prod.snd (parts_width s₁ s₂)) i).symm

variable {Γ : Family} {C : Finset (Party Γ)} {h : Handed Γ} {some : 0 < Γ.row.active} {κ : Dealt Γ} {k : KeyOnly.Key} {a b : ℕ}

theorem draw_eq (hr : Γ.row ∈ Coin.rows) (g : Scores.Good Γ C h κ k) (A) (i) (hi : i ∈ (test Γ C h some a b).crew A) (tw) :
    ((test Γ C h some a b).draw κ k A i tw).map (·.2) =
      (drawn (images k.1.2) ((κ.2 i A.1.1).party Γ.row 0) (latent (Γ.tw.turn tw) (Γ.tw.shift tw))).map parts := ext_mean fun φ => by
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  have z := Scores.Proof.honest_zero hr g.2 (g.1.passes A.1 i (mem_sdiff.1 hi).1)
  have := (latent_bounded (Γ.tw.turn tw) (Γ.tw.shift tw)).1
  simp only [mean_bind', mean_pure', mean_map]
  rw [drawn, mean_mix _ (measurable_nonceLaw z.2.1 z.2.2 h1)]
  exact mean_drawn h1 z.2.1 z.2.2 tw fun y => φ (parts y)

/-- Lemma A. -/
theorem audit_le (hr : Γ.row ∈ Coin.rows) (g : Scores.Good Γ C h κ k) (A) (i) (hi : i ∈ (test Γ C h some a b).crew A) (tw) :
    RatioLe (.ofReal (cutFactor * smoothFactor (1 / 2 ^ 110))) (((test Γ C h some a b).draw κ k A i tw).map (·.2))
      (audited (test Γ C h some a b) k.1.2) := by
  obtain ⟨v1, v2⟩ := Scores.Proof.variances_ge hr
  have z := Scores.Proof.honest_zero hr g.2 (g.1.passes A.1 i (mem_sdiff.1 hi).1)
  have d := (drawn_le (by norm_num) z (latent_bounded (Γ.tw.turn tw) (Γ.tw.shift tw))).map parts
  rw [Scores.Proof.cov_eq hr, gauss_pairs _ (Real.one_le_sqrt.2 (by linarith)) (Real.one_le_sqrt.2 (by linarith))] at d
  rw [draw_eq hr g A i hi]; exact d

end Pingo.Robust.Proof.Design
