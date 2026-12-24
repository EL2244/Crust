import Rime.Proof.Lemmas.Gaussian.HintDefs2
import Rime.Proof.Lemmas.Hybrids.GBase
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.Hybrids (DG wP cond SR nsq rho Nd NdV coin Cn)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus gPlus kappa dF psiF Psi)

namespace SplitCos

theorem pdfM_diag {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (x : ι → ℝ) :
    pdfM (Matrix.diagonal fun i => σ i ^ 2) x = Nd σ x := by
  have hinv : (Matrix.diagonal fun i => σ i ^ 2)⁻¹ = Matrix.diagonal fun i => (σ i ^ 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (pow_pos (hσ i) 2).ne'
  have hq : x ⬝ᵥ ((Matrix.diagonal fun i => (σ i ^ 2)⁻¹) *ᵥ x) = nsq σ x := by
    unfold nsq dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]; field_simp [(hσ i).ne']
  have hdet : √(Matrix.diagonal fun i => σ i ^ 2).det = ∏ i, σ i := by
    rw [Matrix.det_diagonal, Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun i _ => (hσ i).le)]
  unfold pdfM rhoM Nd rho
  rw [hinv, hq, hdet, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  field_simp

theorem tsum_ite_mul {α : Type} (c : ℝ≥0∞) (f : α → ℝ≥0∞) (P : α → Prop) :
    ∑' z, (if P z then c * f z else 0) = c * ∑' z, if P z then f z else 0 := by
  rw [← ENNReal.tsum_mul_left]; congr 1; funext z; split_ifs <;> simp

theorem ratio_le {c X Y lo hi e : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (hX : c * X ≤ hi) (hY : lo ≤ c * Y)
    (he : hi ≤ e * lo) : X ≤ e * Y := by
  refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 (hX.trans (he.trans ?_))
  calc e * lo ≤ e * (c * Y) := by gcongr
    _ = c * (e * Y) := by ring

theorem rho_sq_div {ι : Type} [Fintype ι] (σ x v : ι → ℝ) :
    rho σ x ^ 2 / rho σ (fun i => x i + v i) = Real.exp (nsq σ v) * rho σ (fun i => x i - v i) := by
  have key : nsq σ (fun i => x i + v i) + nsq σ (fun i => x i - v i) = 2 * nsq σ x + 2 * nsq σ v := by
    unfold nsq
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold rho
  rw [sq, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  linarith

end SplitCos

open Rime.Lemmas.GaussianHints.SplitCos in
theorem splitCos (hS : SmoothA) (hMj : Major) {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ v : ι → ℝ) (ω ε M α bmax : ℝ) (hAb : Function.Surjective Ab) (hσ : ∀ i, 0 < σ i)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hM : 1 < M) (hα : 0 ≤ α) (hb0 : 0 < bmax)
    (hb : √(nsq σ v) ≤ bmax) (hg : Good Ab (fun i => ω * σ i) ε) (w : G) :
    let S : ((ι → ℤ) → ℝ) → ℝ≥0∞ := fun f => ∑' z, if Ab z = w then ENNReal.ofReal (f z) else 0
    let ρ : (ι → ℤ) → ℝ := fun z => rho σ fun i => (z i : ℝ)
    let ρ1 : (ι → ℤ) → ℝ := fun z => rho σ fun i => z i + v i
    let b := √(nsq σ v)
    let y : (ι → ℤ) → ℝ := fun z => xiS σ v (fun i => z i + v i) - kappa M b
    S ρ1 ≠ 0 ∧ S ρ1 ≠ ∞ ∧ S ρ ≤ ENNReal.ofReal (e1 ε) * S ρ1 ∧ S ρ1 ≤ ENNReal.ofReal (e1 ε) * S ρ ∧
      S (fun z => ρ1 z * dF b (y z)) ≤ ENNReal.ofReal (e1 ε * M * mP ω M bmax) * S ρ1 ∧
      S (fun z => ρ1 z * psiF α b (y z)) ≤ ENNReal.ofReal (e1 ε * M * gP ω α M bmax) * S ρ1 ∧
      S (fun z => ρ z ^ 2 / ρ1 z) ≤ ENNReal.ofReal (Real.exp (bmax ^ 2) * e1 ε) * S ρ1 := by
  intro S ρ ρ1 b y
  simp only [S, ρ, ρ1, y, b]
  have hCn := Cn_pos hσ
  set c : ℝ≥0∞ := ENNReal.ofReal (Cn σ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact (ENNReal.ofReal_pos.2 hCn).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have he1 : 0 ≤ e1 ε := div_nonneg (by linarith) (by linarith)
  set lo := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hlo
  set hi := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hhi
  have hlo0 : lo ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG)).ne'
  have hfac : ∀ K : ℝ, (1 + ε) / Fintype.card G * K = e1 ε * K * ((1 - ε) / Fintype.card G) := by
    intro K; unfold e1; field_simp [show (1 - ε) ≠ 0 by linarith]
  have he : hi ≤ ENNReal.ofReal (e1 ε) * lo := by
    rw [hhi, hlo, ← ENNReal.ofReal_mul he1]
    apply le_of_eq; congr 1; have := hfac 1; simp only [mul_one] at this; exact this
  have hpsd : (Matrix.diagonal (fun i => σ i ^ 2) - Matrix.diagonal fun i => (ω * σ i) ^ 2).PosSemidef := by
    rw [Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    have h1 : ω ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ σ i ^ 2 := sq_nonneg _
    nlinarith
  have hR : ∀ m : ι → ℝ, lo ≤ c * (∑' z, if Ab z = w then ENNReal.ofReal (rho σ fun i => (z i : ℝ) - m i) else 0) ∧
      c * (∑' z, if Ab z = w then ENNReal.ofReal (rho σ fun i => (z i : ℝ) - m i) else 0) ≤ hi := by
    intro m
    have h := (hS ι G Ab (fun i => ω * σ i) ε _ m hAb (fun i => mul_pos hω0 (hσ i)) hε0 hg hpsd).1 w
    rw [← tsum_ite_mul]
    have hcongr : (∑' z, if Ab z = w then c * ENNReal.ofReal (rho σ fun i => (z i : ℝ) - m i) else 0) =
        ∑' z, if Ab z = w then ENNReal.ofReal (pdfM (Matrix.diagonal fun i => σ i ^ 2) fun i => z i - m i) else 0 := by
      refine tsum_congr fun z => ?_
      split_ifs
      · rw [pdfM_diag hσ, Nd_eq, ENNReal.ofReal_mul hCn.le]
      · rfl
    rw [hcongr]
    exact ⟨h.1, h.2⟩
  have hR0 := hR 0
  have hR1 := hR (-v)
  have hRv := hR v
  simp only [Pi.zero_apply, sub_zero] at hR0
  simp only [Pi.neg_apply, sub_neg_eq_add] at hR1
  set S1 := ∑' z, if Ab z = w then ENNReal.ofReal (rho σ fun i => (z i : ℝ) + v i) else 0 with hS1
  have hnsq0 : 0 ≤ nsq σ v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hclip : ∀ (F : ℝ → ℝ) (K : ℝ),
      c * (∑' z, if Ab z = w then ENNReal.ofReal ((rho σ fun i => (z i : ℝ) + v i) * F (xiS σ v (fun i => (z i : ℝ) + v i) - kappa M (√(nsq σ v)))) else 0) ≤ ENNReal.ofReal ((1 + ε) / Fintype.card G * K) →
      0 ≤ K → (∑' z, if Ab z = w then ENNReal.ofReal ((rho σ fun i => (z i : ℝ) + v i) * F (xiS σ v (fun i => (z i : ℝ) + v i) - kappa M (√(nsq σ v)))) else 0) ≤ ENNReal.ofReal (e1 ε * K) * S1 := by
    intro F K h hK
    refine ratio_le hc0 hct h hR1.1 (le_of_eq ?_)
    rw [hlo, ← ENNReal.ofReal_mul (mul_nonneg he1 hK), hfac K]
  have hmaj : ∀ F : ℝ → ℝ, (∀ z : ι → ℤ, ENNReal.ofReal (F (xiS σ v (fun i => (z i : ℝ) - (-v) i) - kappa M (√(nsq σ v))) * Nd σ fun i => (z i : ℝ) - (-v) i) = c * ENNReal.ofReal ((rho σ fun i => (z i : ℝ) + v i) * F (xiS σ v (fun i => (z i : ℝ) + v i) - kappa M (√(nsq σ v))))) := by
    intro F z
    simp only [Pi.neg_apply, sub_neg_eq_add]
    rw [Nd_eq, hc, ← ENNReal.ofReal_mul hCn.le]
    congr 1; ring
  have hlast : (∑' z, if Ab z = w then ENNReal.ofReal ((rho σ fun i => (z i : ℝ)) ^ 2 /
      rho σ fun i => (z i : ℝ) + v i) else 0) ≤ ENNReal.ofReal (Real.exp (bmax ^ 2) * e1 ε) * S1 := by
    have hpt : ∀ z : ι → ℤ, ENNReal.ofReal ((rho σ fun i => (z i : ℝ)) ^ 2 / rho σ fun i => (z i : ℝ) + v i) =
        ENNReal.ofReal (Real.exp (nsq σ v)) * ENNReal.ofReal (rho σ fun i => (z i : ℝ) - v i) := by
      intro z; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, rho_sq_div]
    simp_rw [hpt]
    rw [tsum_ite_mul]
    have h1 := ratio_le hc0 hct hRv.2 hR1.1 he
    have hexp : Real.exp (nsq σ v) ≤ Real.exp (bmax ^ 2) := Real.exp_le_exp.2 (by
      rw [← Real.sq_sqrt hnsq0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2)
    calc ENNReal.ofReal (Real.exp (nsq σ v)) * _ ≤ ENNReal.ofReal (Real.exp (nsq σ v)) * (ENNReal.ofReal (e1 ε) * S1) := by
          gcongr
      _ ≤ ENNReal.ofReal (Real.exp (bmax ^ 2)) * (ENNReal.ofReal (e1 ε) * S1) := by gcongr
      _ = ENNReal.ofReal (Real.exp (bmax ^ 2) * e1 ε) * S1 := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  have hne0 : S1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR1; exact hlo0 (le_antisymm hR1.1 bot_le)
  have hnet : S1 ≠ ∞ := by
    intro ht; rw [ht, ENNReal.mul_top hc0] at hR1; exact ENNReal.ofReal_ne_top (top_le_iff.1 hR1.2)
  by_cases hv : v = 0
  · have hb0' : √(nsq σ v) = 0 := by
      rw [hv]; simp [nsq]
    refine ⟨hne0, hnet, ratio_le hc0 hct hR0.2 hR1.1 he, ratio_le hc0 hct hR1.2 hR0.1 he, ?_, ?_, hlast⟩
    · rw [hb0']; simp [dF]
    · rw [hb0']; simp [psiF, dF]
  · have hbpos : 0 < √(nsq σ v) := by
      apply Real.sqrt_pos.2
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      have hvi : v i / σ i ≠ 0 := div_ne_zero hi (hσ i).ne'
      calc 0 < (v i / σ i) ^ 2 := by positivity
        _ ≤ nsq σ v := Finset.single_le_sum (f := fun i => (v i / σ i) ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
    have hg0 : 0 < 1 - ω ^ 2 := by nlinarith
    have hmj := hMj ι G Ab σ v (-v) ω ε M α (kappa M (√(nsq σ v))) w hAb hσ hv hω0 hω1 hε0 (by linarith) hα hg
    dsimp only at hmj
    obtain ⟨h1, h2⟩ := hmj
    have hsum : ∀ F : ℝ → ℝ, (∑' z, if Ab z = w then ENNReal.ofReal (F (xiS σ v (fun i => (z i : ℝ) - (-v) i) -
        kappa M (√(nsq σ v))) * Nd σ fun i => (z i : ℝ) - (-v) i) else 0) = c * ∑' z, if Ab z = w then
        ENNReal.ofReal ((rho σ fun i => (z i : ℝ) + v i) * F (xiS σ v (fun i => (z i : ℝ) + v i) -
          kappa M (√(nsq σ v)))) else 0 := by
      intro F
      rw [← tsum_ite_mul]
      refine tsum_congr fun z => ?_
      split_ifs
      · exact hmaj F z
      · rfl
    have hη := Renyi.Resp.etaPlus_mono hg0 (by linarith : (0:ℝ) < M) hbpos hb
    have hγ := Renyi.Resp.gPlus_mono hg0 (by linarith : (0:ℝ) < M) hα hbpos hb
    have hη0 := Renyi.Resp.etaPlus_nonneg (g := 1 - ω ^ 2) hbpos.le (by linarith : (0:ℝ) ≤ M)
      (kappa M (√(nsq σ v)))
    have hγ0 := Renyi.Resp.gPlus_nonneg hg0 (by linarith : (0:ℝ) ≤ M) α (√(nsq σ v))
      (kappa M (√(nsq σ v)))
    refine ⟨hne0, hnet, ratio_le hc0 hct hR0.2 hR1.1 he, ratio_le hc0 hct hR1.2 hR0.1 he, ?_, ?_, hlast⟩
    · have k := hclip (dF (√(nsq σ v))) _
        (by rw [← hsum]; exact h1) (mul_nonneg (by linarith) hη0)
      refine k.trans ?_
      gcongr ENNReal.ofReal ?_ * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη (by linarith)) he1
    · have k := hclip (psiF α (√(nsq σ v))) _
        (by rw [← hsum]; exact h2) (mul_nonneg (by linarith) hγ0)
      refine k.trans ?_
      gcongr ENNReal.ofReal ?_ * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ (by linarith)) he1

end Rime.Lemmas.GaussianHints
