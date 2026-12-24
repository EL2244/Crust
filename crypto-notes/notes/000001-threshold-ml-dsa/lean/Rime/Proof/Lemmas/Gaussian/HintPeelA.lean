import Rime.Proof.Lemmas.CommitReveal.EPt
import Rime.Proof.Lemmas.Gaussian.HintDefs2
import Rime.Proof.Lemmas.Hybrids.GPCond
open Rime.Lemmas.Hints Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints.Peel
open Rime.Lemmas.Hybrids (DG wP cond Nd nsq)
open Rime.Lemmas.Hybrids.GP (Nw Cn cosum SmA Nw_eq cosum_mem tsum_fiber cond_wP_apply tsum_ite_le Cn_pos)

set_option linter.unusedSectionVars false

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

theorem Nd_eq_phi {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (x : ι → ℝ) : Nd σ x = phi σ x := by
  unfold Nd phi phi1 Hybrids.rho nsq Hints.rho
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (hσ i).ne'
  rw [div_eq_mul_inv, mul_comm]
  congr 2
  field_simp

theorem smA_of_good {Ab : (ι → ℤ) →+ G} (hA : Function.Surjective Ab) {s0 s : ι → ℝ} {ε : ℝ}
    (h : ∀ i, 0 < s0 i ∧ 0 < s i ∧ s0 i ^ 2 ≤ s i ^ 2 / 2) (hε0 : 0 ≤ ε) (hg : Good Ab s0 ε) :
    SmA Ab s ε (Fintype.card G : ℝ≥0∞)⁻¹ := by
  intro σ' u w hle
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : ∀ i, 0 < σ' i := fun i => by
    have := (h i).2.1; have := hle i
    by_contra hc; push Not at hc; nlinarith
  have hs0 : ∀ i, s0 i ≤ σ' i := fun i => by
    obtain ⟨a, b, c⟩ := h i
    have := hle i; have := hpos i
    have hsq : s i ^ 2 ≤ 2 * σ' i ^ 2 := by nlinarith
    nlinarith
  have hε : eps Ab σ' ≤ ENNReal.ofReal ε :=
    (CommitReveal.Ent.eps_anti Ab (fun i => (h i).1) hs0).trans hg
  obtain ⟨l1, l2⟩ := cosetSum_mem hA hpos hε0 hε u w
  have e : ∑' z : ι → ℤ, (if Ab z = w then Nw σ' u z else 0) =
      ENNReal.ofReal (cosetSum Ab σ' u w) := by
    rw [cosetSum, ENNReal.ofReal_tsum_of_nonneg
      (fun z => by split_ifs; exacts [(phi_pos hpos _).le, le_rfl])
      (summable_coset Ab hpos u w)]
    refine tsum_congr fun z => ?_
    split_ifs
    · rw [Nw, Nd_eq_phi hpos]
    · simp
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hU : (Fintype.card G : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
  rw [e, hU]
  have hi : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.2 hc.le
  rw [← ENNReal.ofReal_mul' hi, ← ENNReal.ofReal_mul' hi, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact ⟨ENNReal.ofReal_le_ofReal l1, ENNReal.ofReal_le_ofReal l2⟩

noncomputable def massY (Ab : (ι → ℤ) →+ G) (σ u : ι → ℝ) (o : G) (Y : Finset G) : ℝ≥0∞ :=
  ∑' z, if Ab z - o ∈ Y then Nw σ u z else 0

theorem massY_eq (Ab : (ι → ℤ) →+ G) (σ u : ι → ℝ) (o : G) (Y : Finset G) :
    massY Ab σ u o Y = ∑ y ∈ Y, cosum Ab σ u (y + o) := by
  unfold massY
  rw [tsum_fiber Ab]
  have e : ∀ b, ∑' z, (if Ab z = b then (if Ab z - o ∈ Y then Nw σ u z else 0) else 0) =
      if b - o ∈ Y then cosum Ab σ u b else 0 := fun b => by
    unfold cosum
    split_ifs with hb
    · exact tsum_congr fun z => by split_ifs with h1 h2 <;> simp_all
    · rw [← tsum_zero]
      exact tsum_congr fun z => by split_ifs with h1 h2 <;> simp_all
  simp_rw [e]
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij' (fun b => b - o) (fun y => y + o) ?_ ?_ ?_ ?_ ?_) <;> simp

theorem massY_mem {Ab : (ι → ℤ) →+ G} {s : ι → ℝ} {ε : ℝ} {U : ℝ≥0∞} (hS : SmA Ab s ε U) {σ : ι → ℝ}
    (hle : ∀ j, s j ≤ √2 * σ j) (u : ι → ℝ) (o : G) (Y : Finset G) :
    (Y.card : ℝ≥0∞) * (ENNReal.ofReal (1 - ε) * U) ≤ massY Ab σ u o Y ∧
      massY Ab σ u o Y ≤ (Y.card : ℝ≥0∞) * (ENNReal.ofReal (1 + ε) * U) := by
  rw [massY_eq]
  constructor
  · calc (Y.card : ℝ≥0∞) * (ENNReal.ofReal (1 - ε) * U) = ∑ _y ∈ Y, ENNReal.ofReal (1 - ε) * U := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => (cosum_mem hS hle u (y + o)).1
  · calc ∑ y ∈ Y, cosum Ab σ u (y + o) ≤ ∑ _y ∈ Y, ENNReal.ofReal (1 + ε) * U :=
          Finset.sum_le_sum fun y _ => (cosum_mem hS hle u (y + o)).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem tot_ne_top {Ab : (ι → ℤ) →+ G} {s : ι → ℝ} {ε : ℝ} {U : ℝ≥0∞} (hS : SmA Ab s ε U) (hUt : U ≠ ⊤)
    {σ : ι → ℝ} (hle : ∀ j, s j ≤ √2 * σ j) (u : ι → ℝ) : ∑' z, Nw σ u z ≠ ⊤ := by
  rw [tsum_fiber Ab]
  refine ENNReal.sum_ne_top.2 fun b _ => ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUt) (cosum_mem hS hle u b).2

theorem cond_DG_eq {σ u : ι → ℝ} (hσ : ∀ i, 0 < σ i) (E : (ι → ℤ) → Prop) [hd : DecidablePred E] (htot : ∑' z, Nw σ u z ≠ ⊤)
    (hE0 : ∑' z, (if E z then Nw σ u z else 0) ≠ 0) (z : ι → ℤ) :
    Hybrids.cond (DG σ u) E z = (if E z then Nw σ u z else 0) / ∑' z', (if E z' then Nw σ u z' else 0) := by
  obtain rfl : hd = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  set g : (ι → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Hybrids.rho σ fun j => (z j : ℝ) - u j) with hg
  set c := ENNReal.ofReal (Cn σ) with hc
  have c0 : c ≠ 0 := by simp [hc, Cn_pos hσ]
  have c1 : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN : ∀ z, Nw σ u z = c * g z := fun z => Nw_eq hσ u z
  have hE : ∀ z, (if E z then Nw σ u z else 0) = c * (if E z then g z else 0) := fun z => by
    split_ifs <;> simp [hN]
  have hsE : ∑' z, (if E z then Nw σ u z else 0) = c * ∑' z, (if E z then g z else 0) := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr hE
  have hs : ∑' z, Nw σ u z = c * ∑' z, g z := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr hN
  have hg1 : ∑' z, g z ≠ ⊤ := fun h => htot (by rw [hs, h, ENNReal.mul_top c0])
  have hgE0 : ∑' z, (if E z then g z else 0) ≠ 0 := fun h => hE0 (by rw [hsE, h, mul_zero])
  have hg0 : ∑' z, g z ≠ 0 := fun h0 => hgE0 (le_antisymm ((tsum_ite_le E g).trans h0.le) bot_le)
  change Hybrids.cond (wP g) E z = _
  rw [cond_wP_apply E hg0 hg1 hgE0, hsE, hE, ENNReal.mul_div_mul_left _ _ c0 c1]

theorem within_of_ratio {α : Type} (p q : PMF α) (F c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h1 : ∀ a, c * q a ≤ p a) (h2 : ∀ a, p a ≤ c * F * q a) : Within F p q := by
  have hc1 : c ≤ 1 := by
    calc c = ∑' a, c * q a := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
      _ ≤ ∑' a, p a := ENNReal.tsum_le_tsum h1
      _ = 1 := p.tsum_coe
  have hcF : 1 ≤ c * F := by
    calc (1 : ℝ≥0∞) = ∑' a, p a := p.tsum_coe.symm
      _ ≤ ∑' a, c * F * q a := ENNReal.tsum_le_tsum h2
      _ = c * F := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
  have hinv : c⁻¹ ≤ F := by
    calc c⁻¹ = c⁻¹ * 1 := (mul_one _).symm
      _ ≤ c⁻¹ * (c * F) := by gcongr
      _ = F := ENNReal.inv_mul_cancel_left hc0 hct
  intro a
  constructor
  · calc p a ≤ c * F * q a := h2 a
      _ ≤ 1 * F * q a := by gcongr
      _ = F * q a := by rw [one_mul]
  · calc q a = c⁻¹ * (c * q a) := (ENNReal.inv_mul_cancel_left hc0 hct).symm
      _ ≤ c⁻¹ * p a := by gcongr; exact h1 a
      _ ≤ F * p a := by gcongr

end Rime.Lemmas.GaussianHints.Peel
