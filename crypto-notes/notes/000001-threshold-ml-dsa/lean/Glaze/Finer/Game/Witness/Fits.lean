import Glaze.Witness.KeyCheck
import Common.Tools.GaussVec
import Glaze.Finer.Game.Proof.Premises.Tilt
import Glaze.Finer.Game.Witness.Chances
import Glaze.Finer.Game.Witness.Defs
import Glaze.Finer.Game.Proof.Premises.Rows
import Glaze.Finer.Game.Proof.Keys
-- A copy of `Glaze.Game.Witness.Fits` for cells of 11 bits and more signers.
/-! # Glaze: the premises of the claims can be met on each row -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Finset Real Glaze.Witness Glaze.Proof
variable {ρ : Row}

theorem gauss_zero (s : ℝ) : gauss s 0 0 ≠ 0 := by
  rw [gauss]
  split_ifs with h
  · exact mul_ne_zero (ENNReal.ofReal_pos.2 (exp_pos _)).ne' (ENNReal.inv_ne_zero.2 h.2)
  · exact (PMF.mem_support_pure_iff ..).2 rfl
/-- Some deal with all pieces zero has a positive mass. -/
theorem zero_dealt (ρ : Row) : ∃ e, (⟨0, e⟩ : Deal ρ) ∈ (deal ρ).support := by
  have w : wide ρ ρ.α 0 ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => gauss_zero _) (prod_ne_zero_iff.2 fun _ _ => gauss_zero _)
  have s : (0 : PieceSet ρ → Pair) ∈ (indep fun _ : PieceSet ρ => wide ρ ρ.α).support := by
    rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun _ _ => w
  exact ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨0, s, (PMF.mem_support_bind_iff ..).2
    ⟨_, (PMF.support_nonempty _).some_mem, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
theorem flat_short : Short flat := fun t => by unfold flat; split <;> norm_num
theorem rows_multiplier : ∀ ρ ∈ rows, 3 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 11 ∧ 354 ≤ ρ.bt := by decide +kernel
/-- The rest zero passes the key check with the constant `κ`. -/
theorem zero_passes (h : ρ ∈ rows) : (ρ.checked 0 flat).Passes 49 44.76 0.0159925 := by
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (3 : ℝ) ≤ ρ.m₀ := by exact_mod_cast (rows_multiplier ρ h).1
  have m2 : (ρ.m₀ : ℝ) ≤ 11 := by exact_mod_cast (rows_multiplier ρ h).2.1
  have B : 0.035 ≤ ρ.B := by
    have b : (354 : ℝ) ≤ ρ.bt := by exact_mod_cast (rows_multiplier ρ h).2.2
    have s : 100000 ≤ ρ.scale := by rw [Row.scale, le_div_iff₀ (by positivity)]; nlinarith
    have f := Int.lt_floor_add_one (ρ.scale * ρ.bt / 10000)
    rw [Row.B, Row.b, le_div_iff₀ (by linarith)]; nlinarith
  have e : 2000 / ρ.scale = 2000 * (ρ.m₀ * log 2) / (9 ^ 6 * 6) := by rw [Row.scale, div_div_eq_mul_div]
  have k1 : 0.001 ≤ 2000 / ρ.scale := by rw [e, le_div_iff₀ (by norm_num)]; nlinarith
  have k2 : 2000 / ρ.scale ≤ 0.0048 := by rw [e, div_le_iff₀ (by norm_num)]; nlinarith
  have κ : (ρ.checked 0 flat).kappa = const (2000 / ρ.scale) := funext fun t => by
    have : selfAdjoint flat t = if t = 0 then 2000 else 0 := by revert t; decide +kernel
    simp only [Row.checked, this, const]
    split <;> simp
  have hk : (ρ.checked 0 flat).kappaSq = fun _ => (2000 / ρ.scale) ^ 2 := funext fun j => by
    simp only [Checked.kappaSq, κ, value_const, Complex.ofReal_re]
  have hl : (ρ.checked 0 flat).load = fun _ => 0 := funext fun j => by simp [Checked.load, Row.checked, value]
  have len : (ρ.checked 0 flat).len = ρ.B := rfl
  refine ⟨κ ▸ selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rw [κ, value_const, Complex.ofReal_re]; exact le_trans (by norm_num) k1
  · rw [hk, hl, zero_div]; positivity
  · rw [hk, avg_const, sd_const, len]; nlinarith
  · rw [hl, avg_const, sd_const, len]; nlinarith
/-- The dealer is sound on each row, for each list. -/
theorem dealer_sound (h : ρ ∈ rows) (L) : ∃ r, (dealer ρ L).Sound r := by
  obtain ⟨e, he⟩ := zero_dealt ρ
  have pass : (dealer ρ L).pass ⟨0, e⟩ := fun S _ _ i _ => by
    have : ((⟨0, e⟩ : Deal ρ).heldBy i).share S i - 0 = 0 := by simp [Deal.share, Deal.heldBy]
    rw [this]; exact zero_passes h
  exact ⟨_, fun d hd S hS ls i hi => ⟨flat_short, hd S hS ls i hi⟩,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 ⟨_, pass, he⟩, event_ne_top _ _⟩)⟩
/-- The premises of the claims on forgery can be met on each row, for each list, each rotation and all rules, with no mass left out. -/
theorem fits_met : ∀ ρ ∈ rows, ∀ L R rules, ∃ n : Numbers, n.spill = 0 ∧ Setting.Fits ⟨ρ, R, dealer ρ L, rules, exactly ρ R⟩ n := fun ρ h L R _ => by
  obtain ⟨r, hr⟩ := dealer_sound h L
  obtain ⟨Z, hZ⟩ := chances_met h R
  exact ⟨⟨r, Z, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0⟩, rfl, h, hr, hZ,
    ⟨le_rfl, fun C k e c a b s f => ⟨0, fun x => (Prem.exactCovers _ _ _ _ _ _ hZ C k e c a b s f x).trans le_self_add, by simp⟩⟩, le_rfl, by norm_num, one_pos⟩
theorem rows_block : ∀ ρ ∈ rows, 0 < ρ.K ∧ ρ.K < 2 ^ 16 := by decide +kernel
/-- Each row has a set of `T'` members, and a job with one block fits each such set that is listed. -/
theorem job_met {Γ : Setting} (h : Γ.ρ ∈ rows) : (∃ S : Finset (Party Γ.ρ), #S = Γ.ρ.T') ∧
    ∀ S, #S = Γ.ρ.T' → Γ.Δ.listed S → ∃ J : Job Γ, J.S = S ∧ J.Fits Γ.ρ.K 1 ∧ 0 < J.B := by
  obtain ⟨S, hS⟩ := powersetCard_nonempty (n := Γ.ρ.T') (s := (univ : Finset (Party Γ.ρ))).2
    (by rw [card_univ, Fintype.card_fin]; exact (rows_signers _ h).2.1)
  exact ⟨⟨S, (mem_powersetCard.1 hS).2⟩, fun S hS ls =>
    ⟨⟨S, 0, 1, []⟩, rfl, ⟨hS, by simpa using (rows_block _ h).2, by simp, le_rfl, ls⟩, one_pos⟩⟩

end Glaze.Game.Witness
