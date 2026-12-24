import Ml87.Glaze.Centred.Game.Proof.Premises.Tilt
import Ml87.Glaze.Centred.Game.Witness.Chances
import Ml87.Glaze.Centred.Game.Witness.Defs
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Steps.Witness.KeyCheck
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `Glaze.Centred.Game.Witness.Fits` at the constants of ML-DSA-87.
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
  have w : wide ρ ρ.piece 0 ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => gauss_zero _) (prod_ne_zero_iff.2 fun _ _ => gauss_zero _)
  have s : (0 : PieceSet ρ → Pair) ∈ (indep fun _ : PieceSet ρ => wide ρ ρ.piece).support := by
    rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun _ _ => w
  exact ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨0, s, (PMF.mem_support_bind_iff ..).2
    ⟨_, (PMF.support_nonempty _).some_mem, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
theorem flat_short : Short flat := fun t => by unfold flat; split <;> norm_num
theorem rows_multiplier : ∀ ρ ∈ rows, 3 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 10 ∧ 354 ≤ ρ.bt := by decide +kernel
/-- The rest zero passes the key check with the constant `κ`. -/
theorem zero_passes (h : ρ ∈ rows) : (ρ.checked 0 flat).Passes 60 54.9 0.0159925 := by
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (3 : ℝ) ≤ ρ.m₀ := by exact_mod_cast (rows_multiplier ρ h).1
  have m2 : (ρ.m₀ : ℝ) ≤ 10 := by exact_mod_cast (rows_multiplier ρ h).2.1
  have B : 0.035 ≤ ρ.B := by
    have b : (354 : ℝ) ≤ ρ.bt := by exact_mod_cast (rows_multiplier ρ h).2.2
    have s : 100000 ≤ ρ.scale := by rw [Row.scale, le_div_iff₀ (by positivity)]; nlinarith
    have f := Int.lt_floor_add_one (ρ.scale * ρ.bt / 10000)
    rw [Row.B, Row.b, le_div_iff₀ (by linarith)]; nlinarith
  have e : 2000 / ρ.scale = 2000 * (ρ.m₀ * log 2) / (9 ^ 6 * 6) := by rw [Row.scale, div_div_eq_mul_div]
  have k1 : 0.001 ≤ 2000 / ρ.scale := by rw [e, le_div_iff₀ (by norm_num)]; nlinarith
  have k2 : 2000 / ρ.scale ≤ 0.0044 := by rw [e, div_le_iff₀ (by norm_num)]; nlinarith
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
theorem dealer_sound (L size) (h : (dealer ρ L size).OnRows) : ∃ r, (dealer ρ L size).Sound r := by
  obtain ⟨e, he⟩ := zero_dealt ρ
  have pass : (dealer ρ L size).pass ⟨0, e⟩ := fun S r _ _ i _ => by
    have : ((⟨0, e⟩ : Deal ρ).heldBy i).share S i - 0 = 0 := by simp [Deal.share, Deal.heldBy]
    rw [this]; exact zero_passes (h r)
  exact ⟨_, fun d hd S r hS ls i hi => ⟨flat_short, hd S r hS ls i hi⟩,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 ⟨_, pass, he⟩, event_ne_top _ _⟩)⟩
theorem chances_more {R Z Z' a b c} (h : Chances ρ R Z a b c) (l : Z ≤ Z') : Chances ρ R Z' a b c :=
  ⟨⟨h.1.1.trans l, h.1.2⟩, fun C k e c a b s f => (h.lack C k e c a b s f).trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right l 1)), h.tail, h.fail, h.long⟩
/-- One figure `Z` serves all rows of a list. -/
theorem chances_all (R : Rotation) : ∀ l : List Row, (∀ σ ∈ l, σ ∈ rows) → ∃ Z, ∀ σ ∈ l, Chances σ R Z 1 1 1
  | [], _ => ⟨1, fun _ h => nomatch h⟩
  | σ :: l, h =>
    let ⟨Z, hZ⟩ := chances_met (h σ (List.mem_cons_self ..)) R
    let ⟨Y, hY⟩ := chances_all R l fun τ m => h τ (List.mem_cons_of_mem _ m)
    ⟨max Z Y, List.forall_mem_cons.2 ⟨chances_more hZ (le_max_left ..), fun τ m => chances_more (hY τ m) (le_max_right ..)⟩⟩
/-- The premises of the claims on forgery can be met on each row, for each list, all sizes on rows of the table, each rotation and all rules, with no mass left out. -/
theorem fits_met : ∀ ρ ∈ rows, ∀ L size R rules, (dealer ρ L size).OnRows → ∃ n : Numbers, n.spill = 0 ∧
    Setting.Fits ⟨ρ, R, dealer ρ L size, rules, fun t => exactly (ρ.sized (size t)) R⟩ n := fun ρ h L size R _ on => by
  obtain ⟨r, hr⟩ := dealer_sound L size on
  obtain ⟨Z, hZ⟩ := chances_all R rows fun _ => id
  exact ⟨⟨r, Z, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0⟩, rfl, h, on, hr, fun t => hZ _ (on t), fun t =>
    ⟨le_rfl, fun C k e c a b s f => ⟨0, fun x => (Prem.exactCovers _ _ _ _ _ _ (hZ _ (on t)) C k e c a b s f x).trans le_self_add, by simp⟩⟩, le_rfl, by norm_num, one_pos⟩
theorem rows_block : ∀ ρ ∈ rows, 0 < ρ.K ∧ ρ.K < 2 ^ 16 := by decide +kernel
/-- Each row of a key has a set of `T'` members, and a job with one block fits each listed set at each listed row of its size. -/
theorem job_met {Γ : Setting} (hs : Γ.Δ.OnRows) : (∀ t, ∃ S : Finset (Party Γ.ρ), #S = (Γ.row t).T') ∧
    ∀ S r, #S = (Γ.row r).T' → Γ.Δ.listed S r → ∃ J : Job Γ, J.S = S ∧ J.B.row = r ∧ J.Fits J.B.K 1 ∧ 0 < J.B.blocks := by
  refine ⟨fun t => ?_, fun S r hS ls => ⟨⟨S, 0, ⟨1, r, none, []⟩, []⟩, rfl, rfl,
    ⟨hS, (one_mul _).trans_lt (rows_block _ (hs r)).2, (one_mul _).le, le_rfl, ls⟩, one_pos⟩⟩
  obtain ⟨S, hS⟩ := powersetCard_nonempty (n := (Γ.row t).T') (s := (univ : Finset (Party Γ.ρ))).2
    (by rw [card_univ, Fintype.card_fin]; exact (rows_signers _ (hs t)).2.1)
  exact ⟨S, (mem_powersetCard.1 hS).2⟩

end Glaze.Game.Witness
