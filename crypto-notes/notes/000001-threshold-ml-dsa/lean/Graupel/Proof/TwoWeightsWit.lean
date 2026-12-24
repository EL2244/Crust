import Graupel.Proof.TwoWeightsNum
import Graupel.Proof.TwoWeightsWitSpec
import Graupel.Proof.WeightsWit
open Common.Hop
namespace Graupel.Proof.Two.Weights
export Graupel.Proof.Weights (Holds Setup chance_game mass_eq mass_pos put_same rest_moment rest_ora rest_test)
end Graupel.Proof.Two.Weights
namespace Graupel.Proof.Two.Weights.Wit
export Graupel.Proof.Weights.Wit (chance_fin earlier guess holds_one one rare_of share share_card share_one test_new)
end Graupel.Proof.Two.Weights.Wit
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Two.Weights.Wit
open Classical Function Common Graupel.Proof.Hops.Tool
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Hide (Ends worth_sure worth_ret worth_draw worth_new still_new two_pow_le avg_is chance_alike reading)
open scoped ENNReal
variable {S : Setup}

theorem many : (1 : ℝ) / Fintype.card Drawn ≤ 1 / 2 ^ 520 := by
  have : 2 ^ 520 ≤ Fintype.card Drawn := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    exact two_pow_le (by norm_num) (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this)
theorem eps_ge : 1 / 2 ^ 234 ≤ eps := by
  have : (2 : ℝ) ^ (-(234 : ℕ) : ℝ) ≤ 2 ^ (-233.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at this
  exact this
theorem eps_le : eps ≤ 1 / 4 := by
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) root_eps 2
  rw [Real.sq_sqrt eps_pos.le] at this
  exact this.trans (by norm_num)
theorem one_rare : (1 : ℝ) / Fintype.card Drawn ≤ eps := many.trans (le_trans (by norm_num) eps_ge)
theorem tight : Tight := by
  have n : (0 : ℝ) < Fintype.card Drawn := Nat.cast_pos.2 Fintype.card_pos
  have fl := Nat.floor_le (mul_nonneg eps_pos.le n.le)
  obtain ⟨A, -, card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Drawn)) (n := ⌊eps * Fintype.card Drawn⌋₊)
    (Nat.cast_le (α := ℝ).1 (fl.trans (by rw [Finset.card_univ]; nlinarith [eps_le])))
  have e := share_card (S := text) A
  have up : eps < share (S := text) A + 1 / Fintype.card Drawn := by
    rw [e, card, ← add_div, lt_div_iff₀ n]; exact Nat.lt_floor_add_one _
  refine ⟨A, by rw [e, card, div_le_iff₀ n]; exact fl, up, ?_⟩
  have : (1 : ℝ) / 2 ^ 520 ≤ 1 / 2 ^ 234 / 2 := by norm_num
  linarith [many, eps_ge]
theorem earlier_held : Earlier := fun d d' ne => by
  rw [chance_game, earlier, rest_moment, if_pos ⟨List.not_mem_nil, by simp [Weights.State.start], fun _ => by simp [Reshare.Range.chance]⟩,
    worth_draw, ← share_one (S := text) 0, share]
  refine congrArg _ ((congrArg _ (funext fun u => ?_)).trans (avg_const ..))
  rw [rest_test, worth_new _ rfl]
  refine (congrArg _ (funext fun y => ?_)).trans (avg_const ..)
  rw [rest_moment, if_pos ⟨by simpa [Weights.State.tested, Weights.State.after, Weights.State.start] using ne.symm,
    by simp [Weights.State.tested, Weights.State.after, Weights.State.start], rare_of ((share_one (S := text) y).trans_le one_rare)⟩, worth_draw]
  refine (congrArg _ (funext fun u' => ?_)).trans (avg_const ..)
  rw [rest_test]
  refine (test_new (A := {y}) (still_new _ (by simp [ne.symm]) rfl) fun w => ?_).trans
    ((ENNReal.toReal_eq_toReal_iff' (chance_fin _ _) (chance_fin _ _)).1
      ((share_one (S := text) y).trans (share_one (S := text) 0).symm))
  simp [Weights.State.tested, Weights.State.after, Weights.State.start, holds_one]
theorem guess_held : Guess := fun d u => by
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩
  · rw [chance_game, guess, rest_ora, worth_new _ rfl, ← ENNReal.toReal_ofReal mass_pos.le, mass_eq]
    refine congrArg _ ((congrArg _ (funext fun y => ?_)).trans (avg_const ..))
    rw [rest_moment, if_pos ⟨List.not_mem_nil, by simp [Weights.State.start], rare_of (share_one (S := thin) y).le⟩, worth_draw,
      ← avg_is u (P := (· = u)) fun _ => Iff.rfl]
    refine congrArg _ (funext fun w => ?_)
    rw [rest_test, lazy_ask_some (V := Weights.Ora.Ans thin) _ (put_same ..)]
    refine (worth_ret ..).trans (congrArg _ ?_)
    by_cases e : w = u <;> simp [Weights.State.tested, Weights.State.after, Weights.State.start, Holds, one, e, eq_comm (a := u)]
  · have : ((1 + 1) * (1 / 2 ^ 520) : ℝ) < 1 / 2 ^ 512 := by norm_num
    have := many
    show (1 + 1) * (1 / Fintype.card Drawn : ℝ) < 1 / 2 ^ 512
    linarith
end Graupel.Proof.Two.Weights.Wit
