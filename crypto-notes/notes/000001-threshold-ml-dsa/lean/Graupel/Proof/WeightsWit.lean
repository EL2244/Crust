import Graupel.Proof.HideRun
import Graupel.Proof.WeightsNum
import Graupel.Proof.WeightsTop
import Graupel.Proof.WeightsWitSpec
open Common.Hop Graupel.Reshare Graupel.Reshare.Range
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Weights.Wit
open Classical Function Common Graupel.Proof.Hops.Tool
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Hide (Ends worth_sure worth_ret worth_draw worth_new still_new two_pow_le avg_is chance_alike reading)
open scoped ENNReal
variable {S : Setup}

theorem chance_fin {α : Type} (p : PMF α) (E : α → Prop) : Range.chance p E ≠ ⊤ := by
  rw [Range.chance_eq]; exact ((mean_le p fun _ _ => ind_le_one _).trans_lt ENNReal.one_lt_top).ne
theorem rare_of {A : Set S.Value} (h : share A ≤ S.eps) : Rare S fun _ => A := fun _ =>
  (ENNReal.ofReal_toReal (chance_fin _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)
theorem share_card (A : Finset S.Value) : share (A : Set S.Value) = A.card / Fintype.card S.Value := by
  have : Range.chance (unif S.Value) (· ∈ (A : Set S.Value)) = A.card / Fintype.card S.Value := by
    simpa [Range.chance] using PMF.toOuterMeasure_uniformOfFintype_apply (A : Set S.Value)
  rw [share, this]; simp
theorem share_one (y : S.Value) : share ({y} : Set S.Value) = 1 / Fintype.card S.Value := by
  simpa using share_card ({y} : Finset S.Value)
theorem holds_one (d u : Dig) : Holds d 0 u (d, one (some u)) := ⟨rfl, rfl⟩
theorem test_new {x : Cell} {T : Tab (Ora.Ans S)} (h : T (.inr x) = none) {A : Set S.Value} {f : S.Value → Bool}
    (e : ∀ y, f y = decide (y ∈ A)) :
    lazy (Ora.law S) (.ask (.inr x) fun y => .ret (f y)) T true = Range.chance (unif S.Value) (· ∈ A) := by
  rw [worth_new _ h, Range.chance_eq]
  exact congrArg _ (funext fun y => (worth_ret ..).trans (by by_cases m : y ∈ A <;> simp [e, m, indB, ind]))
theorem met_held : Met := fun S d A cap h => by
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [chance_game, met, rest_moment, if_pos ⟨List.not_mem_nil, cap, rare_of h⟩, worth_draw]
  refine congrArg _ ((congrArg _ (funext fun u => ?_)).trans (avg_const ..))
  rw [rest_test]
  exact test_new rfl fun y => by simp [State.tested, State.after, State.start, holds_one]
theorem many : (1 : ℝ) / Fintype.card Drawn ≤ 1 / 2 ^ 520 := by
  have : 2 ^ 520 ≤ Fintype.card Drawn := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    exact two_pow_le (by norm_num) (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this)
theorem eps_ge : 1 / 2 ^ 234 ≤ eps := by
  have : (2 : ℝ) ^ (-(234 : ℕ) : ℝ) ≤ 2 ^ (-233.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at this
  have p : (0 : ℝ) < 2 ^ (-233.5 : ℝ) := by positivity
  rw [eps]; linarith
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
theorem reach_held : Reach := fun S d d' A z cap small h => by
  have big : ¬ Rare S fun _ => Set.univ := fun r => by
    have := r (d, one none)
    simp only [Range.chance, Set.mem_univ, Set.ofPred_true, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe] at this
    exact absurd (ENNReal.one_le_ofReal.1 this) (not_le.2 small)
  rw [chance_game, reach, rest_moment, if_neg fun o => big o.2.2, rest_moment,
    if_pos ⟨List.not_mem_nil, by simp [State.start, cap], rare_of h⟩, worth_draw]
  refine congrArg _ ((congrArg _ (funext fun u => ?_)).trans (avg_const ..))
  rw [rest_moment, if_neg fun o => o.1 List.mem_cons_self, rest_moment,
    if_neg fun o => by simpa [State.after, State.start, cap] using o.2.1, rest_ora, worth_new _ rfl]
  refine (congrArg _ (funext fun v => ?_)).trans (avg_const ..)
  rw [rest_ora, ← test_new (S := S) (x := (d, one (some u))) (T := fun _ => none) (f := fun y => decide (y ∈ A)) rfl fun _ => rfl,
    worth_new _ (still_new _ (by simp) rfl), worth_new _ rfl]
  refine congrArg _ (funext fun y => ?_)
  rw [rest_test, lazy_ask_some (V := Ora.Ans S) _ (put_same ..)]
  exact congrArg (fun b => PMF.pure b true) (by simp [State.tested, State.after, State.start, holds_one])
theorem earlier_held : Earlier := fun d d' ne => by
  rw [chance_game, earlier, rest_moment, if_pos ⟨List.not_mem_nil, by simp [State.start], fun _ => by simp [Range.chance]⟩,
    worth_draw, ← share_one (S := text) 0, share]
  refine congrArg _ ((congrArg _ (funext fun u => ?_)).trans (avg_const ..))
  rw [rest_test, worth_new _ rfl]
  refine (congrArg _ (funext fun y => ?_)).trans (avg_const ..)
  rw [rest_moment, if_pos ⟨by simpa [State.tested, State.after, State.start] using ne.symm,
    by simp [State.tested, State.after, State.start], rare_of ((share_one (S := text) y).trans_le one_rare)⟩, worth_draw]
  refine (congrArg _ (funext fun u' => ?_)).trans (avg_const ..)
  rw [rest_test]
  refine (test_new (A := {y}) (still_new _ (by simp [ne.symm]) rfl) fun w => ?_).trans
    ((ENNReal.toReal_eq_toReal_iff' (chance_fin _ _) (chance_fin _ _)).1
      ((share_one (S := text) y).trans (share_one (S := text) 0).symm))
  simp [State.tested, State.after, State.start, holds_one]
theorem guess_held : Guess := fun d u => by
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩
  · rw [chance_game, guess, rest_ora, worth_new _ rfl, ← ENNReal.toReal_ofReal mass_pos.le, mass_eq]
    refine congrArg _ ((congrArg _ (funext fun y => ?_)).trans (avg_const ..))
    rw [rest_moment, if_pos ⟨List.not_mem_nil, by simp [State.start], rare_of (share_one (S := thin) y).le⟩, worth_draw,
      ← avg_is u (P := (· = u)) fun _ => Iff.rfl]
    refine congrArg _ (funext fun w => ?_)
    rw [rest_test, lazy_ask_some (V := Ora.Ans thin) _ (put_same ..)]
    refine (worth_ret ..).trans (congrArg _ ?_)
    by_cases e : w = u <;> simp [State.tested, State.after, State.start, Holds, one, e, eq_comm (a := u)]
  · have : ((1 + 1) * (1 / 2 ^ 520) : ℝ) < 1 / 2 ^ 512 := by norm_num
    have := many
    show (1 + 1) * (1 / Fintype.card Drawn : ℝ) < 1 / 2 ^ 512
    linarith
end Graupel.Proof.Weights.Wit
