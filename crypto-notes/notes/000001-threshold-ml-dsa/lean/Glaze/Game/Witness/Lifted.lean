import Glaze.Game.Proof.Lifted.Join
import Glaze.Game.Witness.Untested
import Glaze.Game.Argument.Main
import Glaze.Game.Rate.Main
import Glaze.Game.Figures.Main
/-! # Glaze: the controls on scores and on single use, in the game with pool and argument -/
namespace Glaze.Game.Untested
open Common Common.Threshold Finset Untested.Proof

theorem allKept₃ : AllKept₃ := Lift.allKept₃
theorem forged₃ : Forged₃ := Lift.forged₃_of honestChecks relays keyShown reuseFinds steersOften
theorem cheap₃ : Cheap₃ := Lift.cheap₃
set_option exponentiation.threshold 700 in
theorem closedNeeds : ClosedNeeds := by
  intro ρ row L S size ls n
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem row
  obtain ⟨r, small, sound⟩ := rateDealer (rows[i], rates[i]'hi) (List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi⟩, List.getElem_zip⟩) L
  have two : r ≤ 2 := small.trans ((show ∀ x ∈ rates, x ≤ 2 by simp [rates]; norm_num) _ (List.getElem_mem _))
  have rate : r / 2 ^ 699 ≤ 2⁻¹ ^ 59 := (div_le_div_of_nonneg_right two (by positivity)).trans (by norm_num)
  have probe (m) (hm : m ≤ 2 ^ 47) : ∃ (P : Probe (rows[i].written L)) (U : PieceSet rows[i]), P.S = S ∧ P.C ⊆ U.1 ∧ P.ids.length = m ∧ P.Fits n.Qa n.Qs ∧
      2 ^ 26 * P.ids.length + 7 ≤ n.q ∧ 17 * P.ids.length + 1 ≤ n.qM := by
    obtain ⟨P, e, len, fits⟩ := playable (rows[i].written L) row S size ls m (by omega)
    exact ⟨P, ⟨P.C, (card_erase_of_mem fits.2.2.1).trans (congrArg (· - 1) fits.1)⟩, e, subset_rfl, len, fits, by change _ ≤ 2 ^ 74; omega, by change _ ≤ 2 ^ 52; omega⟩
  have total : n.total = 2 ^ 74 + 2 ^ 23 * (2 ^ 52 + 1) + 2 ^ 17 * 2 ^ 72 := rfl
  refine ⟨by rw [total]; norm_num, fun x x0 => ?_, ?_, ?_⟩
  · have low {a : ℝ} {k : ℕ} (h : k ≤ a) : (2 : ℝ) ^ k ≤ 2 ^ a := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h
    have root : (2 : ℝ) ^ (0.47 : ℝ) ≤ 1.415 := by
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show (0.47 : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have a : (n.total : ℝ) / 2 ^ (191.8 : ℝ) ≤ 2⁻¹ ^ 100 :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (low (k := 191) (by norm_num))).trans (by rw [total]; norm_num)
    have b : ((2 ^ 64 : ℕ) : ℝ) / 2 ^ (130.7 : ℝ) ≤ 2⁻¹ ^ 66 :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (low (k := 130) (by norm_num))).trans (by norm_num)
    have c : max ((2⁻¹ : ℝ) ^ 192) (x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513) ≤ x + 2⁻¹ ^ 100 := by
      refine max_le (le_add_of_nonneg_of_le x0 (by norm_num)) ?_
      rw [add_assoc, total]
      exact add_le_add le_rfl (by norm_num [n, Numbers.proved])
    have e := mul_le_mul (mul_le_mul_of_nonneg_right root (show (0 : ℝ) ≤ 1.55 by norm_num)) c (le_max_of_le_left (by positivity)) (by norm_num)
    have f : (n.Qa : ℝ) / 2 ^ 162 ≤ 2⁻¹ ^ 90 := by norm_num [n, Numbers.proved]
    have R : n.R = 1.55 := rfl
    rw [Numbers.inPrint, R]
    linarith [show (2⁻¹ : ℝ) ^ 100 + 2⁻¹ ^ 66 + 2⁻¹ ^ 90 + 1.415 * 1.55 * 2⁻¹ ^ 100 ≤ 2⁻¹ ^ 65 by norm_num]
  · obtain ⟨P, U, e, sub, len, fits, q, qM⟩ := probe _ le_rfl
    refine ⟨P, U, e, sub, fun M' ne κ drop => ⟨(cheap₃ κ _ P 0 M' n row q qM).1, le_trans ?_
      ((forged₃ κ _ n (2 ^ 64) P M' r ne row fits (by omega) specNearHaar sound).1 drop le_rfl len.ge)⟩⟩
    linarith [show (2⁻¹ : ℝ) ^ 58 = 2 * 2⁻¹ ^ 59 by norm_num]
  · obtain ⟨P, U, e, sub, len, fits, q, qM⟩ := probe 1 (by norm_num)
    refine ⟨P, U, e, sub, fun M' ne => ⟨(cheap₃ _ _ P _ M' n row q qM).2, le_trans ?_
      ((forged₃ _ _ n (2 ^ 64) P M' r ne row fits (by omega) specNearHaar sound).2 rfl len)⟩⟩
    linarith [show (2⁻¹ : ℝ) ^ 26 + 2⁻¹ ^ 59 ≤ 2⁻¹ ^ 25 by norm_num]

end Glaze.Game.Untested
