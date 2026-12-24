import MoulinTables.Proof.Moment.Line
import MoulinTables.Proof.Moment.Run.WA0
import MoulinTables.Proof.Moment.Run.WA1
import MoulinTables.Proof.Moment.Run.NA0
import MoulinTables.Proof.Moment.Run.NA1
import MoulinTables.Proof.Moment.Run.NA2
import MoulinTables.Proof.Moment.Run.NA3
import MoulinTables.Proof.Moment.Run.NA4
import MoulinTables.Proof.Moment.Run.NA5
import MoulinTables.Proof.Moment.Run.NA6
import MoulinTables.Proof.Moment.Run.WB0
import MoulinTables.Proof.Moment.Run.WB1
import MoulinTables.Proof.Moment.Run.NB0
import MoulinTables.Proof.Moment.Run.NB1
import MoulinTables.Proof.Moment.Run.NB2
import MoulinTables.Proof.Moment.Run.NB3
import MoulinTables.Proof.Moment.Run.NB4

/-! # The bound at one place, for the four tables -/
noncomputable section
namespace MoulinTables.Moment
open Common Finset Real
open MoulinCores (bits)
set_option exponentiation.threshold 1000
set_option maxRecDepth 100000

theorem placeWA (he : ExpSound) (hr : RunSound) {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf setupWA.masses setupWA.bits x)) :
    OnePlace p (8 / 3) (2.6 * (1081073793 / 32768) ^ 2) (1081073793 / 32768) (1.231 / 2 ^ 83) :=
  onePlace_of_runs he hr hp (good_append goodWA0 goodWA1) (t := -312256) (K := 43547 * 10 ^ 40) (m₁ := 19) (last := 13) (D := 0.006) (ρ := 0.011) (r := 4.0418)
    (by decide +kernel) (by norm_num [setupWA, Setup.a₁, Setup.a₂, Setup.c]) (by norm_num [setupWA, Setup.a₂, sum_range_succ, Nat.factorial])
    (fun y hy => by norm_num [setupWA, Setup.a₂, Setup.c] at hy ⊢; nlinarith [mul_self_nonneg y, mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy)])
    (fun n a b => by
      have a : (1 : ℝ) ≤ n := by exact_mod_cast a
      have b : (n : ℝ) ≤ 196 := by exact_mod_cast b
      simp only [setupWA, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      push_cast
      by_contra h
      simp only [not_or, not_and, not_le] at h
      linarith [h (by linarith)])
theorem placeNA (he : ExpSound) (hr : RunSound) {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf setupNA.masses setupNA.bits x)) :
    OnePlace p (8) (1.7 * (360357931 / 65536) ^ 2) (360357931 / 65536) (1 / 2 ^ 81) :=
  onePlace_of_runs he hr hp (good_append (good_append (good_append (good_append (good_append (good_append goodNA0 goodNA1) goodNA2) goodNA3) goodNA4) goodNA5) goodNA6) (t := -606912) (K := 53047 * 10 ^ 39) (m₁ := 37) (last := 26) (D := 0.03565) (ρ := 0.0005) (r := 3.2682)
    (by decide +kernel) (by norm_num [setupNA, Setup.a₁, Setup.a₂, Setup.c]) (by norm_num [setupNA, Setup.a₂, sum_range_succ, Nat.factorial])
    (fun y hy => by norm_num [setupNA, Setup.a₂, Setup.c] at hy ⊢; nlinarith [mul_self_nonneg y, mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy)])
    (fun n a b => by
      have a : (1 : ℝ) ≤ n := by exact_mod_cast a
      have b : (n : ℝ) ≤ 196 := by exact_mod_cast b
      simp only [setupNA, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      push_cast
      by_contra h
      simp only [not_or, not_and, not_le] at h
      linarith [h.2.2.2 (by linarith [h.2.2.1 (by linarith [h.2.1 (by linarith [h.1 (by linarith)])])])])
theorem placeWB (he : ExpSound) (hr : RunSound) {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf setupWB.masses setupWB.bits x)) :
    OnePlace p (6.8 / 3) (3.1 * (276553761 / 8192) ^ 2) (276553761 / 8192) (1.231 / 2 ^ 83) :=
  onePlace_of_runs he hr hp (good_append goodWB0 goodWB1) (t := -279488) (K := 36160 * 10 ^ 40) (m₁ := 17) (last := 12) (D := 0.006) (ρ := 0.023) (r := 4.4133)
    (by decide +kernel) (by norm_num [setupWB, Setup.a₁, Setup.a₂, Setup.c]) (by norm_num [setupWB, Setup.a₂, sum_range_succ, Nat.factorial])
    (fun y hy => by norm_num [setupWB, Setup.a₂, Setup.c] at hy ⊢; nlinarith [mul_self_nonneg y, mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy)])
    (fun n a b => by
      have a : (1 : ℝ) ≤ n := by exact_mod_cast a
      have b : (n : ℝ) ≤ 196 := by exact_mod_cast b
      simp only [setupWB, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      push_cast
      by_contra h
      simp only [not_or, not_and, not_le] at h
      linarith [h (by linarith)])
theorem placeNB (he : ExpSound) (hr : RunSound) {p : PMF ℤ} (hp : ∀ x, p x = .ofReal (massOf setupNB.masses setupNB.bits x)) :
    OnePlace p (6.8) (1.72 * (92184587 / 16384) ^ 2) (92184587 / 16384) (1 / 2 ^ 81) :=
  onePlace_of_runs he hr hp (good_append (good_append (good_append (good_append goodNB0 goodNB1) goodNB2) goodNB3) goodNB4) (t := -557760) (K := 49667 * 10 ^ 39) (m₁ := 34) (last := 24) (D := 0.03484) (ρ := 0.0008) (r := 3.2874)
    (by decide +kernel) (by norm_num [setupNB, Setup.a₁, Setup.a₂, Setup.c]) (by norm_num [setupNB, Setup.a₂, sum_range_succ, Nat.factorial])
    (fun y hy => by norm_num [setupNB, Setup.a₂, Setup.c] at hy ⊢; nlinarith [mul_self_nonneg y, mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy)])
    (fun n a b => by
      have a : (1 : ℝ) ≤ n := by exact_mod_cast a
      have b : (n : ℝ) ≤ 196 := by exact_mod_cast b
      simp only [setupNB, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      push_cast
      by_contra h
      simp only [not_or, not_and, not_le] at h
      linarith [h.2 (by linarith [h.1 (by linarith)])])

theorem OnePlace.mono {p : PMF ℤ} {v V Δ b v' V' Δ' b' : ℝ} (h : OnePlace p v V Δ b) (e : v' = v ∧ V' = V ∧ Δ' = Δ) (hb : b ≤ b') : OnePlace p v' V' Δ' b' := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact fun n o hn => (h n o hn).trans (ENNReal.ofReal_le_ofReal (by gcongr))
theorem le_bits_wide : 1.231 / 2 ^ 83 ≤ bits 82.7 := by
  have e : bits 82.7 ^ 10 = 1 / 2 ^ 827 := by
    rw [bits, ← rpow_natCast, ← rpow_mul (by norm_num), show -82.7 * ((10 : ℕ) : ℝ) = -(827 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast, one_div]
  exact le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (rpow_pos_of_pos two_pos _).le (by rw [e]; norm_num)
theorem le_bits_narrow : 1 / 2 ^ 81 ≤ bits 81 := by
  rw [bits, show (-81 : ℝ) = -(81 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast, one_div]

theorem places (he : ExpSound) (hr : RunSound) (hm : Masses) : Places := fun r => by
  obtain ⟨w, n⟩ := forall_and.1 (hm r)
  cases r
  iterate 3 exact ⟨(placeWA he hr w).mono (by norm_num [Row.v₁, Row.v₂, Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]) le_bits_wide,
    (placeNA he hr n).mono (by norm_num [Row.v₂, Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]) le_bits_narrow⟩
  exact ⟨(placeWB he hr w).mono (by norm_num [Row.v₁, Row.v₂, Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]) le_bits_wide,
    (placeNB he hr n).mono (by norm_num [Row.v₂, Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]) le_bits_narrow⟩

end MoulinTables.Moment
