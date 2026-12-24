import Glaze.Game.Statement.Closed
import Glaze.Game.All.Main
import Glaze.Game.Heavy.Main
import Glaze.Game.Witness.Specified
/-! # The bound with all choices made -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem written_specified {ρ : Row} (h : ρ ∈ rows) (L) {Qa Qs q qM : ℕ} (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64)
    (cap : (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 180) :
    ∃ r, 1 ≤ r ∧ r ≤ 1.55 ∧ (ρ.written L).Specified { Numbers.proved Qa Qs q qM with R := r } := by
  obtain ⟨x, m, le⟩ : ∃ x, (ρ, x) ∈ rows.zip rates ∧ x ≤ 1.55 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < rates.length := hi
    refine ⟨rates[i], List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi'⟩, List.getElem_zip⟩, ?_⟩
    have : ∀ x ∈ rates, x ≤ 1.55 := by simp only [rates, List.forall_mem_cons]; norm_num
    exact this _ (List.getElem_mem _)
  obtain ⟨r, hr, sound⟩ := rateDealer _ m L
  have one := Witness.one_le_rate sound
  refine ⟨r, one, hr.trans le, Heavy.specifies ρ h _ _ _ _ le_rfl sound ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, a, s, ?_, ?_, ?_, one⟩ le_rfl⟩
  · show 57000 ≤ 2 ^ 16 - 2; norm_num
  · show 2 ^ 16 - 2 ≤ 2 ^ 16; norm_num
  · simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls] at cap ⊢; omega
theorem inPrint_rate (n : Numbers) {r : ℝ} (h : r ≤ n.R) (Qr : ℕ) (x : ℝ) : Numbers.inPrint { n with R := r } Qr x ≤ n.inPrint Qr x :=
  add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (le_max_of_le_left (by positivity))) _
theorem inPrint_nonneg (n : Numbers) (h : 0 ≤ n.R) (Qr : ℕ) (x : ℝ) : 0 ≤ n.inPrint Qr x :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_of_le_left (by positivity)))
theorem seedLoss_rate (n : Numbers) {r : ℝ} (one : 1 ≤ r) (h : r ≤ n.R) (d N : ℕ) : seedLoss { n with R := r } d N ≤ seedLoss n d N := by
  have : 1 / r ≤ 1 := (div_le_one (by linarith)).2 one
  unfold seedLoss
  exact add_le_add (by gcongr) (pow_le_pow_left₀ (by linarith) (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) h) _) _)

theorem closed : Closed := by
  intro ρ h L Qa Qs q qM a s cap C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := written_specified h L a s cap
  refine ⟨(Whole.printed _ C _ Qr U j A sp sub cnt cap).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _), fun o k =>
    Law.calls_mono ((Whole.unforgeable _ C _ Qr U j A sp sub cnt).2 o k) ?_⟩
  simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem closedContinuous : ClosedContinuous := by
  intro ρ h L Qa Qs q qM a s cap lt C Qr U j A sub cnt
  obtain ⟨r, -, le, sp⟩ := written_specified h L a s cap
  exact (Whole.printedContinuous _ C _ Qr U j A sp sub cnt cap lt).trans (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem closedAll : ClosedAll := by
  intro ρ h L Qa Qs q qM a s cap P oneKey d C R Qr Φ r U j A m q' meets sub hB hA
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have e : (2 : ℝ) ^ (-44.25 : ℝ) ≤ 2⁻¹ ^ 42 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine (All.Main.secure _ P _ oneKey d C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity) e meets sub hB hA
    cap).1.trans (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) ?_))
  exact Fixed.redrawn_mono _ _ _ (inPrint_nonneg _ (zero_le_one.trans one) _ _) (inPrint_rate (.proved Qa Qs q qM) le Qr _)
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness in
theorem closedPrinted : ClosedPrinted := by
  intro ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA B
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  refine ⟨(All.Main.printed _ P oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp meets sub hB hA cap).trans
    (OnWire.total_mono (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _) (add_le_add_right ?_ _))), fun o k =>
    Law.calls_mono ((All.Main.secure _ P _ oneKey 256 C R { Numbers.proved Qa Qs q qM with R := x } Qr Φ r U j A m q' sp (by positivity)
      (by norm_num) meets sub hB hA cap).2 o k) ?_⟩
  · rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
  · simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

end Glaze.Game
