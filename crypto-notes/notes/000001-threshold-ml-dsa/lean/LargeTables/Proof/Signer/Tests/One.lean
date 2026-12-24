import LargeTables.Proof.Signer.Plan
import MoulinTables.Proof.Tests.One

/-! # One test -/
noncomputable section
namespace LargeTables.Signer
open MoulinTables MoulinTables.Tests
open Common Classical
open MoulinCores (Chal bits)
open MoulinCores.Tests (bits_pos bits_le le_bits bits_anti tsum_mean tsum_shift between_mass scaled_term)
open scoped ENNReal
variable (F : Form) (s : Pair) (r : F.Cover) (φ : F.Face) (c : Chal) (D : F.M) (v : Moves)
variable {F s r φ c D}

theorem test_le' : bits 40.4 ≤ 1 / 2 ^ 39 := bits_le 39 (by norm_num)
/-- Lemma 5, in the form that the moment reads. -/
theorem pass_between' (ok : Fine F) (fit : Fit c) (short : ShortShift (shift c s)) (x : Pair) :
    let p := F.rate r φ c D; let θ := logRatio F.row (shift c s) x; let ε := bits 40.4
    let b := F.chance s x r φ c D * ind (¬ Far F (shift c s) x)
    b ≤ .ofReal (1 + ε) * (.ofReal p * .ofReal (Real.exp θ)) ∧
      .ofReal (1 - ε) * (.ofReal p * .ofReal (Real.exp θ)) ≤ b + .ofReal p * lackAt F (shift c s) x := by
  intro p θ ε b
  obtain ⟨one, ⟨lo, -⟩, rest⟩ := ok.verdict s x r φ c D fit short
  have p0 : 0 < p := (Real.exp_pos _).trans_le lo
  have e0 : 0 < ε := bits_pos _
  have e1 : ε ≤ 1 := test_le'.trans (by norm_num)
  have bt : F.chance s x r φ c D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top one
  have et := Real.exp_pos θ
  have whole (out : ¬ (-F.row.farEnd F.widest ≤ θ ∧ θ ≤ F.row.topEnd)) (y : ℝ≥0∞) :
      ENNReal.ofReal ((1 - ε) * (p * Real.exp θ)) ≤ y + .ofReal p * lackAt F (shift c s) x := by
    simp only [lackAt]
    rw [if_neg out, mul_add, ← ENNReal.ofReal_mul p0.le (q := Real.exp θ), ← add_assoc]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (by linarith))).trans le_add_self
  rw [← ENNReal.ofReal_mul p0.le, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  by_cases far : Far F (shift c s) x
  · refine ⟨?_, whole (fun h => not_le.2 far h.1) _⟩
    simp only [b, ind_neg (not_not.2 far), mul_zero, zero_le]
  obtain ⟨up, low, top⟩ := rest (not_lt.1 far)
  simp only [b, ind_pos far, mul_one]
  refine ⟨(ENNReal.le_ofReal_iff_toReal_le bt (by positivity)).2 (up.trans_eq (mul_comm ..)), ?_⟩
  by_cases h15 : θ ≤ F.row.level - bits 15
  · refine le_trans ?_ le_self_add
    exact ENNReal.ofReal_le_of_le_toReal ((mul_comm ..).trans_le (low h15))
  by_cases hi : θ ≤ F.row.topEnd
  · have lo' : p * Real.exp (F.row.level - bits 14) * (1 - ε) ≤ _ := top (not_le.1 h15).le hi
    have m0 : 0 ≤ Real.exp θ - Real.exp (F.row.level - bits 14) := by
      have := bits_anti (show (14 : ℝ) ≤ 15 by norm_num)
      exact sub_nonneg.2 (Real.exp_le_exp.2 (by linarith [not_le.1 h15]))
    rw [← ENNReal.ofReal_toReal bt]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right le_self_add _) _)
    rw [← ENNReal.ofReal_mul p0.le, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg e0.le (mul_nonneg p0.le m0)
    nlinarith
  · exact whole (fun h => hi h.2) _

theorem oneTest (ht : TableBounds) : OneTest := by
  intro F s r φ c D v ok fit short
  obtain ⟨hN, hM, hX, hl, -⟩ := ht F.row (shift c s) F.widest short ok.wide
  have one (x) := (ok.verdict s x r φ c D fit short).1
  obtain ⟨lo, top⟩ := (ok.verdict s 0 r φ c D fit short).2.1
  have far := (trueTest_far v one).trans_le (ok.far _ short)
  refine ⟨far, ?_⟩
  replace far := far.trans (ENNReal.ofReal_le_ofReal (show bits 166 ≤ bits 160 from
    Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)))
  have btw := pass_between' (r := r) (φ := φ) (D := D) ok fit short
  obtain ⟨t1, t2⟩ := rate_mem F.row
  have p0 : 0 < F.rate r φ c D := (Real.exp_pos _).trans_le lo
  have P1 : ENNReal.ofReal (F.rate r φ c D) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have Npos : 0 < tiltTotal F.row (shift c s) := by linarith only [(abs_le.1 hN).1, bits_le 1 (x := 52) (by norm_num)]
  have e : (255 : ℝ) = 256 - 1 := by norm_num
  rw [tsum_option, coinTest_none v P1, e]
  simp only [coinTest_some v P1]
  refine moment _ (tiltedMass F.row (shift c s) v.offset) _
    (fun z => mean F.row.table fun x => lackAt F (shift c s) x * smoothed F.row v.offset x (z - shift c s)) rfl p0 top t1 t2 (bits_pos _)
    test_le' (excess_nonneg _) hX hN ?_ ?_ (le_of_eq_of_le ?_ hl) far (e ▸ hM v.offset) (fun z => ?_) (fun z => ?_) rfl
  · simp only [tiltedMass, tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one]
    exact (ENNReal.ofReal_toReal fun h => Npos.ne' (by rw [tiltTotal, h]; rfl)).symm
  · simp only [plainMass, tsum_mean, PMF.tsum_coe, mean_const]
  · simp only [tsum_mean, ENNReal.tsum_mul_left, tsum_shift, mul_one, lack, lackAt]
  · rw [trueTest_some v one, tiltedMass, ← mean_mul, ← mean_mul]
    exact mean_mono _ fun x _ => (mul_le_mul_left (btw x).1 _).trans_eq (by ring)
  · rw [trueTest_some v one, tiltedMass, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add]
    exact mean_mono _ fun x _ => le_of_eq_of_le (by ring)
      ((mul_le_mul_left (btw x).2 (smoothed F.row v.offset x (z - shift c s))).trans_eq (by ring))

end LargeTables.Signer
