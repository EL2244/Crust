import Nunatak.Band.Proof.SignerStopFlat
import Nunatak.Band.Proof.SignerRates
/-! # The rates of a signer's stopped run

In the coordinates of the rates (the high bits, the other signer's offset, the sent value, and `(ψ, ψ')`), the nonce's
coarse cell splits in two for a value of `ψ_i` that puts the window's value within `8(L - 1)` of the window's end, and a
coefficient of the commitment is opened whole for a value of `ψ'_k` within `16(L' - 1)` of the end; so each happens for at
most `2^18 - 1`, or `2^17 - 1`, values, given the rest. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- **A lift passes the window's end with a margin m for at most m values.** -/
theorem countLift (a : ℤ) (c : Fq) (m : ℕ) (hm : m ≤ q) (P : Fq → Prop) [DecidablePred P]
    (hP : ∀ y, P y → ¬ (liftW a (y + c) + m < a + q)) : #(univ.filter P) ≤ m := by
  refine (card_shift_le (c - (a : Fq)) P (Ico (q - m) q) fun y hy' => ?_).trans ?_
  · have hy := hP y hy'
    have e : y + c - (a : Fq) = y + (c - (a : Fq)) := by ring
    have hq := ZMod.val_lt (y + (c - (a : Fq)))
    simp only [liftW, e] at hy
    exact mem_Ico.2 ⟨by omega, hq⟩
  · rw [Nat.card_Ico]; omega

/-! ## The modulus of one interval or two -/

theorem hat_span_le (a : ℤ) {w : ℕ} (hw : w ≤ q) {x : Fq} (hx : x ≠ 0) :
    ‖hat (span a w) x‖ ≤ 1 / Real.sin (ang x.valMinAbs.natAbs) := by
  have h := norm_hat_span a hw x
  have hs := sin_ang_pos hx
  rw [le_div_iff₀ hs, h]
  exact Real.abs_sin_le_one _

/-- Without a split, the nonce's values over the cell are one interval. -/
theorem twoShape_of_le {z : ℕ × ℕ × ℤ} (h : z.1 ≤ z.2.1) : twoShape z = span 0 z.1 := by
  unfold twoShape span
  refine image_congr fun j hj => ?_
  have := mem_range.1 (mem_coe.1 hj)
  simp only [offZ, if_pos (show j < z.2.1 by omega), add_zero, zero_add]

/-- The sum of characters over one interval or two is the sum of two sums over intervals. -/
theorem hat_twoShape {z : ℕ × ℕ × ℤ} (hL : z.1 ≤ 32768) (hs : z.2.2 = -1047552 ∨ z.2.2 = -1047553) (x : Fq) :
    hat (twoShape z) x = hat (span 0 (min z.2.1 z.1)) x + hat (span (min z.2.1 z.1 + z.2.2) (z.1 - min z.2.1 z.1)) x := by
  have hq : 32768 ≤ q := by norm_num [q]
  unfold hat twoShape
  rw [sum_image (offZ_injOn hL hs)]
  set m := min z.2.1 z.1 with hm
  have hmL : m ≤ z.1 := min_le_right _ _
  rw [← sum_range_add_sum_Ico _ hmL]
  congr 1
  · unfold span
    rw [sum_image (span_injOn 0 (by omega))]
    refine sum_congr rfl fun j hj => ?_
    have h1 := mem_range.1 hj
    have h2 : m ≤ z.2.1 := min_le_left _ _
    simp only [offZ, if_pos (show j < z.2.1 by omega), add_zero, zero_add]
  · unfold span
    rw [sum_image (span_injOn _ (by omega)), sum_Ico_eq_sum_range]
    refine sum_congr rfl fun j hj => ?_
    have h1 := mem_range.1 hj
    have h3 : m = z.2.1 ∨ m = z.1 := by rw [hm]; exact min_choice _ _
    have h4 : ¬ (m + j < z.2.1) := by omega
    simp only [offZ]
    rw [if_neg h4]
    push_cast
    ring_nf

/-- **The mean character of one interval or two is at most the envelope of two windows.** -/
theorem norm_twoShape_le {z : ℕ × ℕ × ℤ} (hL0 : 31744 ≤ z.1) (hL : z.1 ≤ 32768)
    (hs : z.2.2 = -1047552 ∨ z.2.2 = -1047553) (x : Fq) : ‖meanChar (twoShape z) x‖ ≤ Env.twoWin 31744 x := by
  unfold Env.twoWin
  split_ifs with hx
  · exact norm_meanChar_le _ _
  refine le_min (norm_meanChar_le _ _) ?_
  have hq : 32768 ≤ q := by norm_num [q]
  have sp := sin_ang_pos hx
  have e : Real.sin (Real.pi * x.valMinAbs.natAbs / q) = Real.sin (ang x.valMinAbs.natAbs) := by
    unfold ang; norm_num [q]
  rw [e, meanChar, card_twoShape hL hs, norm_div, Complex.norm_natCast, hat_twoShape hL hs]
  have h1 := hat_span_le 0 (w := min z.2.1 z.1) (by omega) hx
  have h2 := hat_span_le (min z.2.1 z.1 + z.2.2) (w := z.1 - min z.2.1 z.1) (by omega) hx
  have hL' : (31744 : ℝ) ≤ z.1 := by exact_mod_cast hL0
  calc ‖hat (span 0 (min z.2.1 z.1)) x + hat (span (min z.2.1 z.1 + z.2.2) (z.1 - min z.2.1 z.1)) x‖ / (z.1 : ℝ)
      ≤ (1 / Real.sin (ang x.valMinAbs.natAbs) + 1 / Real.sin (ang x.valMinAbs.natAbs)) / (z.1 : ℝ) :=
        div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ ≤ 2 / (31744 * Real.sin (ang x.valMinAbs.natAbs)) := by
        set S := Real.sin (ang x.valMinAbs.natAbs) with hS
        have hz : (0 : ℝ) < z.1 := by linarith
        have e2 : (1 / S + 1 / S) / (z.1 : ℝ) = 2 / (S * z.1) := by field_simp; ring
        rw [e2]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

section Coord
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-- The base of a sent value's coarse cell on `ψ` and on `ψ'`, with its residue. -/
def bZ (v : Fq) : ℕ := v.val - 8 * (v.val % 2 ^ 18 / 8)
def bR (v : Fq) : ℕ := v.val - 16 * (v.val % 2 ^ 17 / 16)

/-- The window's value at the base of the cell, given the coordinates and a value of `ψ_i`. -/
def n0A (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : ℤ :=
  liftW (aZ n i) (y + (((bZ (a.2.2.1 i) : ℕ) : Fq) - a.2.2.1 i - 8 * scale (chalA H mu a) (modq s.1) i))
/-- The lengths, split and shift of the nonce, given the coordinates and a value of `ψ_i`. -/
def zZA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : ℕ × ℕ × ℤ :=
  (winZ0 (bZ (a.2.2.1 i)), splitZ (aZ n i) (n0A H mu s n a i y) (winZ0 (bZ (a.2.2.1 i))),
    shiftZ (n0A H mu s n a i y + (n.g i).val - dZ n i))
/-- The cell of the commitment crosses the end of its window, given the coordinates and a value of `ψ'_k`. -/
def CrossA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : Prop :=
  aR A n k + q ≤ liftW (aR A n k) (y + (((bR (a.2.2.2 k) : ℕ) : Fq) - a.2.2.2 k + 16 * scale (chalA H mu a) (modq s.2) k)) +
    16 * ((winR0 (bR (a.2.2.2 k)) : ℤ) - 1)

variable (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

theorem zZs_kappa (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    zZs H mu A s n ω i = zZA H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) := by
  have hb : baseZs H mu A s n ω i = bZ ((kappa H mu A s n ω).1.2.2.1 i) := rfl
  have hn : n0Z H mu A s n ω i = n0A H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) := by
    unfold n0Z n0A nZ
    rw [hb]
    refine congrArg (liftW (aZ n i)) ?_
    simp only [tZ, kappa, chalA, sChal]; ring
  unfold zZs zZA
  rw [hn, hb]

theorem cross_kappa (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    CrossS H mu A s n ω k ↔ CrossA H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) := by
  have hb : baseR0 H mu A s n ω k = bR ((kappa H mu A s n ω).1.2.2.2 k) := rfl
  unfold CrossS CrossA nR
  rw [hb]
  have e : (((bR ((kappa H mu A s n ω).1.2.2.2 k) : ℕ) : Fq) - tR H mu A s n ω k +
      16 * scale (sChal H mu A s n ω) (modq s.2) k) = (kappa H mu A s n ω).2.2 k +
      (((bR ((kappa H mu A s n ω).1.2.2.2 k) : ℕ) : Fq) - (kappa H mu A s n ω).1.2.2.2 k +
        16 * scale (chalA H mu (kappa H mu A s n ω).1) (modq s.2) k) := by
    simp only [tR, kappa, chalA, sChal]; ring
  rw [e]

omit hJ hs in
theorem countCross (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) :
    #(univ.filter fun y => CrossA H mu A s n a k y) ≤ 131071 := by
  have hW := winR0_le (bR (a.2.2.2 k))
  have hW1 : 1 ≤ winR0 (bR (a.2.2.2 k)) := by
    unfold winR0 bR; have := ZMod.val_lt (a.2.2.2 k); simp only [q] at *; omega
  refine (countLift (aR A n k) (((bR (a.2.2.2 k) : ℕ) : Fq) - a.2.2.2 k + 16 * scale (chalA H mu a) (modq s.2) k)
    (16 * (winR0 (bR (a.2.2.2 k)) - 1)) (by simp only [q]; omega) _ fun y hy => ?_).trans (by omega)
  unfold CrossA at hy
  push_cast [Nat.cast_sub hW1] at hy ⊢
  linarith

omit hJ hs in
theorem countSplit (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) :
    #(univ.filter fun y => (zZA H mu s n a i y).2.1 < (zZA H mu s n a i y).1) ≤ 262143 := by
  have hW := winZ0_le (bZ (a.2.2.1 i))
  have hW1 : 1 ≤ winZ0 (bZ (a.2.2.1 i)) := by
    unfold winZ0 bZ; have := ZMod.val_lt (a.2.2.1 i); simp only [q] at *; omega
  refine (countLift (aZ n i) (((bZ (a.2.2.1 i) : ℕ) : Fq) - a.2.2.1 i - 8 * scale (chalA H mu a) (modq s.1) i)
    (8 * (winZ0 (bZ (a.2.2.1 i)) - 1)) (by simp only [q]; omega) _ fun y hy => ?_).trans (by omega)
  simp only [zZA] at hy
  have h := (lt_splitZ_iff (a := aZ n i) (N := n0A H mu s n a i y)
    (L := winZ0 (bZ (a.2.2.1 i))) (h := winZ0 (bZ (a.2.2.1 i)) - 1) (by omega)).not
  have hs' : ¬ (winZ0 (bZ (a.2.2.1 i)) - 1 < splitZ (aZ n i) (n0A H mu s n a i y) (winZ0 (bZ (a.2.2.1 i)))) := by
    have := splitZ_le (aZ n i) (n0A H mu s n a i y) (winZ0 (bZ (a.2.2.1 i)))
    omega
  have h2 := h.1 hs'
  unfold n0A at h2
  push_cast [Nat.cast_sub hW1] at h2 ⊢
  linarith


omit hJ hs in
theorem winZ0_bZ (v : Fq) : 31744 ≤ winZ0 (bZ v) ∧ winZ0 (bZ v) = lZ0 v := by
  have := ZMod.val_lt v
  refine ⟨?_, ?_⟩
  · unfold winZ0 bZ; simp only [q] at *; omega
  · unfold lZ0 bZ; congr 1; omega

omit hJ hs in
theorem winR0_bR (v : Fq) : winR0 (bR v) = lR0 v := by
  unfold lR0 bR; congr 1; omega

/-- The type of a coefficient of the commitment, given the coordinates. -/
def tyS (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : Fin 2 :=
  if CrossA H mu A s n a k y then 1 else 0

theorem typeS_kappa (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    typeS H mu A s n ω k = tyS H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) := by
  unfold typeS tyS
  by_cases hc : CrossS H mu A s n ω k
  · rw [if_pos hc, if_pos ((cross_kappa H mu A s n hJ hs ω k).1 hc)]
  · rw [if_neg hc, if_neg fun h => hc ((cross_kappa H mu A s n hJ hs ω k).2 h)]

/-- The bounds on the moduli, given the coordinates. -/
def gZs (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y x : Fq) : ℝ :=
  if (zZA H mu s n a i y).2.1 < (zZA H mu s n a i y).1 then Env.twoWin 31744 x else dir (lZ0 (a.2.2.1 i)) x
def gRs (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y x : Fq) : ℝ :=
  if CrossA H mu A s n a k y then 1 else dir (lR0 (a.2.2.2 k)) x

omit hJ hs in
theorem norm_twoShapeA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y x : Fq) :
    ‖meanChar (twoShape (zZA H mu s n a i y)) x‖ ≤ gZs H mu s n a i y x := by
  obtain ⟨l0, l1⟩ := winZ0_bZ (a.2.2.1 i)
  unfold gZs
  split_ifs with h
  · exact norm_twoShape_le l0 (winZ0_le _) (shiftZ_cases _) x
  · rw [twoShape_of_le (not_lt.1 h)]
    have e : (zZA H mu s n a i y).1 = lZ0 (a.2.2.1 i) := by simp only [zZA]; exact l1
    rw [e, norm_meanChar_span (lZ0_le _)]

theorem normYs_le (ω : Draw n × Offsets) (i : Fin (5 * 256)) (x : Fq) :
    ‖meanChar ((stoppedRun H mu A s n).Y ω i) x‖ ≤
      gZs H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) x := by
  rw [stopY_eq, zZs_kappa H mu A s n hJ hs]
  exact norm_twoShapeA H mu s n _ _ _ _

theorem normWs_le (ω : Draw n × Offsets) (k : Fin (6 * 256)) (x : Fq) :
    ‖meanChar ((stoppedRun H mu A s n).W ω k) x‖ ≤
      gRs H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) x := by
  rw [stopW_eq]
  unfold gRs
  by_cases hc : CrossS H mu A s n ω k
  · rw [if_pos ((cross_kappa H mu A s n hJ hs ω k).1 hc)]
    exact norm_meanChar_le _ _
  · rw [if_neg fun h => hc ((cross_kappa H mu A s n hJ hs ω k).2 h)]
    have t : typeS H mu A s n ω k = 0 := by unfold typeS; rw [if_neg hc]
    rw [t, if_pos rfl, ((baseRs_of ω k).1 hc).1]
    have e : winR0 (baseR0 H mu A s n ω k) = lR0 ((kappa H mu A s n ω).1.2.2.2 k) := winR0_bR _
    rw [e, norm_meanChar_span (lR0_le _)]


end Coord

theorem ite_aux2 (b c d t N Q : ℝ) (hb : b ≤ N) (hb0 : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d) (hbc : b + c = Q)
    (hc0 : 0 ≤ c) : b * t + c * d ≤ d * Q + N * t := by
  nlinarith [mul_le_mul_of_nonneg_right hb ht, mul_nonneg hb0 hd]

theorem expect_ite_le' (B : Fq → Prop) [DecidablePred B] (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) (N : ℕ)
    (hB : #(univ.filter B) ≤ N) : 𝔼 y : Fq, (if B y then t else d) ≤ d + N / q * t := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset Fq)) B
  rw [card_univ, ZMod.card] at hc
  have hB' : (#(univ.filter B) : ℝ) ≤ N := by exact_mod_cast hB
  have hc' : (#(univ.filter B) : ℝ) + #(univ.filter fun y => ¬ B y) = q := by exact_mod_cast hc
  have hq := q_pos'
  have hb0 : (0 : ℝ) ≤ #(univ.filter B) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ #(univ.filter fun y => ¬ B y) := Nat.cast_nonneg _
  generalize (q : ℝ) = Q at *
  rw [div_le_iff₀ hq]
  have e : (d + N / Q * t) * Q = d * Q + N * t := by field_simp
  rw [e]
  exact ite_aux2 _ _ _ _ _ _ hB' hb0 ht hd hc' hc0

theorem crossZ_eq : ((262143 : ℕ) : ℝ) / q = Env.crossZ := by unfold Env.crossZ; norm_num
theorem crossR_eq : ((131071 : ℕ) : ℝ) / q = Env.crossR := by unfold Env.crossR; norm_num
theorem cross_bounds : 0 ≤ Env.crossZ ∧ 0 ≤ Env.crossR ∧ Env.crossR ≤ 1 := by
  refine ⟨by unfold Env.crossZ; positivity, by unfold Env.crossR; positivity, ?_⟩
  unfold Env.crossR; rw [q_real, div_le_one (by norm_num)]; norm_num
theorem twoWin_bounds (W : ℕ) (x : Fq) : 0 ≤ Env.twoWin W x ∧ Env.twoWin W x ≤ 1 := by
  unfold Env.twoWin
  split_ifs with hx
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    have := sin_ang_pos hx
    have e : Real.sin (Real.pi * x.valMinAbs.natAbs / q) = Real.sin (ang x.valMinAbs.natAbs) := by
      unfold ang; norm_num [q]
    rw [e]; positivity


section S1
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem gZs_bounds (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y x : Fq) :
    0 ≤ gZs H mu s n a i y x ∧ gZs H mu s n a i y x ≤ 1 := by
  unfold gZs; split_ifs
  · exact twoWin_bounds _ _
  · exact ⟨dir_nonneg _ _, dir_le_one _ _⟩
theorem gRs_bounds (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y x : Fq) :
    0 ≤ gRs H mu A s n a k y x ∧ gRs H mu A s n a k y x ≤ 1 := by
  unfold gRs; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨dir_nonneg _ _, dir_le_one _ _⟩

theorem mean_gZs (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (x : Fq) :
    𝔼 y, gZs H mu s n a i y x ≤ min 1 (dir (lZ0 (a.2.2.1 i)) x + Env.crossZ * Env.twoWin 31744 x) := by
  refine le_min ?_ ?_
  · exact (expect_le_expect fun y _ => (gZs_bounds H mu s n a i y x).2).trans (by rw [Fintype.expect_const])
  · have h := expect_ite_le' (fun y => (zZA H mu s n a i y).2.1 < (zZA H mu s n a i y).1) (Env.twoWin 31744 x)
      (dir (lZ0 (a.2.2.1 i)) x) (twoWin_bounds _ _).1 (dir_nonneg _ _) 262143 (countSplit H mu s n a i)
    rw [crossZ_eq] at h
    exact h

theorem mean_gRs (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (x : Fq) :
    𝔼 y, gRs H mu A s n a k y x ≤ (1 - Env.crossR) * dir (lR0 (a.2.2.2 k)) x + Env.crossR := by
  have h := expect_ite_le (fun y => CrossA H mu A s n a k y) (dir (lR0 (a.2.2.2 k)) x) (dir_le_one _ _) 131071
    (countCross H mu A s n a k)
  rw [crossR_eq] at h
  exact h

end S1

theorem mean_modZs (x : Fq) : 𝔼 v : Fq, min 1 (dir (lZ0 v) x + Env.crossZ * Env.twoWin 31744 x) ≤ Env.modZs x := by
  unfold Env.modZs
  refine le_min ((expect_le_expect fun v _ => min_le_left _ _).trans (by rw [Fintype.expect_const])) ?_
  refine (expect_le_expect fun v _ => min_le_right _ _).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add (mean_dirZ0 x) le_rfl

theorem mean_modRs (x : Fq) : 𝔼 v : Fq, ((1 - Env.crossR) * dir (lR0 v) x + Env.crossR) ≤ Env.modRs x := by
  obtain ⟨-, c2, c3⟩ := cross_bounds
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, Env.modRs]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_dirR0 x) (sub_nonneg.2 c3)) le_rfl


section S1b
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

/-- **The bound by moduli of the stopped run.** -/
theorem stopR1 (f : Vec 6 Fq) :
    𝔼 ω, (∏ k, ‖meanChar ((stoppedRun H mu A s n).W ω k) (-f k)‖) *
      ∏ i, ‖meanChar ((stoppedRun H mu A s n).Y ω i) (adj A f i)‖ ≤
        (∏ k, Env.modRs (f k)) * ∏ i, Env.modZs (adj A f i) := by
  obtain ⟨c1, c2, c3⟩ := cross_bounds
  have hZ := fun a i y x => gZs_bounds H mu s n a i y x
  have hR := fun a k y x => gRs_bounds H mu A s n a k y x
  have mZ : ∀ (v : Fq) (x : Fq), 0 ≤ min 1 (dir (lZ0 v) x + Env.crossZ * Env.twoWin 31744 x) := fun v x =>
    le_min zero_le_one (add_nonneg (dir_nonneg _ _) (mul_nonneg c1 (twoWin_bounds _ _).1))
  have mR : ∀ (v : Fq) (x : Fq), 0 ≤ (1 - Env.crossR) * dir (lR0 v) x + Env.crossR := fun v x =>
    add_nonneg (mul_nonneg (sub_nonneg.2 c3) (dir_nonneg _ _)) c2
  calc _ ≤ 𝔼 ω, (∏ k, gRs H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) (-f k)) *
          ∏ i, gZs H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) (adj A f i) := by
        refine expect_le_expect fun ω _ => mul_le_mul (prod_le_prod₀ (fun k _ => norm_nonneg _)
          fun k _ => normWs_le H mu A s n hJ hs ω k _) (prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => normYs_le H mu A s n hJ hs ω i _) (prod_nonneg fun i _ => norm_nonneg _)
          (prod_nonneg fun k _ => (hR _ _ _ _).1)
    _ = 𝔼 t : Coord, (∏ k, gRs H mu A s n t.1 k (t.2.2 k) (-f k)) * ∏ i, gZs H mu s n t.1 i (t.2.1 i) (adj A f i) :=
        Fintype.expect_bijective _ (kappa_bij H mu A s n hJ hs) _ _ fun ω => rfl
    _ = 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, (∏ i, 𝔼 y, gZs H mu s n a i y (adj A f i)) *
          ∏ k, 𝔼 y, gRs H mu A s n a k y (-f k) := by
        rw [expect_prod]
        refine expect_congr rfl fun a _ => ?_
        have key := expect_pair_prod (fun i y => gZs H mu s n a i y (adj A f i)) (fun k y => gRs H mu A s n a k y (-f k))
        rw [← key]
        exact expect_congr rfl fun yy _ => mul_comm _ _
    _ ≤ 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair,
          (∏ i, min 1 (dir (lZ0 (a.2.2.1 i)) (adj A f i) + Env.crossZ * Env.twoWin 31744 (adj A f i))) *
          ∏ k, ((1 - Env.crossR) * dir (lR0 (a.2.2.2 k)) (-f k) + Env.crossR) := by
        refine expect_le_expect fun a _ => mul_le_mul (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => (hZ _ _ _ _).1)
          fun i _ => mean_gZs _ _ _ _ _ _ _) (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => (hR _ _ _ _).1)
          fun k _ => mean_gRs _ _ _ _ _ _ _ _) (prod_nonneg fun k _ => expect_nonneg fun y _ => (hR _ _ _ _).1)
          (prod_nonneg fun i _ => mZ _ _)
    _ = 𝔼 v : ModPair, (∏ i, min 1 (dir (lZ0 (v.1 i)) (adj A f i) + Env.crossZ * Env.twoWin 31744 (adj A f i))) *
          ∏ k, ((1 - Env.crossR) * dir (lR0 (v.2 k)) (-f k) + Env.crossR) := by
        rw [expect_prod]
        simp only []
        rw [Fintype.expect_const, expect_prod]
        dsimp only
        rw [Fintype.expect_const]
    _ ≤ _ := by
        have key := expect_pair_prod (fun i y => min 1 (dir (lZ0 y) (adj A f i) + Env.crossZ * Env.twoWin 31744 (adj A f i)))
          (fun k y => (1 - Env.crossR) * dir (lR0 y) (-f k) + Env.crossR)
        rw [key, mul_comm]
        refine mul_le_mul (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => mR _ _) fun k _ => ?_)
          (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => mZ _ _) fun i _ => mean_modZs _)
          (prod_nonneg fun i _ => expect_nonneg fun y _ => mZ _ _) (prod_nonneg fun k _ => ?_)
        · have e : Env.modRs (-f k) = Env.modRs (f k) := by simp only [Env.modRs, Env.lenR, Env.dirLR, dir_neg]
          rw [← e]; exact mean_modRs _
        · have e : Env.modRs (-f k) = Env.modRs (f k) := by simp only [Env.modRs, Env.lenR, Env.dirLR, dir_neg]
          exact (expect_nonneg fun y _ => mR _ _).trans (by rw [← e]; exact mean_modRs _)

end S1b

/-- The weights of the stopped run: the nonce has one type, and the commitment's coefficient is in its window or opened
whole. -/
def aZS : Fin 2 → ℝ := ![1, 1]
def a'S (th : ℝ) : Fin 2 → ℝ := ![1 - th, th]

theorem meanChar_empty (x : Fq) : meanChar ∅ x = 0 := by simp [meanChar, hat]
theorem norm_meanChar_span_one (x : Fq) : ‖meanChar (span 0 1) x‖ = 1 := by
  rw [norm_meanChar_span (by norm_num [q])]
  unfold dir
  simp [hat, span]

theorem mean_sqZs (x : Fq) : 𝔼 v : Fq, min 1 (dir (lZ0 v) x ^ 2 + Env.crossZ * Env.twoWin 31744 x ^ 2) ≤ Env.sqZs x := by
  unfold Env.sqZs
  refine le_min ((expect_le_expect fun v _ => min_le_left _ _).trans (by rw [Fintype.expect_const])) ?_
  refine (expect_le_expect fun v _ => min_le_right _ _).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add (mean_dirZ0_sq x) le_rfl

theorem mean_sqRs (th : ℝ) (h0 : 0 ≤ th) (h1 : th ≤ 1) (x : Fq) :
    𝔼 v : Fq, ((1 - th) * dir (lR0 v) x ^ 2 + th) ≤ Env.sqRs th x := by
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, Env.sqRs]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_dirR0_sq x) (sub_nonneg.2 h1)) le_rfl

section S2
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

omit hJ hs in
theorem mean_gZs2 (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (x : Fq) :
    𝔼 y, ‖meanChar (twoShape (zZA H mu s n a i y)) x‖ ^ 2 ≤
      min 1 (dir (lZ0 (a.2.2.1 i)) x ^ 2 + Env.crossZ * Env.twoWin 31744 x ^ 2) := by
  refine le_min ?_ ?_
  · exact (expect_le_expect fun y _ => pow_le_one₀ (norm_nonneg _) (norm_meanChar_le _ _)).trans
      (by rw [Fintype.expect_const])
  · have hle : ∀ y, ‖meanChar (twoShape (zZA H mu s n a i y)) x‖ ^ 2 ≤
        (if (zZA H mu s n a i y).2.1 < (zZA H mu s n a i y).1 then Env.twoWin 31744 x ^ 2 else dir (lZ0 (a.2.2.1 i)) x ^ 2) := by
      intro y
      have h := norm_twoShapeA H mu s n a i y x
      unfold gZs at h
      split_ifs at h ⊢ <;> exact pow_le_pow_left₀ (norm_nonneg _) h 2
    refine (expect_le_expect fun y _ => hle y).trans ?_
    have h := expect_ite_le' (fun y => (zZA H mu s n a i y).2.1 < (zZA H mu s n a i y).1) (Env.twoWin 31744 x ^ 2)
      (dir (lZ0 (a.2.2.1 i)) x ^ 2) (sq_nonneg _) (sq_nonneg _) 262143 (countSplit H mu s n a i)
    rw [crossZ_eq] at h
    exact h

include hJ hs

theorem shapeW_fac (th : ℝ) (ω : Draw n × Offsets) (k : Fin (6 * 256)) (x : Fq) :
    ∑ τ, a'S th τ * ‖meanChar ((stoppedRun H mu A s n).shapeW ((stoppedRun H mu A s n).z ω) k τ) x‖ ^ 2 =
      (1 - th) * dir (lR0 ((kappa H mu A s n ω).1.2.2.2 k)) x ^ 2 + th := by
  rw [Fin.sum_univ_two]
  have e0 : (stoppedRun H mu A s n).shapeW ((stoppedRun H mu A s n).z ω) k 0 =
      span 0 (lR0 ((kappa H mu A s n ω).1.2.2.2 k)) := by
    simp only [stoppedRun, zS, if_pos rfl]; rw [show baseR0 H mu A s n ω k = bR _ from rfl, winR0_bR, if_pos trivial]
    exact congrArg (fun v : Vec 6 Fq => span 0 (lR0 (v k))) (rfl : (sSent H mu A s n ω (jS n)).2 = (kappa H mu A s n ω).1.2.2.2)
  have e1 : (stoppedRun H mu A s n).shapeW ((stoppedRun H mu A s n).z ω) k 1 = span 0 1 := by
    simp only [stoppedRun, zS, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  rw [e0, e1, norm_meanChar_span (lR0_le _), norm_meanChar_span_one]
  simp [a'S]

theorem shapeY_fac (ω : Draw n × Offsets) (i : Fin (5 * 256)) (x : Fq) :
    ∑ τ, aZS τ * ‖meanChar ((stoppedRun H mu A s n).shapeY ((stoppedRun H mu A s n).z ω) i τ) x‖ ^ 2 =
      ‖meanChar (twoShape (zZA H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i))) x‖ ^ 2 := by
  rw [Fin.sum_univ_two]
  have e0 : (stoppedRun H mu A s n).shapeY ((stoppedRun H mu A s n).z ω) i 0 =
      twoShape (zZA H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i)) := by
    simp only [stoppedRun, zS, ↓reduceIte]; rw [zZs_kappa H mu A s n hJ hs]
  have e1 : (stoppedRun H mu A s n).shapeY ((stoppedRun H mu A s n).z ω) i 1 = ∅ := by
    simp only [stoppedRun, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  rw [e0, e1, meanChar_empty]
  simp [aZS]

/-- **The bound by squares of the stopped run reads the lengths, the split and the shift.** -/
theorem stopR2 (th : ℝ) (h0 : 0 ≤ th) (h1 : th ≤ 1) (f : Vec 6 Fq) :
    𝔼 ω, (∏ k, ∑ τ, a'S th τ * ‖meanChar ((stoppedRun H mu A s n).shapeW ((stoppedRun H mu A s n).z ω) k τ) (-f k)‖ ^ 2) *
      ∏ i, ∑ τ, aZS τ * ‖meanChar ((stoppedRun H mu A s n).shapeY ((stoppedRun H mu A s n).z ω) i τ) (adj A f i)‖ ^ 2 ≤
        (∏ k, Env.sqRs th (f k)) * ∏ i, Env.sqZs (adj A f i) := by
  obtain ⟨c1, -, -⟩ := cross_bounds
  have nR : ∀ (v x : Fq), 0 ≤ (1 - th) * dir (lR0 v) x ^ 2 + th := fun v x =>
    add_nonneg (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg _)) h0
  have nZ2 : ∀ (v x : Fq), 0 ≤ min 1 (dir (lZ0 v) x ^ 2 + Env.crossZ * Env.twoWin 31744 x ^ 2) := fun v x =>
    le_min zero_le_one (add_nonneg (sq_nonneg _) (mul_nonneg c1 (sq_nonneg _)))
  simp only [shapeW_fac H mu A s n hJ hs, shapeY_fac H mu A s n hJ hs]
  calc _ = 𝔼 t : Coord, (∏ k, ((1 - th) * dir (lR0 (t.1.2.2.2 k)) (-f k) ^ 2 + th)) *
          ∏ i, ‖meanChar (twoShape (zZA H mu s n t.1 i (t.2.1 i))) (adj A f i)‖ ^ 2 :=
        Fintype.expect_bijective _ (kappa_bij H mu A s n hJ hs) _ _ fun ω => rfl
    _ = 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, (∏ i, 𝔼 y, ‖meanChar (twoShape (zZA H mu s n a i y)) (adj A f i)‖ ^ 2) *
          ∏ k, 𝔼 y : Fq, ((1 - th) * dir (lR0 (a.2.2.2 k)) (-f k) ^ 2 + th) := by
        rw [expect_prod]
        refine expect_congr rfl fun a _ => ?_
        have key := expect_pair_prod (fun i y => ‖meanChar (twoShape (zZA H mu s n a i y)) (adj A f i)‖ ^ 2)
          (fun k _ => (1 - th) * dir (lR0 (a.2.2.2 k)) (-f k) ^ 2 + th)
        rw [← key]
        exact expect_congr rfl fun yy _ => mul_comm _ _
    _ ≤ 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair,
          (∏ i, min 1 (dir (lZ0 (a.2.2.1 i)) (adj A f i) ^ 2 + Env.crossZ * Env.twoWin 31744 (adj A f i) ^ 2)) *
          ∏ k, ((1 - th) * dir (lR0 (a.2.2.2 k)) (-f k) ^ 2 + th) := by
        refine expect_le_expect fun a _ => mul_le_mul (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => sq_nonneg _)
          fun i _ => mean_gZs2 _ _ _ _ _ _ _) (le_of_eq (prod_congr rfl fun k _ => Fintype.expect_const _))
          (prod_nonneg fun k _ => expect_nonneg fun y _ => nR _ _) (prod_nonneg fun i _ => nZ2 _ _)
    _ = 𝔼 v : ModPair, (∏ i, min 1 (dir (lZ0 (v.1 i)) (adj A f i) ^ 2 + Env.crossZ * Env.twoWin 31744 (adj A f i) ^ 2)) *
          ∏ k, ((1 - th) * dir (lR0 (v.2 k)) (-f k) ^ 2 + th) := by
        rw [expect_prod]
        simp only []
        rw [Fintype.expect_const, expect_prod]
        dsimp only
        rw [Fintype.expect_const]
    _ ≤ _ := by
        have key := expect_pair_prod
          (fun i y => min 1 (dir (lZ0 y) (adj A f i) ^ 2 + Env.crossZ * Env.twoWin 31744 (adj A f i) ^ 2))
          (fun k y => (1 - th) * dir (lR0 y) (-f k) ^ 2 + th)
        rw [key, mul_comm]
        have eR : ∀ k, Env.sqRs th (-f k) = Env.sqRs th (f k) := fun k => by
          simp only [Env.sqRs, Env.lenR2, Env.dirLR, dir_neg]
        refine mul_le_mul (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => nR _ _) fun k _ => ?_)
          (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => nZ2 _ _) fun i _ => mean_sqZs _)
          (prod_nonneg fun i _ => expect_nonneg fun y _ => nZ2 _ _) (prod_nonneg fun k _ => ?_)
        · rw [← eR]; exact mean_sqRs th h0 h1 _
        · exact (expect_nonneg fun y _ => nR _ _).trans (by rw [← eR]; exact mean_sqRs th h0 h1 _)

end S2

/-- The tilted inverse weight of a coefficient of the commitment in the stopped run. -/
def hS (th tau : ℝ) (t : Fin 2) : ℝ := (if t = 0 then 1 else tau) / a'S th t

theorem hS_eq (th tau : ℝ) : hS th tau = ![1 / (1 - th), tau / th] := by
  funext t; fin_cases t <;> simp [hS, a'S]

section S3
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem mean_hS (th tau : ℝ) (hok : 0 < th ∧ th < 1 ∧ 0 < tau ∧ tau ≤ 1 ∧ th ≤ tau * (1 - th))
    (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) :
    𝔼 y, hS th tau (tyS H mu A s n a k y) ≤ (1 - Env.crossR) / (1 - th) + tau * Env.crossR / th := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hok
  have e : ∀ y, hS th tau (tyS H mu A s n a k y) = if CrossA H mu A s n a k y then tau / th else 1 / (1 - th) := by
    intro y; unfold tyS; split_ifs <;> simp [hS, a'S]
  simp only [e]
  have mono : 1 / (1 - th) ≤ tau / th := by
    rw [div_le_div_iff₀ (by linarith) h1]; linarith
  have e2 : ∀ y, (if CrossA H mu A s n a k y then tau / th else 1 / (1 - th)) =
      1 / (1 - th) + (if CrossA H mu A s n a k y then tau / th - 1 / (1 - th) else 0) := by
    intro y; split_ifs <;> ring
  have h' : 𝔼 y, (if CrossA H mu A s n a k y then tau / th - 1 / (1 - th) else 0) ≤
      Env.crossR * (tau / th - 1 / (1 - th)) := by
    have := expect_ite_le' (fun y => CrossA H mu A s n a k y) (tau / th - 1 / (1 - th)) 0 (by linarith) le_rfl 131071
      (countCross H mu A s n a k)
    rw [crossR_eq, zero_add] at this
    exact this
  simp only [e2, expect_add_distrib, Fintype.expect_const]
  have : (1 - Env.crossR) / (1 - th) + tau * Env.crossR / th = 1 / (1 - th) + Env.crossR * (tau / th - 1 / (1 - th)) := by
    field_simp; ring
  rw [this]
  linarith

end S3

theorem prod_tilt2 {ι : Type} [Fintype ι] (t : ι → Fin 2) (τ : ℝ) :
    ∏ i, (if t i = 0 then (1 : ℝ) else τ) = τ ^ #(univ.filter fun i => t i = 1) := by
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 2; ext i; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; generalize t i = u at h ⊢; fin_cases u <;> simp_all
  · intro h; rw [h]; decide

theorem tilt_ge' {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {m : ℕ} (hm : m ≤ 160) : 1 ≤ τ⁻¹ ^ 160 * τ ^ m := by
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_of_le_one h0.le h1 hm

section S3b
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

/-- The number of coefficients of the commitment opened whole. -/
def crossCount (ω : Draw n × Offsets) : ℕ := #(univ.filter fun k => typeS H mu A s n ω k = 1)

include hJ hs

theorem zS_kappa (ω : Draw n × Offsets) : (stoppedRun H mu A s n).z ω =
    ((fun i => zZA H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i)),
      fun k => winR0 (bR ((kappa H mu A s n ω).1.2.2.2 k))) := by
  show zS H mu A s n ω = _
  refine Prod.ext (funext fun i => zZs_kappa H mu A s n hJ hs ω i) (funext fun k => rfl)

/-- **The cap of the stopped run.** -/
theorem stopR3 (th tau : ℝ) (hok : 0 < th ∧ th < 1 ∧ 0 < tau ∧ tau ≤ 1 ∧ th ≤ tau * (1 - th))
    (D : Draw n × Offsets → ℝ) (hD : ∀ ω, 160 < crossCount H mu A s n ω → D ω = 0) :
    CapHyp (stoppedRun H mu A s n) D aZS (a'S th) (Env.capS th tau) := by
  intro z
  obtain ⟨h1, h2, h3, h4, h5⟩ := hok
  set G' : Coord → ℝ := fun t => tau⁻¹ ^ 160 * ∏ k, hS th tau (tyS H mu A s n t.1 k (t.2.2 k)) with hG'
  have hSnn : ∀ t, 0 ≤ hS th tau t := fun t => by
    have : 0 < 1 - th := by linarith
    rw [hS_eq]; fin_cases t <;> simp <;> first | linarith | positivity
  have G'nn : ∀ t, 0 ≤ G' t := fun t => mul_nonneg (by positivity) (prod_nonneg fun k _ => hSnn _)
  have perS : 0 ≤ (1 - Env.crossR) / (1 - th) + tau * Env.crossR / th := by
    obtain ⟨-, c2, c3⟩ := cross_bounds
    have : 0 < 1 - th := by linarith
    have : 0 ≤ 1 - Env.crossR := by linarith
    positivity
  have hC : 0 ≤ Env.capS th tau := by unfold Env.capS; positivity
  refine (expect_le_expect (g := fun ω => G' (kappa H mu A s n ω)) fun ω _ => ?_).trans ?_
  · split_ifs with hD0
    · exact G'nn _
    · have hm : crossCount H mu A s n ω ≤ 160 := not_lt.1 fun h => hD0 (hD ω h)
      simp only [hG', ← typeS_kappa H mu A s n hJ hs]
      have ez : ∏ k, hS th tau (typeS H mu A s n ω k) = tau ^ crossCount H mu A s n ω /
          ∏ k, a'S th (typeS H mu A s n ω k) := by
        rw [crossCount, ← prod_tilt2, ← prod_div_distrib]; rfl
      rw [ez]
      have pa : 0 < ∏ k, a'S th (typeS H mu A s n ω k) := prod_pos fun k _ => by
        simp only [a'S]; generalize typeS H mu A s n ω k = u; fin_cases u <;> simp <;> linarith
      have tg := tilt_ge' h3 h4 hm
      show 1 / ((∏ i, aZS (((stoppedRun H mu A s n).pattern ω).1 i)) *
        ∏ k, a'S th (((stoppedRun H mu A s n).pattern ω).2 k)) ≤ _
      simp only [stoppedRun, aZS, Matrix.cons_val_zero, prod_const_one, one_mul]
      rw [← mul_div_assoc, one_div]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right tg pa.le
  · rw [expect_eq_sum_div_card, sum_filter, card_filter]
    set K : ℝ := (Fintype.card (Vec 6 Fq) : ℝ) with hK
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    set ZC : Coord → (Fin (5 * 256) → ℕ × ℕ × ℤ) × (Fin (6 * 256) → ℕ) := fun t =>
      ((fun i => zZA H mu s n t.1 i (t.2.1 i)), fun k => winR0 (bR (t.1.2.2.2 k))) with hZC
    have key : (∑ t : Coord, if ZC t = z then G' t else 0) / (∑ t : Coord, if ZC t = z then (1 : ℝ) else 0) ≤
        Env.capS th tau := by
      have inner : ∀ (a : Vec 6 (ZMod 16) × ModPair × ModPair), ∑ y : Vec 6 Fq, G' (a, (0, y)) ≤ K * Env.capS th tau := by
        intro a
        have e : ∑ y : Vec 6 Fq, G' (a, (0, y)) = K * 𝔼 y : Vec 6 Fq, G' (a, (0, y)) := by
          rw [Fintype.expect_eq_sum_div_card, hK]; field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        simp only [hG']
        rw [← mul_expect, expect_pi_prod (fun k y => hS th tau (tyS H mu A s n a k y)), Env.capS]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e2 : ∏ _k : Fin (6 * 256), ((1 - Env.crossR) / (1 - th) + tau * Env.crossR / th) =
            ((1 - Env.crossR) / (1 - th) + tau * Env.crossR / th) ^ 1536 := by rw [prod_const, card_univ, Fintype.card_fin]
        rw [← e2]
        exact prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => hSnn _) fun k _ => mean_hS H mu A s n th tau ⟨h1, h2, h3, h4, h5⟩ a k
      have num : ∑ t : Coord, (if ZC t = z then G' t else 0) = ∑ a : Vec 6 (ZMod 16) × ModPair × ModPair,
          ∑ x : Vec 5 Fq, if ZC (a, (x, 0)) = z then ∑ y : Vec 6 Fq, G' (a, (0, y)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        have hz : ∀ y, ZC (a, (x, y)) = ZC (a, (x, 0)) := fun y => rfl
        have hg : ∀ y, G' (a, (x, y)) = G' (a, (0, y)) := fun y => rfl
        simp only [hz, hg]
        split_ifs <;> simp
      have den : ∑ t : Coord, (if ZC t = z then (1 : ℝ) else 0) = ∑ a : Vec 6 (ZMod 16) × ModPair × ModPair,
          ∑ x : Vec 5 Fq, if ZC (a, (x, 0)) = z then K else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        have hz : ∀ y, ZC (a, (x, y)) = ZC (a, (x, 0)) := fun y => rfl
        simp only [hz]
        split_ifs <;> simp [hK]
      rw [num, den]
      refine div_le_of_le_mul₀ (sum_nonneg fun a _ => sum_nonneg fun x _ => by split_ifs; exacts [hK0, le_rfl]) hC ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      split_ifs
      · linarith [inner a]
      · simp
    refine le_of_eq_of_le ?_ key
    refine congrArg₂ (· / ·) ?_ ?_
    · convert (Fintype.sum_bijective _ (kappa_bij H mu A s n hJ hs) _
        (fun t => if ZC t = z then G' t else 0) fun ω => rfl) using 3
      rw [zS_kappa H mu A s n hJ hs]
    · push_cast
      convert (Fintype.sum_bijective _ (kappa_bij H mu A s n hJ hs) _
        (fun t => if ZC t = z then (1 : ℝ) else 0) fun ω => rfl) using 3
      rw [zS_kappa H mu A s n hJ hs]


/-- **The chance that more than 160 coefficients of the commitment are opened whole.** -/
theorem stopTail (la : ℝ) (hla : 1 ≤ la) :
    𝔼 ω, (if crossCount H mu A s n ω ≤ 160 then (0 : ℝ) else 1) ≤ Env.tailS la := by
  obtain ⟨-, c2, -⟩ := cross_bounds
  have hla0 : 0 < la := by linarith
  have pt : ∀ ω, (if crossCount H mu A s n ω ≤ 160 then (0 : ℝ) else 1) ≤
      la⁻¹ ^ 161 * ∏ k, (if tyS H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) = 0 then 1 else la) := by
    intro ω
    simp only [← typeS_kappa H mu A s n hJ hs]
    rw [prod_tilt2]
    split_ifs with h
    · positivity
    · rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ hla (by unfold crossCount at h; omega)
  refine (expect_le_expect fun ω _ => pt ω).trans ?_
  rw [← mul_expect, Env.tailS]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have f0 : ∀ a k y, 0 ≤ (if tyS H mu A s n a k y = 0 then (1 : ℝ) else la) := fun a k y => by
    split_ifs <;> linarith
  calc _ = 𝔼 t : Coord, ∏ k, (if tyS H mu A s n t.1 k (t.2.2 k) = 0 then (1 : ℝ) else la) :=
        Fintype.expect_bijective _ (kappa_bij H mu A s n hJ hs) _ _ fun ω => rfl
    _ = 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, ∏ k, 𝔼 y, (if tyS H mu A s n a k y = 0 then (1 : ℝ) else la) := by
        rw [expect_prod]
        refine expect_congr rfl fun a _ => ?_
        have key := expect_pair_prod (fun _ _ => (1 : ℝ)) (fun k y => if tyS H mu A s n a k y = 0 then (1 : ℝ) else la)
        simp only [prod_const_one, one_mul, Fintype.expect_const] at key
        exact key
    _ ≤ 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, ∏ _k : Fin (6 * 256), (1 + (la - 1) * Env.crossR) := by
        refine expect_le_expect fun a _ => prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => f0 _ _ _) fun k _ => ?_
        have e : ∀ y, (if tyS H mu A s n a k y = 0 then (1 : ℝ) else la) =
            1 + (if CrossA H mu A s n a k y then la - 1 else 0) := fun y => by
          unfold tyS; split_ifs <;> simp_all
        simp only [e, expect_add_distrib, Fintype.expect_const]
        have h := expect_ite_le' (fun y => CrossA H mu A s n a k y) (la - 1) 0 (by linarith) le_rfl 131071
          (countCross H mu A s n a k)
        rw [crossR_eq, zero_add] at h
        linarith
    _ = (1 + (la - 1) * Env.crossR) ^ 1536 := by
        rw [Fintype.expect_const, prod_const, card_univ, Fintype.card_fin]

end S3b
end Nunatak.Band
