import MoulinTracked.Proof.Lines35.ExpandGen
import MoulinTracked.Proof.Lines35.Join
import MoulinTracked.Proof.Lines35.LibF0E
import MoulinTracked.Proof.Lines35.LibNamesGeo
import MoulinTracked.Proof.Lines35.LibR1BL

open MeasureTheory Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names Moulin.Proof.Renyi.Ad.PrimP

noncomputable abbrev ind := lines.srcInd V rho

lemma geo : Geo8 lines 35 := lines_eq ▸ geo8 PRO_good

lemma weight_sq : ∀ t < 3, ∑ j ∈ range 89, weightOf t (4 + j) ^ 2 = 5981 := by decide +kernel

lemma norm4 : Norm4 lines where
  low := rfl
  sc := by
    show 2 * √2575222 = _
    rw [← Real.sqrt_mul (by norm_num), show (1604 * 6422 : ℝ) = 2 ^ 2 * 2575222 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  sq a := by
    have h := weight_sq _ (Nat.lt_succ_of_le (PRO_kind a))
    rw [← Fin.sum_univ_eq_sum_range (fun j => weightOf (PRO.kindN a) (4 + j) ^ 2) 89] at h
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    rw [lines_eq]
    exact h'

theorem F0_eq (y : Fin H → ℝ) : F0 y = ind.F rho y := by
  unfold F0 F
  rw [law_eq]
  exact mix_F lines V rho y

theorem zero_deg {K : ℕ} (hK : 1 ≤ K) (y : Fin H → ℝ) : wick (projK ind rho K) y = row 1 K y + rows2 K y :=
  Gen.zero_rows lines V_flat.orth rho_pos.ne' hK y

lemma dbar_avg {K : ℕ} (h1 : 1 ≤ K) (h2 : K ≤ 12) :
    (Fintype.card (Fin H) : ℝ) * R1.dbarP R1.pPRO K = ∑ a, lc lines rho a ∅ K := by
  have hc : (Fintype.card (LCoin 93) : ℝ) = 2 ^ 95 := by simp [LCoin]; norm_num
  have e : ∀ a, lc lines rho a ∅ K = R1.lineC PRO.lines (√(24 / 25)) a K := fun a => by
    rw [lines_eq]
    simp only [lc, R1.lineC, chiT, prod_empty, one_mul, hc, rho]
    rfl
  rw [R1.dbarPRO_avg K h1 h2, Fintype.card_fin, sum_congr rfl fun a _ => e a]
  exact mul_div_cancel₀ _ (by norm_num)

theorem zero_sub_row {K : ℕ} (h1 : 1 ≤ K) (h2 : K ≤ 12) (y : Fin H → ℝ) :
    wick (projK ind rho K - FP (R1.dbarP R1.pPRO) V 1 K) y = rows2 K y := by
  rw [Names.zero_sub lines V_flat rho_pos.ne' h1 (dbar_avg h1 h2)]
  exact Gen.GP_rows lines V rho 2 K y

theorem row_one {K : ℕ} (h1 : 1 ≤ K) (h2 : K ≤ 12) (y : Fin H → ℝ) :
    row 1 K y = FrK (R1.dbarP R1.pPRO) V 1 K y := by
  have := zero_sub_row h1 h2 y
  rw [(wickS0 (Fin H)).sub, zero_deg h1, ← (l2S0 (Fin H)).FrK_eq _ V 1 K V_flat.orth] at this
  linarith

lemma evenSub_eq (L : ℕ) : evenSub L = Gen.evenG lines L :=
  Finset.ext fun S => by simp only [evenSub, Gen.evenG, mem_filter]

theorem gamma_deg (A : Signs) (K : ℕ) (y : Fin H → ℝ) :
    wick (projK (law.S A) rho K - projK ind rho K) y = rho ^ K * lowDeg K A y := by
  rw [law_eq]
  simp only [lowDeg, Z, evenSub_eq]
  exact Gen.gamma_rows geo norm4 V_flat.orth rho_pos.ne' A K y

theorem Z_big {L K : ℕ} (h : K < L) (A : Signs) (y : Fin H → ℝ) : Z L K A y = 0 := by
  simp only [Z, evenSub_eq]
  exact Gen.Z_big geo norm4 V A h y

lemma T2_eq : T2 = evens 4 52 := by decide

theorem low_sum (A : Signs) (y : Fin H → ℝ) :
    ∑ L ∈ Icc 4 52, low L A y = ∑ K ∈ evens 4 52, rho ^ K * lowDeg K A y := by
  simp only [low]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  have hK' := (mem_Icc.1 (mem_filter.1 hK).1).2
  rw [← mul_sum, lowDeg, sum_subset (Icc_subset_Icc_right hK') fun L hL hL' => Z_big ?_ A y]
  simp only [mem_Icc] at hL hL'
  omega

noncomputable def zeroCol (K : ℕ) (y : Fin H → ℝ) : ℝ := if K ≤ 12 then rows2 K y else row 1 K y + rows2 K y

theorem second_moment {K : ℕ} (hK : 1 ≤ K) : moment 2 (fun A => wick (p2 A K)) =
    rho ^ (2 * K) * moment 2 (lowDeg K) + ∫ y, zeroCol K y ^ 2 ∂(γ (Fin H)) := by
  have e1 : ∑ A, law.u A * ∫ y, wick (projK (law.S A) rho K - projK ind rho K) y ^ 2 ∂(γ (Fin H)) =
      rho ^ (2 * K) * moment 2 (lowDeg K) := by
    simp only [gamma_deg, mul_pow, integral_const_mul, moment, mul_sum, ← pow_mul, mul_comm K 2]
    exact sum_congr rfl fun A _ => by ring
  have e2 : ∀ q, ∑ A, law.u A * ∫ y, wick (projK (law.S A) rho K - q) y ^ 2 ∂(γ (Fin H)) =
      rho ^ (2 * K) * moment 2 (lowDeg K) + ∫ y, wick (projK ind rho K - q) y ^ 2 ∂(γ (Fin H)) := fun q => by
    rw [← e1, law_eq]
    exact two_columns lines V rho K q
  unfold moment p2 zeroCol
  split_ifs with h
  · rw [e2]; simp only [zero_sub_row hK h]; rfl
  · have := e2 0
    simp only [sub_zero, zero_deg hK] at this
    exact this

theorem rem_eq (A : Signs) (y : Fin H → ℝ) : rem A y = high A y + above52 y := by
  have h1 : ∀ K ∈ T2, wick (p2 A K) y = rho ^ K * lowDeg K A y + (row 1 K y + rows2 K y) -
      if K ≤ 12 then FrK (R1.dbarP R1.pPRO) V 1 K y else 0 := fun K hK => by
    have hK1 : 1 ≤ K := by rw [T2_eq] at hK; have := (mem_Icc.1 (mem_filter.1 hK).1).1; omega
    have g := gamma_deg A K y
    rw [(wickS0 (Fin H)).sub, zero_deg hK1] at g
    unfold p2
    split_ifs
    · rw [(wickS0 (Fin H)).sub, ← (l2S0 (Fin H)).FrK_eq _ V 1 K V_flat.orth]; linarith
    · linarith
  have h2 : T2.filter (fun K => K ≤ 12) = R1.K1V := by decide
  unfold rem high above52 base52
  rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, h2, low_sum, T2_eq, sum_add_distrib]
  ring

lemma tame_F (A : Signs) : Tame (F A) := tame_srcF _ rho_pos.le rho_lt
lemma tame_F0 : Tame F0 := Tame.sum _ fun A _ => (tame_F A).const_mul _
lemma tame_Z (L K : ℕ) (A : Signs) : Tame (Z L K A) :=
  Tame.sum _ fun _ _ => Tame.const_mul _ ((tame_chaos _ _ _).rot V).Pi
lemma tame_low (L : ℕ) (A : Signs) : Tame (low L A) := Tame.sum _ fun K _ => (tame_Z L K A).const_mul _
lemma tame_row (r K : ℕ) : Tame (row r K) :=
  ((Tame.sum _ fun _ _ => tame_chaos _ _ _).rot V).Pi
lemma tame_rows2 (K : ℕ) : Tame (rows2 K) := Tame.sum _ fun r _ => tame_row r K
lemma tame_base52 : Tame base52 := Tame.sum _ fun K _ => (tame_row 1 K).add (tame_rows2 K)
lemma tame_above52 : Tame above52 := (tame_F0.sub (Tame.const 1)).sub tame_base52
lemma tame_high (A : Signs) : Tame (high A) := ((tame_F A).sub tame_F0).sub (Tame.sum _ fun L _ => tame_low L A)

lemma NormLt.add {G G' : Fn} (hG : ∀ A, Tame (G A)) (hG' : ∀ A, Tame (G' A)) {a b c : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : NormLt G 2 a) (h' : NormLt G' 2 b) (hc : a + b ≤ c) : NormLt (fun A y => G A y + G' A y) 2 c := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (a : ℝ) + b ≤ c := by exact_mod_cast hc
  have key : moment 2 (fun A y => G A y + G' A y) ≤ (1 + b / a) * moment 2 G + (1 + a / b) * moment 2 G' := by
    simp only [moment, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have i1 := ((hG A).pow 2).integrable
    have i2 := ((hG' A).pow 2).integrable
    rw [mul_left_comm, mul_left_comm (1 + (a : ℝ) / b), ← mul_add, ← integral_const_mul (1 + (b : ℝ) / a),
      ← integral_const_mul (1 + (a : ℝ) / b),
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine mul_le_mul_of_nonneg_left (integral_mono (((hG A).add (hG' A)).pow 2).integrable
      ((i1.const_mul _).add (i2.const_mul _)) fun y => ?_) (law.u_nonneg A)
    have : (1 + (b : ℝ) / a) * G A y ^ 2 + (1 + (a : ℝ) / b) * G' A y ^ 2 - (G A y + G' A y) ^ 2 =
        (b * G A y - a * G' A y) ^ 2 / (a * b) := by field_simp; ring
    have h0 : 0 ≤ ((b : ℝ) * G A y - a * G' A y) ^ 2 / (a * b) := by positivity
    show _ ≤ (1 + (b : ℝ) / a) * G A y ^ 2 + (1 + (a : ℝ) / b) * G' A y ^ 2
    linarith
  unfold NormLt at h h' ⊢
  calc _ ≤ _ := key
    _ < (1 + b / a) * (a : ℝ) ^ 2 + (1 + a / b) * (b : ℝ) ^ 2 := by gcongr
    _ = ((a : ℝ) + b) ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

end MoulinTracked.Proof.Lines35
