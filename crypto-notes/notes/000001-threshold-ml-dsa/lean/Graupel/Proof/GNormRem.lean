import Graupel.Proof.GNormRemSum
import Graupel.Proof.Rejection.AsmPieces
import Graupel.Proof.Rejection.NumL2Base
open Graupel.Rejection.Abstract

open MeasureTheory Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_Icc_one (f : ℕ → ℝ) (H : ℕ) : ∑ r ∈ Icc 1 H, f r = ∑ k ∈ range H, f (k + 1) := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma geom_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) : ∑ k ∈ range N, x ^ k ≤ 1 / (1 - x) := by
  have hx : 0 < 1 - x := by linarith
  rw [geom_sum_eq h1.ne, show x ^ N - 1 = -(1 - x ^ N) by ring, show x - 1 = -(1 - x) by ring,
    neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 N]) hx.le

theorem big_le {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (n : ℕ) :
    ∑ j ∈ range n, ∫ y, (∑ k ∈ range (Fintype.card ι - 80), FrK d U (81 + k) (80 + j) y) ^ 2 ∂(gaussian ι)
      ≤ ((bigQ : ℚ) : ℝ) := by
  set H := Fintype.card ι with hH
  have hH' : H = 20480 := hc.card
  set R : Finset ℕ := (range (H - 80)).map ⟨fun k => 81 + k, fun a b h => by simpa using h⟩
  have eR : ∀ (g : ℕ → ℝ), ∑ r ∈ R, g r = ∑ k ∈ range (H - 80), g (81 + k) := fun g => by
    rw [sum_map]; rfl
  set X1 : ℝ := ((Xq 13 : ℚ) : ℝ)
  have hX1 : ∀ m, ∑ k ∈ range m, d k ^ 2 * (1 : ℝ) ^ k ≤ X1 := by
    intro m
    have := hc.db.X 13 (by simp [zq]) m
    rwa [zq13, Rat.cast_one] at this
  have hX0 : 0 ≤ X1 := by simp only [X1]; unfold Xq; positivity
  have step1 : ∀ j, ∫ y, (∑ k ∈ range (H - 80), FrK d U (81 + k) (80 + j) y) ^ 2 ∂(gaussian ι) ≤
      ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * aRK d (81 + k) (80 + j) := by
    intro j
    have hR : (fun y => (∑ k ∈ range (H - 80), FrK d U (81 + k) (80 + j) y) ^ 2) =
        fun y => (∑ r ∈ R, FrK d U r (80 + j) y) ^ 2 := by
      funext y; rw [sum_map]; rfl
    rw [hR]
    have := (l2S0 ι).group d U R (80 + j) hc.db.d0 hc.flat.orth
    rw [eR (fun r => ((Fintype.card ι).choose r : ℝ) * aRK d r (80 + j))] at this
    exact this
  have step2 : ∀ k, ∑ j ∈ range n, aRK d (81 + k) (80 + j) ≤ X1 ^ (81 + k) := by
    intro k
    have := (l2S0 ι).gen d (81 + k) 1 X1 ((range n).map ⟨fun j => 80 + j, fun a b h => by simpa using h⟩)
      zero_le_one hX1
    rw [sum_map] at this
    simp only [one_pow, mul_one] at this
    exact this
  set q : ℝ := H * X1 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq82 : q < 82 := by
    have := hx_lt
    have h' : ((Hn : ℚ) * Xq 13 : ℚ) < 82 := this
    have : ((((Hn : ℚ) * Xq 13 : ℚ)) : ℝ) < 82 := by exact_mod_cast h'
    rw [hq, hH']; push_cast at this ⊢; rw [Hn_cast] at this; exact this
  have step3 : ∀ k, (H.choose (81 + k) : ℝ) * X1 ^ (81 + k) ≤
      q ^ 81 / (81 ! : ℝ) * (q / 82) ^ k := by
    intro k
    have hc1 : (H.choose (81 + k) : ℝ) ≤ (H : ℝ) ^ (81 + k) / ((81 + k) ! : ℝ) := by
      exact_mod_cast Nat.choose_le_pow_div (81 + k) H
    have hf : ((81 ! : ℕ) : ℝ) * 82 ^ k ≤ ((81 + k) ! : ℕ) := by
      exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m := 81) (n := k))
    have hpos : (0 : ℝ) < (81 ! : ℕ) := by exact_mod_cast Nat.factorial_pos 81
    calc (H.choose (81 + k) : ℝ) * X1 ^ (81 + k) ≤ (H : ℝ) ^ (81 + k) / ((81 + k) ! : ℝ) * X1 ^ (81 + k) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = q ^ (81 + k) / ((81 + k) ! : ℝ) := by rw [hq, mul_pow]; ring
      _ ≤ q ^ (81 + k) / ((81 ! : ℕ) * 82 ^ k : ℝ) := by
          gcongr
      _ = q ^ 81 / (81 ! : ℝ) * (q / 82) ^ k := by
          rw [pow_add, div_pow]; push_cast; field_simp
  calc ∑ j ∈ range n, ∫ y, (∑ k ∈ range (H - 80), FrK d U (81 + k) (80 + j) y) ^ 2 ∂(gaussian ι)
      ≤ ∑ j ∈ range n, ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * aRK d (81 + k) (80 + j) :=
        sum_le_sum fun j _ => step1 j
    _ = ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * ∑ j ∈ range n, aRK d (81 + k) (80 + j) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ ≤ ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * X1 ^ (81 + k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (step2 k) (by positivity)
    _ ≤ ∑ k ∈ range (H - 80), q ^ 81 / (81 ! : ℝ) * (q / 82) ^ k := sum_le_sum fun k _ => step3 k
    _ = q ^ 81 / (81 ! : ℝ) * ∑ k ∈ range (H - 80), (q / 82) ^ k := by rw [mul_sum]
    _ ≤ q ^ 81 / (81 ! : ℝ) * (1 / (1 - q / 82)) :=
        mul_le_mul_of_nonneg_left (geom_le (by positivity) (by rw [div_lt_one (by norm_num)]; exact hq82) _)
          (by positivity)
    _ = ((bigQ : ℚ) : ℝ) := by
        simp only [bigQ, q, X1, hH']
        push_cast
        rw [Hn_cast]
        ring

lemma Wpos (i : ℕ) (hi : i < 80) : (0 : ℝ) < ((Wq (i + 1) : ℚ) : ℝ) := by
  have h := W_pos
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simp only [decide_eq_true_eq] at this
  exact_mod_cast this

lemma sq_n2 {g : (ι → ℝ) → ℝ} : Num.n2 g ^ 2 = ∫ y, g y ^ 2 ∂(gaussian ι) :=
  Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)

end Mldsa.LawG.At120.Hrem

namespace Mldsa.LawG.At120

open Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem specRem : SpecRem ι := by
  intro d U hc n
  set H := Fintype.card ι with hHdef
  have hH : H = 20480 := hc.card
  have hW := wickS0 ι
  have h2 := l2S0 ι
  have mem : ∀ r K, MemLp (FrK d U r K) 2 (gaussian ι) := fun r K =>
    Asm.FrK_mem hW h2 d hc.flat.orth r K 2
  set Bg : ℕ → (ι → ℝ) → ℝ := fun K y => ∑ k ∈ range (H - 80), FrK d U (81 + k) K y with hBg
  have memB : ∀ K, MemLp (Bg K) 2 (gaussian ι) := fun K => by
    have := memLp_finsetSum' (range (H - 80)) fun k _ => mem (81 + k) K
    convert this using 1; funext y; simp [Bg]
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ range H, f k = ∑ k ∈ range 80, f k + ∑ k ∈ range (H - 80), f (80 + k) :=
    fun f => by
      have := sum_range_add f 80 (H - 80)
      rwa [Nat.add_sub_cancel' (by omega : 80 ≤ H)] at this
  have split : ∀ K y, GK d U K y = Bg K y + ∑ i ∈ range 80, FrK d U (i + 1) K y := by
    intro K y
    unfold GK
    rw [sum_Icc_one (fun r => FrK d U r K y), hsplit, add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show 80 + k + 1 = 81 + k by omega]
  set A : ℕ → ℝ := fun K => ∑ i ∈ range 80, Num.n2 (FrK d U (i + 1) K) with hA
  set B : ℕ → ℝ := fun K => Num.n2 (Bg K) with hB
  have hAB : ∀ K, Num.n2 (GK d U K) ≤ B K + A K := by
    intro K
    let g : Option ℕ → (ι → ℝ) → ℝ := fun x => match x with
      | none => Bg K
      | some i => FrK d U (i + 1) K
    have e1 : GK d U K = fun y => ∑ x ∈ insertNone (range 80), g x y := by
      funext y; rw [sum_insertNone, split]
    have e2 : ∑ x ∈ insertNone (range 80), Num.n2 (g x) = B K + A K := by
      rw [sum_insertNone]
    rw [e1, ← e2]
    refine Num.n2_sum_le _ _ fun x _ => ?_
    cases x with
    | none => exact memB K
    | some i => exact mem (i + 1) K
  have hA0 : ∀ K, 0 ≤ A K := fun K => sum_nonneg fun i _ => Num.n2_nonneg _
  have hB0 : ∀ K, 0 ≤ B K := fun K => Num.n2_nonneg _
  set e : ℝ := 1 / 2 ^ 8
  have he : 0 < e := by positivity
  have perK : ∀ K, ∫ y, GK d U K y ^ 2 ∂(gaussian ι) ≤ (1 + e) * A K ^ 2 + (1 + 1 / e) * B K ^ 2 := by
    intro K
    rw [← sq_n2]
    have h1 : Num.n2 (GK d U K) ^ 2 ≤ (B K + A K) ^ 2 :=
      pow_le_pow_left₀ (Num.n2_nonneg _) (hAB K) 2
    have h2 : (B K + A K) ^ 2 ≤ (1 + e) * A K ^ 2 + (1 + 1 / e) * B K ^ 2 := by
      have key : (1 + e) * A K ^ 2 + (1 + 1 / e) * B K ^ 2 - (B K + A K) ^ 2 =
          (e * A K - B K) ^ 2 / e := by
        field_simp; ring
      have := div_nonneg (sq_nonneg (e * A K - B K)) he.le
      linarith
    exact h1.trans h2
  set W : ℕ → ℝ := fun i => ((Wq (i + 1) : ℚ) : ℝ) with hWdef
  have hWp : ∀ i ∈ range 80, 0 < W i := fun i hi => Wpos i (mem_range.1 hi)
  have hA2 : ∀ K, A K ^ 2 ≤ (∑ i ∈ range 80, W i) *
      ∑ i ∈ range 80, (∫ y, FrK d U (i + 1) K y ^ 2 ∂(gaussian ι)) / W i := by
    intro K
    have := sq_sum_div_le_sum_sq_div (range 80) (fun i => Num.n2 (FrK d U (i + 1) K)) hWp
    have hS : 0 < ∑ i ∈ range 80, W i := sum_pos hWp ⟨0, by simp⟩
    rw [div_le_iff₀ hS] at this
    simp only [sq_n2] at this
    simpa [A, mul_comm] using this
  have first : ∑ j ∈ range n, A (80 + j) ^ 2 ≤ ((firstQ : ℚ) : ℝ) := by
    calc ∑ j ∈ range n, A (80 + j) ^ 2 ≤ ∑ j ∈ range n, (∑ i ∈ range 80, W i) *
          ∑ i ∈ range 80, (∫ y, FrK d U (i + 1) (80 + j) y ^ 2 ∂(gaussian ι)) / W i :=
          sum_le_sum fun j _ => hA2 (80 + j)
      _ = (∑ i ∈ range 80, W i) * ∑ i ∈ range 80,
            (∑ j ∈ range n, ∫ y, FrK d U (i + 1) (80 + j) y ^ 2 ∂(gaussian ι)) / W i := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [sum_div]
      _ ≤ (∑ i ∈ range 80, W i) * ∑ i ∈ range 80, ((Sq (i + 1) : ℚ) : ℝ) / W i := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_)
            (sum_nonneg fun i hi => (hWp i hi).le)
          exact div_le_div_of_nonneg_right (sum_r hc (i + 1) (by omega)
            (by simp at hi; omega) n) (hWp i hi).le
      _ = ((firstQ : ℚ) : ℝ) := by
          simp only [firstQ, list_sum_range, W]
          push_cast
          rfl
  have second : ∑ j ∈ range n, B (80 + j) ^ 2 ≤ ((bigQ : ℚ) : ℝ) := by
    simp only [B, sq_n2]
    exact big_le hc n
  have fin := close_ok
  have fin' : (((1 + 1 / 2 ^ 8) * firstQ + (1 + 2 ^ 8) * bigQ : ℚ) : ℝ) ≤ ((1 / 2 ^ 230 : ℚ) : ℝ) := by
    exact_mod_cast fin
  push_cast at fin'
  calc ∑ j ∈ range n, ∫ y, GK d U (80 + j) y ^ 2 ∂(gaussian ι)
      ≤ ∑ j ∈ range n, ((1 + e) * A (80 + j) ^ 2 + (1 + 1 / e) * B (80 + j) ^ 2) :=
        sum_le_sum fun j _ => perK (80 + j)
    _ = (1 + e) * ∑ j ∈ range n, A (80 + j) ^ 2 + (1 + 1 / e) * ∑ j ∈ range n, B (80 + j) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ (1 + e) * ((firstQ : ℚ) : ℝ) + (1 + 1 / e) * ((bigQ : ℚ) : ℝ) := by
        gcongr
    _ ≤ 1 / 2 ^ 230 := by
        simp only [e]
        convert fin' using 2
        norm_num

end Mldsa.LawG.At120
