import Graupel.Proof.GNormAL2
import Graupel.Proof.GNormRem

open MeasureTheory Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.VS
open Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def blk (K : ℕ) : ℕ := if h : 80 ≤ K then Classical.choose (exists_block K h) else 0

lemma blk_spec {K : ℕ} (h : 80 ≤ K) : blk K < nb ∧ lo (blk K) ≤ K ∧ (hi (blk K) = 0 ∨ K < hi (blk K)) := by
  unfold blk; rw [dif_pos h]; exact Classical.choose_spec (exists_block K h)

noncomputable def βv (r K : ℕ) : ℝ :=
  if K < 80 then (if r ≤ 20 ∧ Even K then ((Hl4.bq r (K / 2) : ℚ) : ℝ) else 1)
  else ((betaQ r (blk K) : ℚ) : ℝ)

lemma βv_nonneg (r K : ℕ) : 0 ≤ βv r K := by
  unfold βv
  split_ifs
  · exact_mod_cast Hl4.bq_nonneg r (K / 2)
  · exact zero_le_one
  · exact_mod_cast betaQ_nonneg r (blk K)

noncomputable def bK (ι : Type) [Fintype ι] (d : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ r ∈ Ioc 0 80, √((Fintype.card ι).choose r * aRK d r K * min 1 ((Fintype.card ι).choose r * βv r K)) +
    √(∑ r ∈ Ioc 80 (Fintype.card ι), (Fintype.card ι).choose r * aRK d r K)) ^ 2

lemma bK_nonneg (d : ℕ → ℝ) (K : ℕ) : 0 ≤ bK ι d K := sq_nonneg _

lemma sum_Ioc_shift (f : ℕ → ℝ) (a m : ℕ) : ∑ r ∈ Ioc a (a + m), f r = ∑ k ∈ range m, f (a + 1 + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = a + m + 1 by ring, sum_Ioc_succ_top (by omega), ih, sum_range_succ]
    congr 2; ring

theorem block_comb {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (r b : ℕ)
    (hz : okZ r b = true) (Ks : Finset ℕ) (hK : ∀ K ∈ Ks, lo b ≤ K ∧ (hi b = 0 ∨ K < hi b)) :
    ∑ K ∈ Ks, ((Fintype.card ι).choose r : ℝ) * aRK d r K *
      min 1 (((Fintype.card ι).choose r : ℝ) * ((betaQ r b : ℚ) : ℝ)) ≤ ((termQ r b : ℚ) : ℝ) := by
  set C : ℝ := ((Fintype.card ι).choose r : ℝ) with hC
  set β : ℝ := ((betaQ r b : ℚ) : ℝ) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; exact_mod_cast betaQ_nonneg r b
  have hm0 : 0 ≤ min 1 (C * β) := le_min zero_le_one (by positivity)
  have ha := block_a hc.db r b hz Ks hK
  calc ∑ K ∈ Ks, C * aRK d r K * min 1 (C * β) = C * min 1 (C * β) * ∑ K ∈ Ks, aRK d r K := by
        rw [mul_sum]; exact sum_congr rfl fun K _ => by ring
    _ ≤ C * min 1 (C * β) * ((zpart r b : ℚ) : ℝ) := by gcongr
    _ = _ := by
        rw [hC, hc.card, ← Cn_eq, hβ]
        simp only [termQ]; push_cast; ring

theorem sum_r_comb {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (r : ℕ) (h1 : 1 ≤ r) (h80 : r ≤ 80)
    (n : ℕ) : ∑ j ∈ range n, ((Fintype.card ι).choose r : ℝ) * aRK d r (80 + j) *
      min 1 (((Fintype.card ι).choose r : ℝ) * βv r (80 + j)) ≤ ((Sq r : ℚ) : ℝ) := by
  obtain ⟨hS, hBZ⟩ := okR_all r h1 h80
  set C : ℝ := ((Fintype.card ι).choose r : ℝ)
  set f : ℕ → ℝ := fun K => C * aRK d r K * min 1 (C * βv r K)
  set Ks : Finset ℕ := (range n).map ⟨fun j => 80 + j, fun a b h => by simpa using h⟩
  have e1 : ∑ j ∈ range n, f (80 + j) = ∑ K ∈ Ks, f K := by rw [sum_map]; rfl
  have hKs : ∀ K ∈ Ks, 80 ≤ K := fun K hK => by
    simp only [Ks, mem_map, mem_range] at hK
    obtain ⟨j, -, rfl⟩ := hK
    show 80 ≤ 80 + j; omega
  have e2 : ∑ K ∈ Ks, f K = ∑ b ∈ range nb, ∑ K ∈ Ks with blk K = b, f K :=
    (sum_fiberwise_of_maps_to (fun K hK => mem_range.2 (blk_spec (hKs K hK)).1) f).symm
  have e3 : ∀ b ∈ range nb, ∑ K ∈ Ks with blk K = b, f K ≤ ((termQ r b : ℚ) : ℝ) := by
    intro b hb
    obtain ⟨-, hZ⟩ := hBZ b (mem_range.1 hb)
    have hf : ∀ K ∈ Ks.filter (fun K => blk K = b), f K =
        C * aRK d r K * min 1 (C * ((betaQ r b : ℚ) : ℝ)) := fun K hK => by
      obtain ⟨hK1, hK2⟩ := mem_filter.1 hK
      simp only [f, βv, if_neg (show ¬ K < 80 by have := hKs K hK1; omega), hK2]
    rw [sum_congr rfl hf]
    refine block_comb hc r b hZ _ fun K hK => ?_
    obtain ⟨hK1, hK2⟩ := mem_filter.1 hK
    have := blk_spec (hKs K hK1)
    rw [hK2] at this
    exact this.2
  have hS' : ∑ b ∈ range nb, termQ r b ≤ Sq r := by
    have := hS
    simp only [okS, decide_eq_true_eq] at this
    rwa [list_sum_range] at this
  calc ∑ j ∈ range n, C * aRK d r (80 + j) * min 1 (C * βv r (80 + j)) = ∑ K ∈ Ks, f K := e1
    _ = _ := e2
    _ ≤ ∑ b ∈ range nb, ((termQ r b : ℚ) : ℝ) := sum_le_sum e3
    _ ≤ ((Sq r : ℚ) : ℝ) := by exact_mod_cast hS'

theorem big_comb {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (n : ℕ) :
    ∑ j ∈ range n, ∑ r ∈ Ioc 80 (Fintype.card ι), ((Fintype.card ι).choose r : ℝ) * aRK d r (80 + j)
      ≤ ((bigQ : ℚ) : ℝ) := by
  set H := Fintype.card ι with hH
  have hH' : H = 20480 := hc.card
  have eI : ∀ j, ∑ r ∈ Ioc 80 H, (H.choose r : ℝ) * aRK d r (80 + j) =
      ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * aRK d (81 + k) (80 + j) := fun j => by
    have := sum_Ioc_shift (fun r => (H.choose r : ℝ) * aRK d r (80 + j)) 80 (H - 80)
    rw [Nat.add_sub_cancel' (by omega : 80 ≤ H)] at this
    rw [this]
  simp only [eI]
  set X1 : ℝ := ((Xq 13 : ℚ) : ℝ)
  have hX1 : ∀ m, ∑ k ∈ range m, d k ^ 2 * (1 : ℝ) ^ k ≤ X1 := by
    intro m
    have := hc.db.X 13 (by simp [zq]) m
    rwa [zq13, Rat.cast_one] at this
  have hX0 : 0 ≤ X1 := by simp only [X1]; unfold Xq; positivity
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
  calc ∑ j ∈ range n, ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * aRK d (81 + k) (80 + j)
      = ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * ∑ j ∈ range n, aRK d (81 + k) (80 + j) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ ≤ ∑ k ∈ range (H - 80), (H.choose (81 + k) : ℝ) * X1 ^ (81 + k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (step2 k) (by positivity)
    _ ≤ ∑ k ∈ range (H - 80), q ^ 81 / (81 ! : ℝ) * (q / 82) ^ k := sum_le_sum fun k _ => step3 k
    _ = q ^ 81 / (81 ! : ℝ) * ∑ k ∈ range (H - 80), (q / 82) ^ k := by rw [mul_sum]
    _ ≤ q ^ 81 / (81 ! : ℝ) * (1 / (1 - q / 82)) :=
        mul_le_mul_of_nonneg_left (At120.Hrem.geom_le (by positivity) (by rw [div_lt_one (by norm_num)]; exact hq82) _)
          (by positivity)
    _ = ((bigQ : ℚ) : ℝ) := by
        simp only [bigQ, q, X1, hH']
        push_cast
        rw [Hn_cast]
        ring

theorem high_le {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (n : ℕ) :
    ∑ j ∈ range n, bK ι d (80 + j) ≤ 1 / 2 ^ 230 := by
  set H := Fintype.card ι with hHdef
  set x : ℕ → ℕ → ℝ := fun r K => (H.choose r : ℝ) * aRK d r K * min 1 ((H.choose r : ℝ) * βv r K)
    with hx
  have hx0 : ∀ r K, 0 ≤ x r K := fun r K => by
    have := Num.aRK_nonneg d r K
    have := βv_nonneg r K
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  set A : ℕ → ℝ := fun K => ∑ i ∈ range 80, √(x (i + 1) K) with hA
  set B : ℕ → ℝ := fun K => √(∑ r ∈ Ioc 80 H, (H.choose r : ℝ) * aRK d r K) with hB
  have hbAB : ∀ K, bK ι d K = (A K + B K) ^ 2 := fun K => by
    simp only [bK, A, B, x]
    rw [show (80 : ℕ) = 0 + 80 from rfl, sum_Ioc_shift]
    simp only [zero_add, add_comm 1]
    rfl
  have hA0 : ∀ K, 0 ≤ A K := fun K => sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hB0 : ∀ K, 0 ≤ B K := fun K => Real.sqrt_nonneg _
  set e : ℝ := 1 / 2 ^ 8
  have he : 0 < e := by positivity
  have perK : ∀ K, bK ι d K ≤ (1 + e) * A K ^ 2 + (1 + 1 / e) * B K ^ 2 := by
    intro K
    rw [hbAB]
    have key : (1 + e) * A K ^ 2 + (1 + 1 / e) * B K ^ 2 - (A K + B K) ^ 2 =
        (e * A K - B K) ^ 2 / e := by
      field_simp; ring
    have := div_nonneg (sq_nonneg (e * A K - B K)) he.le
    linarith
  set W : ℕ → ℝ := fun i => ((Wq (i + 1) : ℚ) : ℝ) with hWdef
  have hWp : ∀ i ∈ range 80, 0 < W i := fun i hi => Wpos i (mem_range.1 hi)
  have hA2 : ∀ K, A K ^ 2 ≤ (∑ i ∈ range 80, W i) * ∑ i ∈ range 80, x (i + 1) K / W i := by
    intro K
    have := sq_sum_div_le_sum_sq_div (range 80) (fun i => √(x (i + 1) K)) hWp
    have hS : 0 < ∑ i ∈ range 80, W i := sum_pos hWp ⟨0, by simp⟩
    rw [div_le_iff₀ hS] at this
    simp only [Real.sq_sqrt (hx0 _ _)] at this
    simpa [A, mul_comm] using this
  have first : ∑ j ∈ range n, A (80 + j) ^ 2 ≤ ((firstQ : ℚ) : ℝ) := by
    calc ∑ j ∈ range n, A (80 + j) ^ 2 ≤ ∑ j ∈ range n, (∑ i ∈ range 80, W i) *
          ∑ i ∈ range 80, x (i + 1) (80 + j) / W i :=
          sum_le_sum fun j _ => hA2 (80 + j)
      _ = (∑ i ∈ range 80, W i) * ∑ i ∈ range 80, (∑ j ∈ range n, x (i + 1) (80 + j)) / W i := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [sum_div]
      _ ≤ (∑ i ∈ range 80, W i) * ∑ i ∈ range 80, ((Sq (i + 1) : ℚ) : ℝ) / W i := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_)
            (sum_nonneg fun i hi => (hWp i hi).le)
          exact div_le_div_of_nonneg_right (sum_r_comb hc (i + 1) (by omega)
            (by simp at hi; omega) n) (hWp i hi).le
      _ = ((firstQ : ℚ) : ℝ) := by
          simp only [firstQ, list_sum_range, W]
          push_cast
          rfl
  have second : ∑ j ∈ range n, B (80 + j) ^ 2 ≤ ((bigQ : ℚ) : ℝ) := by
    simp only [B]
    rw [sum_congr rfl fun j _ => Real.sq_sqrt (sum_nonneg fun r _ => mul_nonneg (by positivity)
      (Num.aRK_nonneg d r (80 + j)))]
    exact big_comb hc n
  have fin' : (((1 + 1 / 2 ^ 8) * firstQ + (1 + 2 ^ 8) * bigQ : ℚ) : ℝ) ≤ ((1 / 2 ^ 230 : ℚ) : ℝ) := by
    exact_mod_cast close_ok
  push_cast at fin'
  calc ∑ j ∈ range n, bK ι d (80 + j)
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

end Mldsa.LawG.At120.VS
