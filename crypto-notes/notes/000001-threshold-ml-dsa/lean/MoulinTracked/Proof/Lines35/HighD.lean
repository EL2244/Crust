import MoulinTracked.Proof.Lines35.HighC
import MoulinTracked.Proof.Lines35.KernGen
import MoulinTracked.Proof.Signs.MhE4

open MeasureTheory Finset
open scoped Classical Nat

namespace MoulinTracked.Proof.Lines35.High

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma dl_sq (l : Fin H) {k : ℕ} (hk : k ≤ 52) : Gen.dl lines rho l k ^ 2 ≤ Tab.dq k := by
  unfold Gen.dl
  split_ifs with h
  · rw [h, Tab.c_d.1]; simp
  · rw [← dm_sq hk, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Zero.line_le hk).le l k (by omega) le_rfl) 2

lemma c_nu0 : ∑ k ∈ range 13, (2 / 5 : ℚ) ^ k * Tab.dq k + (2 / 5) ^ 13 * (980 / 2 ^ 40) ≤ nu0 := by decide +kernel

lemma cut_sum {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (n N : ℕ) :
    ∑ k ∈ range N, x ^ k * c k ≤ x ^ n * ∑ k ∈ range (n + N), c k + ∑ k ∈ range n, (x ^ k - x ^ n) * c k := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left N n)) fun k _ _ => by
    have := hc k; positivity).trans ?_
  rw [sum_range_add, sum_range_add, mul_add, mul_sum, mul_sum, add_right_comm, ← sum_add_distrib]
  refine add_le_add (le_of_eq (sum_congr rfl fun k _ => by ring)) (sum_le_sum fun k _ => ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right _ _)) (hc _)

lemma line_ok : LineOK lines rho (2 / 5) nu0 nu1 (nHat (2 / 5)) (nT (24 / 25)) where
  x0 := by norm_num
  low l k hk := by
    have h := dl_sq l (k := k) (by omega)
    have z : Tab.dq k = 0 := by
      obtain ⟨a, b, c, d, -⟩ := Tab.c_d
      interval_cases k <;> assumption
    rw [z, Rat.cast_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  hn0 l T N := by
    refine (cut_sum (by norm_num) (by norm_num) _ (fun k => sq_nonneg _) 4 N).trans (add_le_add_left ?_ _)
    have := Kern.bessel zero_le_one le_rfl l T (range (4 + N))
    simp only [one_pow, one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  hn1 l T N := by simpa using Kern.bessel zero_le_one le_rfl l T (range N)
  hν0 l N := by
    have e := rc c_nu0
    push_cast at e
    refine (cut_sum (by norm_num) (by norm_num) _ (fun k => sq_nonneg _) 13 N).trans (le_trans ?_ e)
    rw [add_comm]
    refine add_le_add (sum_le_sum fun k hk => ?_)
      (mul_le_mul_of_nonneg_left (Zero.line_X (Zero.typ l) rho_sq _) (by positivity))
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (dl_sq l (by have := mem_range.1 hk; omega)) (by positivity))
  hν1 l N := by simpa [nu1] using Zero.line_X (Zero.typ l) rho_sq N
  p0 := by norm_num [nu0]
  p1 := by norm_num [nu1]
  small := by rw [Zero.card_H]; norm_num [nu1]

noncomputable def deg (K : ℕ) : ℝ := ∑ A, law.u A * ∫ y, wick (projK (law.S A) rho K) y ^ 2 ∂(γ (Fin H))

lemma wick0 (y : Fin H → ℝ) : wick (0 : MP (Fin H)) y = 0 := by
  have := (wickS0 (Fin H)).smul 0 0 y
  rwa [zero_smul, zero_mul] at this

lemma deg_zero {K : ℕ} (hK : K = 2 ∨ Odd K) : deg K = 0 := sum_eq_zero fun A _ => by
  have z : projK (law.S A) rho K = 0 := by
    rw [law_eq, lines_eq]; exact low_deg_zero rho_pos.ne' hK V A V_flat.orth
  rw [z]; simp only [wick0]; simp

lemma deg_eq (K : ℕ) : deg K = ∑ S ∈ EvN lines, ∫ y, GS lines V rho S K y ^ 2 ∂(γ (Fin H)) +
    ∫ y, wick (projK ind rho K) y ^ 2 ∂(γ (Fin H)) := by
  have e := two_columns lines V rho K 0
  simp only [sub_zero] at e
  rw [← gamma_sq lines V_flat.orth rho_pos.ne', ← e, deg, law_eq]

lemma rem_proj (A : Signs) (y : Fin H → ℝ) :
    rem A y = (law.S A).F rho y - 1 - ∑ K ∈ evens 4 52, wick (projK (law.S A) rho K) y := by
  have h1 : ∀ K ∈ evens 4 52, wick (projK (law.S A) rho K) y = rho ^ K * lowDeg K A y + (row 1 K y + rows2 K y) :=
    fun K hK => by
      have g := gamma_deg A K y
      rw [(wickS0 (Fin H)).sub, zero_deg (by have := (mem_Icc.1 (mem_filter.1 hK).1).1; omega)] at g
      linarith
  rw [rem_eq, sum_congr rfl h1, sum_add_distrib, high, above52, base52, low_sum, F]
  ring

lemma sub_le {gA gB : ℝ} (hA : genW (nT (24 / 25)) (27 / 25) ≤ gA) (hB : genW (nHat (2 / 5)) (7 / 2) ≤ gB)
    {s : Finset ℕ} (hs : ∀ K ∈ s, 54 ≤ K ∧ Even K) :
    ∑ K ∈ s, ∑ S ∈ EvN lines, ∫ y, GS lines V rho S K y ^ 2 ∂(γ (Fin H)) ≤ 1 / 2 ^ 244 * gB + 1 / 2 ^ 387 * gA :=
  (all_sub V_flat.orth line_ok (w0 := 7 / 2) (w1 := 27 / 25) (a0 := 1 / 2 ^ 244) (a1 := 1 / 2 ^ 387)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (rows V_flat Zero.card_H) hs).trans
    (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) (mul_le_mul_of_nonneg_left hA (by positivity)))

lemma ind_le {s : Finset ℕ} (hs : ∀ K ∈ s, 54 ≤ K ∧ Even K) :
    ∑ K ∈ s, ∫ y, wick (projK ind rho K) y ^ 2 ∂(γ (Fin H)) ≤ (1 / 2 ^ 118) ^ 2 := by
  have g2 := Zero.degs_le lines rho V_flat rho_pos.ne' (fun a n => Zero.line_X (Zero.typ a) rho_sq n) (by norm_num)
    (by rw [Zero.card_H]; norm_num) 17 _ fun K hK => (hs K hK).1
  rw [Zero.tail_eq] at g2
  refine g2.trans ((rcl Zero.c_tail).le.trans_eq ?_)
  push_cast
  rfl

lemma out_le {B : ℝ} (hB : ∀ s : Finset ℕ, (∀ K ∈ s, 54 ≤ K ∧ Even K) → ∑ K ∈ s, deg K ≤ B) (s : Finset ℕ)
    (hs : ∀ K ∈ s, K ∉ insert 0 (evens 4 52)) : ∑ K ∈ s, (if K ∈ evens 4 52 then 0 else deg K) ≤ B := by
  rw [sum_congr rfl fun K hK => if_neg fun h => hs K hK (mem_insert_of_mem h),
    ← sum_filter_add_sum_filter_not s (fun K => 54 ≤ K ∧ Even K),
    sum_eq_zero (s := s.filter fun K => ¬ (54 ≤ K ∧ Even K)) fun K hK => deg_zero ?_, add_zero]
  · exact hB _ fun K hK => (mem_filter.1 hK).2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hK
    have h3 := hs K h1
    simp only [mem_insert, evens, mem_filter, mem_Icc, not_or, not_and] at h2 h3
    rcases Nat.even_or_odd K with he | ho
    · left
      have h4 : ¬ 54 ≤ K := fun h => h2 h he
      obtain ⟨j, hj⟩ := he
      by_contra hne
      exact h3.2 ⟨by omega, by omega⟩ ⟨j, hj⟩
    · exact Or.inr ho

lemma out_gen {ι Ξ 𝔄 : Type} [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype 𝔄] [MeasurableSpace 𝔄] (W : PSrc 𝔄 Ξ ι)
    {ρ B C : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (T : Finset ℕ) (hT : 0 ∉ T) (b : ℕ → ℝ)
    (hb : ∀ K, ∑ x, W.u x * ∫ u, wick (projK (W.S x) ρ K) u ^ 2 ∂(γ ι) = b K)
    (hB : ∀ s : Finset ℕ, (∀ K ∈ s, K ∉ insert 0 T) → ∑ K ∈ s, (if K ∈ T then 0 else b K) ≤ B) (b0 : 0 ≤ C) (hC : B < C) :
    ∑ x, W.u x * ∫ u, ((W.S x).F ρ u - 1 - ∑ K ∈ T, wick (projK (W.S x) ρ K) u) ^ 2 ∂(γ ι) ≤ C := by
  have w0 : ∀ y : ι → ℝ, wick (0 : MP ι) y = 0 := fun y => by
    have := (wickS0 ι).smul 0 0 y
    rwa [zero_smul, zero_mul] at this
  obtain ⟨n, -, h2, h3⟩ := hNA_avg W (NA := √C) (B := B) h0 h1 T hT (fun A K => projK (W.S A) ρ K)
    (fun A K _ => projK_hom _ ρ K) (fun K => if K ∈ T then 0 else b K)
    (fun K hK => by simp [w0, if_pos hK]) (fun K hK => by rw [hb, if_neg fun h => hK (mem_insert_of_mem h)]) hB
    (by rw [sum_eq_zero fun K hK => if_pos hK, zero_add, Real.sq_sqrt b0]; exact hC)
  rw [Real.sq_sqrt b0] at h3
  exact (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h2 A) (W.u_nonneg A)).trans h3

lemma rem_le {B C : ℝ} (hB : ∀ s : Finset ℕ, (∀ K ∈ s, 54 ≤ K ∧ Even K) → ∑ K ∈ s, deg K ≤ B) (hC : B < C) :
    moment 2 rem ≤ C := by
  have b0 : 0 ≤ B := by have := hB ∅ (fun K hK => absurd hK (notMem_empty K)); rwa [sum_empty] at this
  rw [show rem = fun A y => (law.S A).F rho y - 1 - ∑ K ∈ evens 4 52, wick (projK (law.S A) rho K) y from
    funext fun A => funext fun y => rem_proj A y]
  exact out_gen law rho_pos rho_lt (evens 4 52) (by decide) deg (fun K => by rw [deg]) (out_le hB) (b0.trans hC.le) hC

theorem rem_lt {gA gB : ℝ} {N : ℚ} (hA : genW (nT (24 / 25)) (27 / 25) ≤ gA) (hB : genW (nHat (2 / 5)) (7 / 2) ≤ gB)
    (hN : 1 / 2 ^ 244 * gB + 1 / 2 ^ 387 * gA + (1 / 2 ^ 118) ^ 2 < (N : ℝ) ^ 2) : NormLt rem 2 N := by
  obtain ⟨C, h1, h2⟩ := exists_between hN
  refine (rem_le (fun s hs => ?_) h1).trans_lt h2
  rw [sum_congr rfl fun K _ => deg_eq K, sum_add_distrib]
  exact add_le_add (sub_le hA hB hs) (ind_le hs)

theorem high_lt {N M : ℚ} (h : NormLt rem 2 N) (hN : 0 < N) (hM : N + 1 / 2 ^ 118 ≤ M) : NormLt high 2 M := by
  have e : high = fun A y => rem A y + -above52 y := funext fun A => funext fun y => by rw [rem_eq]; ring
  have t : ∀ A, Tame (rem A) := fun A => by
    rw [show rem A = fun y => high A y + above52 y from funext fun y => rem_eq A y]
    exact (tame_high A).add tame_above52
  rw [e]
  refine NormLt.add t (fun _ => tame_above52.neg) hN (by norm_num) h ?_ hM
  have := Zero.above_52
  unfold NormLt moment at this ⊢
  simpa only [even_two.neg_pow] using this

end MoulinTracked.Proof.Lines35.High
