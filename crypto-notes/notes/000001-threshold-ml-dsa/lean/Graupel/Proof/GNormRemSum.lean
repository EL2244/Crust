import Graupel.Proof.GNormRemBlock2
import Graupel.Proof.GNormRemChk0
import Graupel.Proof.GNormRemChk1
import Graupel.Proof.GNormRemChk2
import Graupel.Proof.GNormRemChk3
import Graupel.Proof.GNormRemChk4
import Graupel.Proof.GNormRemChk5
import Graupel.Proof.GNormRemChk6
import Graupel.Proof.GNormRemChk7
open Graupel.Rejection.Abstract

open MeasureTheory Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma lo0 : lo 0 = 80 := rfl
lemma lo1 : lo 1 = 96 := rfl
lemma lo2 : lo 2 = 112 := rfl
lemma lo3 : lo 3 = 128 := rfl
lemma lo4 : lo 4 = 160 := rfl
lemma lo5 : lo 5 = 200 := rfl
lemma lo6 : lo 6 = 256 := rfl
lemma lo7 : lo 7 = 320 := rfl
lemma lo8 : lo 8 = 400 := rfl
lemma lo9 : lo 9 = 512 := rfl
lemma lo10 : lo 10 = 800 := rfl
lemma lo11 : lo 11 = 1280 := rfl
lemma lo12 : lo 12 = 2048 := rfl
lemma lo13 : lo 13 = 4096 := rfl
lemma lo14 : lo 14 = 8192 := rfl
lemma lo15 : lo 15 = 16384 := rfl
lemma lo16 : lo 16 = 32768 := rfl
lemma hi0 : hi 0 = 96 := rfl
lemma hi1 : hi 1 = 112 := rfl
lemma hi2 : hi 2 = 128 := rfl
lemma hi3 : hi 3 = 160 := rfl
lemma hi4 : hi 4 = 200 := rfl
lemma hi5 : hi 5 = 256 := rfl
lemma hi6 : hi 6 = 320 := rfl
lemma hi7 : hi 7 = 400 := rfl
lemma hi8 : hi 8 = 512 := rfl
lemma hi9 : hi 9 = 800 := rfl
lemma hi10 : hi 10 = 1280 := rfl
lemma hi11 : hi 11 = 2048 := rfl
lemma hi12 : hi 12 = 4096 := rfl
lemma hi13 : hi 13 = 8192 := rfl
lemma hi14 : hi 14 = 16384 := rfl
lemma hi15 : hi 15 = 32768 := rfl
lemma hi16 : hi 16 = 0 := rfl

lemma exists_block (K : ℕ) (h : 80 ≤ K) : ∃ b < nb, lo b ≤ K ∧ (hi b = 0 ∨ K < hi b) := by
  by_contra hc
  push Not at hc
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  have h6 := hc 6 (by decide)
  have h7 := hc 7 (by decide)
  have h8 := hc 8 (by decide)
  have h9 := hc 9 (by decide)
  have h10 := hc 10 (by decide)
  have h11 := hc 11 (by decide)
  have h12 := hc 12 (by decide)
  have h13 := hc 13 (by decide)
  have h14 := hc 14 (by decide)
  have h15 := hc 15 (by decide)
  have h16 := hc 16 (by decide)
  simp only [lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4, lo5, hi5, lo6, hi6, lo7, hi7, lo8, hi8, lo9, hi9, lo10, hi10, lo11, hi11, lo12, hi12, lo13, hi13, lo14, hi14, lo15, hi15, lo16, hi16] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  omega

lemma okR_all (r : ℕ) (h1 : 1 ≤ r) (h80 : r ≤ 80) :
    okS r = true ∧ ∀ b < nb, okB r b = true ∧ okZ r b = true := by
  have h : ∀ k < 8, okR (10 * k) 10 = true := by
    intro k hk
    interval_cases k
    exacts [okR0, okR1, okR2, okR3, okR4, okR5, okR6, okR7]
  have hk := h ((r - 1) / 10) (by omega)
  unfold okR at hk
  rw [List.all_eq_true] at hk
  have := hk ((r - 1) % 10) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [show 10 * ((r - 1) / 10) + (r - 1) % 10 + 1 = r by omega] at this
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  exact ⟨this.1, fun b hb => this.2 b hb⟩

theorem sum_r {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (r : ℕ) (h1 : 1 ≤ r) (h80 : r ≤ 80)
    (n : ℕ) : ∑ j ∈ range n, ∫ y, FrK d U r (80 + j) y ^ 2 ∂(gaussian ι) ≤ ((Sq r : ℚ) : ℝ) := by
  obtain ⟨hS, hBZ⟩ := okR_all r h1 h80
  set f : ℕ → ℝ := fun K => ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι)
  set Ks : Finset ℕ := (range n).map ⟨fun j => 80 + j, fun a b h => by simpa using h⟩
  have e1 : ∑ j ∈ range n, f (80 + j) = ∑ K ∈ Ks, f K := by rw [sum_map]; rfl
  have hKs : ∀ K ∈ Ks, 80 ≤ K := fun K hK => by
    simp only [Ks, mem_map, mem_range] at hK
    obtain ⟨j, -, rfl⟩ := hK
    show 80 ≤ 80 + j; omega
  have hf0 : ∀ K, 0 ≤ f K := fun K => integral_nonneg fun y => sq_nonneg _
  have e2 : ∑ K ∈ Ks, f K ≤
      ∑ b ∈ range nb, ∑ K ∈ Ks with (lo b ≤ K ∧ (hi b = 0 ∨ K < hi b)), f K := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun K hK => ?_
    obtain ⟨b, hb, hP⟩ := exists_block K (hKs K hK)
    have := single_le_sum (f := fun b => if lo b ≤ K ∧ (hi b = 0 ∨ K < hi b) then f K else 0)
      (fun b _ => by split_ifs <;> simp [hf0]) (mem_range.2 hb)
    simpa [hP] using this
  have e3 : ∀ b ∈ range nb, ∑ K ∈ Ks with (lo b ≤ K ∧ (hi b = 0 ∨ K < hi b)), f K ≤
      ((termQ r b : ℚ) : ℝ) := by
    intro b hb
    obtain ⟨hB, hZ⟩ := hBZ b (mem_range.1 hb)
    exact block_sq hc r b h1 hB hZ _ fun K hK => (mem_filter.1 hK).2
  have hS' : ∑ b ∈ range nb, termQ r b ≤ Sq r := by
    have := hS
    simp only [okS, decide_eq_true_eq] at this
    rwa [list_sum_range] at this
  calc ∑ j ∈ range n, ∫ y, FrK d U r (80 + j) y ^ 2 ∂(gaussian ι) = ∑ K ∈ Ks, f K := e1
    _ ≤ _ := e2
    _ ≤ ∑ b ∈ range nb, ((termQ r b : ℚ) : ℝ) := sum_le_sum e3
    _ ≤ ((Sq r : ℚ) : ℝ) := by exact_mod_cast hS'

end Mldsa.LawG.At120.Hrem
