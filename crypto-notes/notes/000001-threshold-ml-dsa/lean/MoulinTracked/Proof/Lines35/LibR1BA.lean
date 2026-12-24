import MoulinTracked.Proof.Lines35.LibR1C
import Moulin.Proof.Renyi.Chaos
import Moulin.Proof.Renyi.Khin

open MeasureTheory Finset
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

structure PData where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  H : ℕ
  r2 : ℚ

def pPRO : PData := ⟨407345, 0, 268495, 675840, 24 / 25⟩
def avgP (p : PData) (k : ℕ) : ℚ := (p.c0 * eHeq 0 k + p.c1 * eHeq 1 k + p.c2 * eHeq 2 k) / p.H

def dbq2P (p : PData) (k : ℕ) : ℚ := p.r2 ^ k / (k ! : ℚ) * avgP p k ^ 2

noncomputable def dbarP (p : PData) (k : ℕ) : ℝ :=
  if k = 0 then 0 else √(p.r2 : ℝ) ^ k / √(k ! : ℝ) * (avgP p k : ℝ)

lemma dbarP_sq (p : PData) (hr : 0 ≤ p.r2) (k : ℕ) (hk : k ≠ 0) : dbarP p k ^ 2 = (dbq2P p k : ℝ) := by
  unfold dbarP dbq2P
  rw [if_neg hk, mul_pow, div_pow, ← pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm k 2, pow_mul,
    Real.sq_sqrt (by exact_mod_cast hr)]
  push_cast
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hn1_of (p : PData) (hr : 0 ≤ p.r2) (hH0 : 0 < p.H) (hH : Fintype.card ι = p.H) {U : Matrix ι ι ℝ} (hU : Flat U)
    (nk : ℕ → ℚ) (hchk : ∀ k ∈ K1V, dbq2P p k * ((k - 1)‼ : ℚ) / (p.H : ℚ) ^ (k / 2 - 2) ≤ nk k ^ 2) :
    ∀ k ∈ K1V, ∫ y, FrK (dbarP p) U 1 k y ^ 2 ∂(γ ι) ≤ (nk k : ℝ) ^ 2 := by
  intro k hk
  obtain ⟨q, rfl, hq⟩ : ∃ q, k = 2 * q ∧ 2 ≤ q := by
    simp only [K1V, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    exacts [⟨2, rfl, le_rfl⟩, ⟨3, rfl, by norm_num⟩, ⟨4, rfl, by norm_num⟩, ⟨5, rfl, by norm_num⟩,
      ⟨6, rfl, by norm_num⟩]
  have hHp : (0 : ℝ) < p.H := by exact_mod_cast hH0
  set β : ℝ := ((2 * q - 1)‼ : ℝ) * (1 / (p.H : ℝ)) ^ q with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h := (l2S0 ι).main (dbarP p) U 1 (2 * q) β (by simp [dbarP]) hU.orth hβ0 fun S hS => by
    have := Khin.beta_le_of_le hU S (p := q) (by omega) le_rfl
    rw [hS, hH] at this
    simpa [hβ] using this
  rw [aRK_one, dbarP_sq p hr _ (by omega), hH, Nat.choose_one_right] at h
  refine h.trans ?_
  have hc := (Rat.cast_le (K := ℝ)).2 (hchk (2 * q) hk)
  push_cast at hc
  have hqq : (0 : ℝ) ≤ (dbq2P p (2 * q) : ℝ) := by
    have : (0 : ℚ) ≤ dbq2P p (2 * q) := by
      unfold dbq2P
      have : (0 : ℚ) ≤ p.r2 ^ (2 * q) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      positivity
    exact_mod_cast this
  calc (p.H : ℝ) * (dbq2P p (2 * q) : ℝ) * min 1 ((p.H : ℝ) * β)
      ≤ (p.H : ℝ) * (dbq2P p (2 * q) : ℝ) * ((p.H : ℝ) * β) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (dbq2P p (2 * q) : ℝ) * ((2 * q - 1)‼ : ℝ) / (p.H : ℝ) ^ (2 * q / 2 - 2) := by
        rw [hβ, show 2 * q / 2 - 2 = q - 2 by omega]
        have : (p.H : ℝ) ^ q = (p.H : ℝ) ^ (q - 2) * (p.H : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [one_div_pow, this]
        field_simp
    _ ≤ _ := hc

def nkPRO (k : ℕ) : ℚ :=
  if k = 4 then (26870074 / 2 ^ 65 : ℚ) else
  if k = 6 then (27228754 / 2 ^ 56 : ℚ) else
  if k = 8 then (32326162 / 2 ^ 56 : ℚ) else
  if k = 10 then (31516865 / 2 ^ 67 : ℚ) else
  if k = 12 then (28175143 / 2 ^ 79 : ℚ) else 0

theorem n1_chkPRO : ∀ k ∈ K1V, dbq2P pPRO k * ((k - 1)‼ : ℚ) / 675840 ^ (k / 2 - 2) ≤ nkPRO k ^ 2 := by
  decide +kernel

theorem hn1_PRO (hH : Fintype.card ι = 675840) {U : Matrix ι ι ℝ} (hU : Flat U) :
    ∀ k ∈ K1V, ∫ y, FrK (dbarP pPRO) U 1 k y ^ 2 ∂(γ ι) ≤ (nkPRO k : ℝ) ^ 2 :=
  hn1_of pPRO (by norm_num [pPRO]) (by norm_num [pPRO]) hH hU (nkPRO) (n1_chkPRO)

end MoulinTracked.Proof.Signs35.R1
