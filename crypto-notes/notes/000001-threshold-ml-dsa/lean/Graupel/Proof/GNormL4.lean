import Graupel.Proof.GNormA1
import Graupel.Proof.GNormA2
import Graupel.Proof.GNormA3
import Graupel.Proof.Rejection.Chaos
import Graupel.Proof.Rejection.Khin
import Graupel.Proof.Rejection.LpMain
import Graupel.Proof.Rejection.NumKapAll
import Graupel.Proof.Rejection.NumL4
import Graupel.Proof.Rejection.NumL4Base
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.At120.Hl4

lemma val_nonneg (t : ℕ × ℕ) : 0 ≤ val t := by unfold val; positivity
lemma g2_nonneg (L : List (List (ℕ × ℕ))) (r i : ℕ) : 0 ≤ g2 L r i := val_nonneg _

variable {d : ℕ → ℝ}

lemma low (hd : DBH d) (k : ℕ) (hk : k < 4) : d k = 0 := by
  interval_cases k
  exacts [hd.d0, hd.odd 1 (by decide), hd.d2, hd.odd 3 (by decide)]

lemma ubq_nonneg (j : ℕ) : 0 ≤ ubq j := by unfold ubq; positivity

lemma d_le (hd : DBH d) (i : ℕ) (hi : i ≤ 40) : d (2 * i) ^ 2 ≤ (ubq i : ℝ) := by
  rcases Nat.lt_or_ge i 2 with h | h
  · rw [low hd _ (by omega)]
    simpa using (by exact_mod_cast ubq_nonneg i : (0 : ℝ) ≤ ubq i)
  · exact hd.le i h hi

lemma a_le (hd : DBH d) (r : ℕ) (hr : r ≤ 20) : ∀ j, j ≤ 40 → aRK d r (2 * j) ≤ (g2 aT r j : ℝ) := by
  induction r with
  | zero =>
    intro j _
    rw [Num.L4.aRK_zero]
    split_ifs with h
    · obtain rfl : j = 0 := by omega
      exact_mod_cast aOK.1
    · exact_mod_cast g2_nonneg _ _ _
  | succ r ih =>
    intro j hj
    have h := aOK.2 r (mem_range.2 (by omega)) j (mem_range.2 (by omega))
    have h' : ∑ i ∈ range (j + 1), (ubq i : ℝ) * (g2 aT r (j - i) : ℝ) ≤ (g2 aT (r + 1) j : ℝ) := by
      exact_mod_cast h
    rw [Num.L4.aRK_succ, Num.L4.sum_even _ (fun k hk => by rw [hd.odd k hk]; simp)]
    refine le_trans (sum_le_sum fun i hi => ?_) h'
    have hi' := mem_range.1 hi
    rw [show 2 * j - 2 * i = 2 * (j - i) by omega]
    exact mul_le_mul (d_le hd i (by omega)) (ih (by omega) _ (by omega)) (Num.L4.aRK_nonneg _ _ _)
      ((sq_nonneg _).trans (d_le hd i (by omega)))

lemma expDom {p J R : ℕ} {kk : List (ℕ × ℕ)} {eT : List (List (ℕ × ℕ))} (hk : KOK p J kk)
    (he : EOK J R kk eT) {r j : ℕ} (hr : r ∈ Icc 1 R) (hj : j ≤ J) :
    ExpDom (((20480 : ℕ) : ℝ) / r) (fun m => (Num.k2 p m : ℝ)) (fun D => (g2 eT r D : ℝ)) j := by
  refine ⟨by beta_reduce; exact_mod_cast (he r hr).1,
    fun D => by beta_reduce; exact_mod_cast g2_nonneg _ _ _, fun D h1 h2 => ?_⟩
  have h := (he r hr).2 D (mem_Icc.2 ⟨h1, h2.trans hj⟩)
  have hq : (20480 / r : ℚ) * ∑ m ∈ Icc 2 D, (m : ℚ) * Num.k2 p m / ((2 * m)! : ℚ) * g2 eT r (D - m)
      ≤ D * g2 eT r D := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by positivity)) h
    exact mul_le_mul_of_nonneg_right
      (hk m (mem_Icc.2 ⟨(mem_Icc.1 hm).1, (mem_Icc.1 hm).2.trans (h2.trans hj)⟩)) (g2_nonneg _ _ _)
  have hq' := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at hq' ⊢
  exact hq'

lemma B4_cast (p r j : ℕ) (E : ℕ → ℚ) :
    B4 ((r : ℝ) / ((20480 : ℕ) : ℝ)) (fun m => (Num.k2 p m : ℝ)) (fun K => (bq r (K / 2) : ℝ))
      (fun D => (E D : ℝ)) j = (B4q p r E j : ℝ) := by
  unfold B4 B4q
  push_cast
  refine sum_congr rfl fun D _ => ?_
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  simp [Num.k2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}

lemma beta_le (hH : Fintype.card ι = 20480) (hU : Flat U) (S : Finset ι) (j : ℕ) :
    betaS U S (2 * j) ≤ (bq S.card (2 * j / 2) : ℝ) := by
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  unfold bq
  split_ifs with h
  · simpa using Khin.betaLeOne U hU S (2 * j)
  · have := Khin.khintchine U hU S j (by omega)
    rw [hH] at this
    push_cast at this ⊢
    exact this

lemma piece (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) {p J R : ℕ}
    (hp : p ∈ ({6, 12, 30} : Finset ℕ))
    {kk : List (ℕ × ℕ)} {eT sT : List (List (ℕ × ℕ))} {T : Finset (ℕ × ℕ)} (hk : KOK p J kk)
    (he : EOK J R kk eT) (hs : SOK p T eT sT) (hR : R ≤ 20) (hJ : J ≤ 31)
    (hT : ∀ x ∈ T, x.1 ∈ Icc 1 R ∧ x.2 ≤ J) :
    nrm (gaussian ι) p (fun y => ∑ x ∈ T, FrK d U x.1 (2 * x.2) y) ≤ (tot T sT : ℝ) := by
  have hp1 : 1 ≤ p := by
    simp only [mem_insert, mem_singleton] at hp; omega
  have hW := wickS0 ι
  have hL := l2S0 ι
  have h4 := l4S0 ι
  have hE := Num.even3 ι evenTensor
  refine (Num.L4.nrm_sum_le (gaussian ι) p hp1 T (fun x => FrK d U x.1 (2 * x.2)) fun x _ => by
    rw [hL.FrK_eq d U _ _ hU.orth]; exact hW.memLp _ _).trans ?_
  unfold tot
  rw [Rat.cast_sum]
  simp only [Rat.cast_mul, Rat.cast_natCast]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hr, hj⟩ := hT x hx
  have hm := h4.main d U x.1 x.2 p 31 (fun m => (Num.k2 p m : ℝ)) (fun K => (bq x.1 (K / 2) : ℝ))
    (fun D => (g2 eT x.1 D : ℝ)) hU (mem_Icc.1 hr).1 hp1 (hj.trans hJ) (by simp [Num.k2])
    (fun m => by exact_mod_cast Num.L4.k2_nonneg hp1 m) (hE p hp)
    (fun S hS j _ => hS ▸ beta_le hH hU S j)
    (by rw [hH]; exact expDom hk he hr hj)
  rw [hH, B4_cast, Nat.choose_eq_descFactorial_div_factorial] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hs' : (g2 aT x.1 x.2 : ℝ) * (B4q p x.1 (g2 eT x.1) x.2 : ℝ) ≤ (g2 sT x.1 x.2 : ℝ) ^ 2 := by
    exact_mod_cast hs x hx
  have hB : (0 : ℚ) ≤ B4q p x.1 (g2 eT x.1) x.2 := by
    refine sum_nonneg fun D _ => ?_
    have := g2_nonneg eT x.1 D
    have : 0 ≤ Num.k1 p := by unfold Num.k1; split_ifs <;> norm_num
    have : 0 ≤ bq x.1 (x.2 - D) := by unfold bq; split_ifs <;> positivity
    positivity
  refine Real.sqrt_le_iff.2 ⟨by exact_mod_cast g2_nonneg _ _ _, le_trans ?_ hs'⟩
  exact mul_le_mul_of_nonneg_right (a_le hd _ ((mem_Icc.1 hr).2.trans hR) _ (by omega))
    (by exact_mod_cast hB)

lemma vanish (hU : Flat U) (hd : DBH d) (y : ι → ℝ) (r K : ℕ)
    (h : Odd K ∨ K < 4 * r) : FrK d U r K y = 0 := by
  rcases h with h | h
  · rw [(l4S0 ι).odd d U r K hU.orth h]; rfl
  · rw [Num.L4.FrK_low (low hd) U h]; rfl

theorem p30 (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) :
    nrm (gaussian ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 7 := by
  have e : Num.P20 d U = fun y => ∑ x ∈ Num.L4.T30, FrK d U x.1 (2 * x.2) y := by
    funext y
    rw [← Num.L4.reindex (fun r K => FrK d U r K y) ({1} ×ˢ range 19) Num.L4.T30 (vanish hU hd y)
      (by simp only [Num.L4.T30, mem_filter, mem_product, mem_Icc, mem_range, mem_singleton]; omega)
      (by simp only [Num.L4.T30, mem_filter, mem_product, mem_Icc, mem_range, mem_singleton]; omega),
      sum_product, sum_singleton]
    rfl
  have h := piece hH hU hd (p := 30) (by simp) kOK30 eOK30 sOK30 (by norm_num) (by norm_num)
    (by simp only [Num.L4.T30, mem_filter, mem_product, mem_Icc, mem_range]; omega)
  have ht : (tot Num.L4.T30 sT30 : ℝ) ≤ 1 / 2 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).2 tot30
    push_cast at this
    exact this
  rw [e]
  exact_mod_cast h.trans ht

theorem p12 (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) :
    nrm (gaussian ι) 12 (Num.P12 d U) ≤ 1 / 2 ^ 21 := by
  have e : Num.P12 d U = fun y => ∑ x ∈ Num.L4.T12, FrK d U x.1 (2 * x.2) y := by
    funext y
    rw [← Num.L4.reindex (fun r K => FrK d U r K y) (Icc 2 20480 ×ˢ range 33 ∪ {1} ×ˢ Ico 19 33)
      Num.L4.T12 (vanish hU hd y)
      (by simp only [Num.L4.T12, mem_filter, mem_union, mem_product, mem_Icc, mem_Ico, mem_range,
        mem_singleton]; omega)
      (by simp only [Num.L4.T12, mem_filter, mem_union, mem_product, mem_Icc, mem_Ico, mem_range,
        mem_singleton]; omega),
      sum_union (by
        simp only [disjoint_left, mem_product, mem_Icc, mem_singleton]; omega),
      sum_product_right, sum_product, sum_singleton]
    simp only [Num.P12, Num.G2, hH]
  have h := piece hH hU hd (p := 12) (by simp) kOK12 eOK12 sOK12 (by norm_num) (by norm_num)
    (by simp only [Num.L4.T12, mem_filter, mem_product, mem_Icc, mem_range]; omega)
  have ht : (tot Num.L4.T12 sT12 : ℝ) ≤ 1 / 2 ^ 21 := by
    have := (Rat.cast_le (K := ℝ)).2 tot12
    push_cast at this
    exact this
  rw [e]
  exact_mod_cast h.trans ht

theorem p6 (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) :
    nrm (gaussian ι) 6 (Num.P6 d U) ≤ 1 / 2 ^ 41 := by
  have e : Num.P6 d U = fun y => ∑ x ∈ Num.L4.T6, FrK d U x.1 (2 * x.2) y := by
    funext y
    rw [← Num.L4.reindex (fun r K => FrK d U r K y) (Icc 1 20480 ×ˢ Ico 33 64) Num.L4.T6
      (vanish hU hd y)
      (by simp only [Num.L4.T6, mem_filter, mem_product, mem_Icc, mem_Ico]; omega)
      (by simp only [Num.L4.T6, mem_filter, mem_product, mem_Icc, mem_Ico]; omega), sum_product_right]
    simp only [Num.P6, GK, hH]
  have h := piece hH hU hd (p := 6) (by simp) kOK6 eOK6 sOK6 (by norm_num) (by norm_num)
    (by simp only [Num.L4.T6, mem_filter, mem_product, mem_Icc]; omega)
  have ht : (tot Num.L4.T6 sT6 : ℝ) ≤ 1 / 2 ^ 41 := by
    have := (Rat.cast_le (K := ℝ)).2 tot6
    push_cast at this
    exact this
  rw [e]
  exact_mod_cast h.trans ht

end Mldsa.LawG.At120.Hl4
