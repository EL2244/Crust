import MoulinTracked.Proof.Lines35.Spec
import Moulin.Proof.Window.GateNumA

open Finset
open scoped Nat

namespace Moulin.Proof.Lines.Noise35

open Moulin.Proof.Window Moulin.Proof.Window.NumA

def tay (x : ℚ) : ℚ := ∑ m ∈ range 30, x ^ m / (m ! : ℚ)
def tayU (x : ℚ) : ℚ := tay x + x ^ 30 * 31 / ((30 ! : ℚ) * 30)

lemma tay_le {x : ℚ} (h0 : 0 ≤ x) : (tay x : ℝ) ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg (x := (x : ℝ)) (by exact_mod_cast h0) 30
  unfold tay; push_cast; exact this

lemma le_tayU {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ (tayU x : ℝ) := by
  have := Real.exp_bound' (x := (x : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) (n := 30) (by norm_num)
  unfold tayU tay; push_cast at this ⊢
  refine this.trans (le_of_eq ?_)
  norm_num

lemma rle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

def lamq : ℚ := 1 / 2610657054720
def cv35 : Fin 11 → ℕ := ![35169901046125, 35155430008313, 35126487966962, 35068604158426, 34952838734651,
  34721325432219, 34258439147933, 33333787853718, 31493414357675, 27882808206866, 21184173587000]
def ct35 : ℕ × ℕ := (12685793914977, 1985080093353)
def loq (i : ℕ) : ℚ := tay (lamq * 2 ^ (31 + i))
def hiq (i : ℕ) : ℚ := tayU (lamq * 2 ^ (31 + i))
def dbq : Fin 11 → ℚ := ![5811 / 1000000000000000000, 131 / 10000000000000000, 4761 / 1000000000000000000, 2203 / 250000000000000000, 3463 / 1000000000000000000, 3217 / 500000000000000000, 1971 / 200000000000000000, 1107 / 1000000000000000000, 1303 / 200000000000000000, 1141 / 100000000000000000, 6963 / 1000000000000000000]
def dtq : ℚ := 2071 / 10000000000000000
def delq : ℚ := 14267 / 50000000000000000
def eFq : ℚ := 477 / 100000000000000000
def cidq : ℚ := 96495609351 / 250000000000000000000000
def xlq : ℚ := 1 / hiq 10 ^ 2
def xhq : ℚ := 1 / loq 10 ^ 2

def digOK (c : ℕ) (i : ℕ) (d : ℚ) : Prop :=
  |(c : ℚ) / 2 ^ 46 * (1 + loq i) - 1| ≤ d ∧ |(c : ℚ) / 2 ^ 46 * (1 + hiq i) - 1| ≤ d ∧
  |(1 - (c : ℚ) / 2 ^ 46) * (1 + 1 / hiq i) - 1| ≤ d ∧ |(1 - (c : ℚ) / 2 ^ 46) * (1 + 1 / loq i) - 1| ≤ d
instance (c i : ℕ) (d : ℚ) : Decidable (digOK c i d) := by unfold digOK; infer_instance

def topOK (c1 c2 : ℕ) (d : ℚ) : Prop :=
  |(1 - (c1 : ℚ) / 2 ^ 46) * (1 + xlq + xlq ^ 2) - 1| ≤ d ∧ |(1 - (c1 : ℚ) / 2 ^ 46) * (1 + xhq + xhq ^ 2) - 1| ≤ d ∧
  |((c1 : ℚ) - c2) / 2 ^ 46 * (1 / xhq + 1 + xlq) - 1| ≤ d ∧ |((c1 : ℚ) - c2) / 2 ^ 46 * (1 / xlq + 1 + xhq) - 1| ≤ d ∧
  |(c2 : ℚ) / 2 ^ 46 * (1 / xhq ^ 2 + 1 / xhq + 1) - 1| ≤ d ∧ |(c2 : ℚ) / 2 ^ 46 * (1 / xlq ^ 2 + 1 / xlq + 1) - 1| ≤ d
instance (c1 c2 : ℕ) (d : ℚ) : Decidable (topOK c1 c2 d) := by unfold topOK; infer_instance

lemma c_dig : ∀ i : Fin 11, digOK (cv35 i) i (dbq i) ∧ cv35 i ≤ 2 ^ 46 ∧ 0 ≤ dbq i ∧ dbq i ≤ 1 ∧ 0 < loq i ∧
    0 ≤ lamq * 2 ^ (31 + i.val) ∧ lamq * 2 ^ (31 + i.val) ≤ 1 := by decide +kernel
lemma c_top : topOK ct35.1 ct35.2 dtq ∧ 0 < xlq := by decide +kernel
lemma c_del : (∏ i, (1 + dbq i)) * (1 + dtq) ≤ 1 + delq ∧ 1 - delq ≤ (∏ i, (1 - dbq i)) * (1 - dtq) := by
  decide +kernel
lemma c_rip : 2 * (4 / 3) * ((lamq + lamq ^ 2) * 2 ^ 31 / 4) ^ 4 ≤ eFq := by decide +kernel
lemma c_cid : (∏ i : Fin 11, (1 - 1 / (1 + hiq i))) * (1 / (1 + xlq + xlq ^ 2)) *
    ((hiq 0 - 1) / lamq / 2 ^ 31) ^ 4 / 2 ^ 31 ≤ cidq := by decide +kernel

variable {τ : Ty} {Q : Par τ} {k : Cst}

lemma brk (hl : k.lam = lamq) (i : Fin 11) :
    (loq i : ℝ) ≤ Real.exp (k.lam * 2 ^ (31 + i.val)) ∧ Real.exp (k.lam * 2 ^ (31 + i.val)) ≤ (hiq i : ℝ) := by
  obtain ⟨-, -, -, -, -, h0, h1⟩ := c_dig i
  have e : k.lam * 2 ^ (31 + i.val) = ((lamq * 2 ^ (31 + i.val) : ℚ) : ℝ) := by rw [hl]; push_cast; rfl
  rw [e]; exact ⟨tay_le h0, le_tayU h0 h1⟩

lemma dig35 (hl : k.lam = lamq) (hd : Q.cdig = cv35) (i : Fin 11) :
    |pR Q i - pI k i| ≤ dbq i * pI k i ∧ |(1 - pR Q i) - (1 - pI k i)| ≤ dbq i * (1 - pI k i) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, hc, -, -, hlo, -⟩ := c_dig i
  have b1 := rle a1; have b2 := rle a2; have b3 := rle a3; have b4 := rle a4
  push_cast at b1 b2 b3 b4
  simp only [pR, pI, hd]
  exact digPair (cv35 i) (by exact_mod_cast hc) (brk hl i) (by exact_mod_cast hlo) b1 b2 b3 b4

lemma brkx (hl : k.lam = lamq) : (xlq : ℝ) ≤ xI k ∧ xI k ≤ (xhq : ℝ) := by
  have hx : xI k = 1 / Real.exp (k.lam * 2 ^ (31 + (10 : Fin 11).val)) ^ 2 := by
    rw [xI, Real.exp_neg, ← Real.exp_nat_mul, one_div (Real.exp _)]
    congr 2; norm_num; ring
  obtain ⟨h1, h2⟩ := brk hl 10
  have h0 : (0 : ℝ) < loq (10 : Fin 11) := by exact_mod_cast (c_dig 10).2.2.2.2.1
  rw [hx]; unfold xlq xhq; push_cast
  exact ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le h2 2),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le h1 2)⟩

lemma top35 (hl : k.lam = lamq) (ht : Q.ctop = ct35) (t : Fin 3) : |tR Q t - tI k t| ≤ dtq * tI k t := by
  obtain ⟨ha, hb⟩ := brkx hl
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, h0⟩ := c_top
  have b1 := rle a1; have b2 := rle a2; have b3 := rle a3; have b4 := rle a4; have b5 := rle a5; have b6 := rle a6
  push_cast at b1 b2 b3 b4 b5 b6
  have ha0 : (0 : ℝ) < xlq := by exact_mod_cast h0
  have hx0 : 0 < xI k := ha0.trans_le ha
  have i1 : 1 / (xhq : ℝ) ≤ 1 / xI k := one_div_le_one_div_of_le hx0 hb
  have i2 : 1 / xI k ≤ 1 / (xlq : ℝ) := one_div_le_one_div_of_le ha0 ha
  have i3 : 1 / (xhq : ℝ) ^ 2 ≤ 1 / xI k ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hb 2)
  have i4 : 1 / xI k ^ 2 ≤ 1 / (xlq : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha0.le ha 2)
  have i5 : (xlq : ℝ) ^ 2 ≤ xI k ^ 2 := pow_le_pow_left₀ ha0.le ha 2
  have i6 : xI k ^ 2 ≤ (xhq : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hb 2
  fin_cases t
  · show |(1 - (Q.ctop.1 : ℝ) / 2 ^ 46) - xI k ^ 0 / (1 + xI k + xI k ^ 2)| ≤ dtq * (xI k ^ 0 / (1 + xI k + xI k ^ 2))
    rw [ht]
    have hco : (0 : ℝ) ≤ 1 - (ct35.1 : ℝ) / 2 ^ 46 := by norm_num [ct35]
    refine rel_of (by positivity) (g := (1 - (ct35.1 : ℝ) / 2 ^ 46) * (1 + xI k + xI k ^ 2)) (by field_simp) ?_
    exact absBetween (mul_le_mul_of_nonneg_left (by linarith) hco) (mul_le_mul_of_nonneg_left (by linarith) hco) b1 b2
  · show |((Q.ctop.1 : ℝ) - Q.ctop.2) / 2 ^ 46 - xI k ^ 1 / (1 + xI k + xI k ^ 2)| ≤
      dtq * (xI k ^ 1 / (1 + xI k + xI k ^ 2))
    rw [ht]
    have hco : (0 : ℝ) ≤ ((ct35.1 : ℝ) - ct35.2) / 2 ^ 46 := by norm_num [ct35]
    refine rel_of (by positivity) (g := ((ct35.1 : ℝ) - ct35.2) / 2 ^ 46 * (1 / xI k + 1 + xI k)) (by field_simp) ?_
    exact absBetween (mul_le_mul_of_nonneg_left (by linarith) hco) (mul_le_mul_of_nonneg_left (by linarith) hco) b3 b4
  · show |(Q.ctop.2 : ℝ) / 2 ^ 46 - xI k ^ 2 / (1 + xI k + xI k ^ 2)| ≤ dtq * (xI k ^ 2 / (1 + xI k + xI k ^ 2))
    rw [ht]
    have hco : (0 : ℝ) ≤ (ct35.2 : ℝ) / 2 ^ 46 := by positivity
    refine rel_of (by positivity) (g := (ct35.2 : ℝ) / 2 ^ 46 * (1 / xI k ^ 2 + 1 / xI k + 1)) (by field_simp) ?_
    exact absBetween (mul_le_mul_of_nonneg_left (by linarith) hco) (mul_le_mul_of_nonneg_left (by linarith) hco) b5 b6

lemma lam_pos18 (hl : k.lam = lamq) : 0 < k.lam ∧ k.lam ≤ 1 := by rw [hl]; norm_num [lamq]

lemma rip35 (hl : k.lam = lamq) : ripB k ≤ eFq := by
  obtain ⟨h0, h1⟩ := lam_pos18 hl
  have e1 := Real.exp_bound' h0.le h1 (n := 2) (by norm_num)
  have e0 : 1 ≤ Real.exp k.lam := Real.one_le_exp h0.le
  have he : Real.exp k.lam - 1 ≤ k.lam + k.lam ^ 2 := by
    simp [Finset.sum_range_succ] at e1; nlinarith
  have hnn : 0 ≤ (Real.exp k.lam - 1) * 2 ^ 31 / 4 := by have := sub_nonneg.2 e0; positivity
  have hc := rle c_rip
  push_cast at hc
  unfold ripB hU
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (b := (k.lam + k.lam ^ 2) * 2 ^ 31 / 4)
    (by linarith) 4) (by norm_num)) ?_
  rw [hl]; exact hc

lemma cid35 (hl : k.lam = lamq) : Cid k ≤ cidq := by
  obtain ⟨hl0, -⟩ := lam_pos18 hl
  obtain ⟨ha, -⟩ := brkx hl
  have ha0 : (0 : ℝ) < xlq := by exact_mod_cast c_top.2
  have hx0 : 0 < xI k := ha0.trans_le ha
  have h1 : Cdig k ≤ (∏ i : Fin 11, (1 - 1 / (1 + (hiq i : ℝ)))) * (1 / (1 + (xlq : ℝ) + (xlq : ℝ) ^ 2)) := by
    unfold Cdig
    have hp : ∀ i : Fin 11, 1 - pI k i ≤ 1 - 1 / (1 + (hiq i : ℝ)) := fun i => by
      unfold pI
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + Real.exp (k.lam * 2 ^ (31 + i.val)))
        (by linarith [(brk hl i).2] : 1 + Real.exp (k.lam * 2 ^ (31 + i.val)) ≤ 1 + (hiq i : ℝ))
      linarith
    refine mul_le_mul (prod_le_prod₀ (fun i _ => one_sub_pI_nn i) fun i _ => hp i) ?_ (by unfold tI; positivity)
      (prod_nonneg fun i _ => (one_sub_pI_nn i).trans (hp i))
    unfold tI
    simp only [Fin.val_zero, pow_zero]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : fh0 k ≤ (((hiq 0 : ℝ) - 1) / lamq / 2 ^ 31) ^ 4 := by
    unfold fh0 hU
    rw [geomE hl0]
    have hE0 : Real.exp (k.lam * ((2 ^ 31 : ℕ) : ℝ)) ≤ (hiq 0 : ℝ) := by
      rw [show ((2 ^ 31 : ℕ) : ℝ) = 2 ^ (31 + (0 : Fin 11).val) by norm_num]
      exact (brk hl 0).2
    have hE1 : 1 ≤ Real.exp (k.lam * ((2 ^ 31 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    have hd : k.lam ≤ Real.exp k.lam - 1 := by have := Real.add_one_le_exp k.lam; linarith
    refine pow_le_pow_left₀ (div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)) ?_ 4
    rw [← hl]
    exact div_le_div_of_nonneg_right (div_le_div₀ (by linarith) (by linarith) hl0 hd) (by norm_num)
  have hc := rle c_cid
  push_cast at hc
  unfold Cid hU
  exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 NumA.fh0_nn (cdig_nn.trans h1)) (by norm_num)).trans hc

lemma eLam35 (hl : k.lam = lamq) : (lamq : ℝ) / (1 + lamq) ≤ 1 - Real.exp (-k.lam) := by
  obtain ⟨hl0, -⟩ := lam_pos18 hl
  have e := Real.add_one_le_exp k.lam
  rw [Real.exp_neg, ← hl]
  have : (Real.exp k.lam)⁻¹ ≤ 1 / (1 + k.lam) := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have : 1 - 1 / (1 + k.lam) = k.lam / (1 + k.lam) := by field_simp; ring
  linarith

end Moulin.Proof.Lines.Noise35
