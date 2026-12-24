import LookupBox.SegmentedCode
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The segmented code, regular form: a bound free of R on large supports (sampling without replacement), and the rows of the tables. -/
open Finset
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace LookupBox.SegmentedCode
open BoxByteCode
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c d : ℕ} {Rw : Type*} [Fintype Rw] [DecidableEq Rw] {m : ℕ}

/-- E prod t(pi r) <= (mean t)^a for t >= 0. -/
theorem mac (ρ : ι ↪ Rw) (t : Rw → ℝ) (ht : ∀ x, 0 ≤ t x) (A : Finset ι) :
    (∑ π : Equiv.Perm Rw, ∏ r ∈ A, t (π (ρ r))) * Fintype.card Rw ^ #A ≤ Fintype.card (Equiv.Perm Rw) * (∑ x, t x) ^ #A := by
  have sw (B : Finset ι) (x y) (hx : ∀ r ∈ B, ρ r ≠ x) (hy : ∀ r ∈ B, ρ r ≠ y) (G : ℝ → ℝ) :
      ∑ π : Equiv.Perm Rw, G (t (π x)) * ∏ r ∈ B, t (π (ρ r)) = ∑ π : Equiv.Perm Rw, G (t (π y)) * ∏ r ∈ B, t (π (ρ r)) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun π => by
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact congrArg _ (prod_congr rfl fun r m => by rw [Equiv.swap_apply_of_ne_of_ne (hx r m) (hy r m)])
  induction A using Finset.induction with
  | empty => simp
  | insert r0 A n ih =>
    have n0 (r) (m : r ∈ A) : ρ r ≠ ρ r0 := fun e => n (ρ.injective e ▸ m)
    have each (x : Rw) : ∑ π : Equiv.Perm Rw, t (π (ρ r0)) * ∏ r ∈ A, t (π (ρ r)) ≤ ∑ π : Equiv.Perm Rw, t (π x) * ∏ r ∈ A, t (π (ρ r)) := by
      by_cases hx : ∃ r ∈ A, ρ r = x
      · obtain ⟨r1, m1, rfl⟩ := hx
        have s := sw (A.erase r1) (ρ r1) (ρ r0) (fun r m e => ne_of_mem_erase m (ρ.injective e)) (fun r m => n0 r (mem_of_mem_erase m)) fun z => z * z
        simp only [← mul_prod_erase A _ m1, ← mul_assoc]
        refine le_of_mul_le_mul_left ?_ two_pos
        nth_rewrite 2 [two_mul]
        nth_rewrite 1 [s]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun π _ => ?_
        nlinarith [mul_nonneg (sq_nonneg (t (π (ρ r0)) - t (π (ρ r1)))) (prod_nonneg (s := A.erase r1) fun r _ => ht (π (ρ r)))]
      · exact (sw A _ x n0 (fun r m e => hx ⟨r, m, e⟩) id).le
    have := card_nsmul_le_sum univ _ _ fun x _ => each x
    rw [sum_comm, nsmul_eq_mul, card_univ] at this
    simp only [← sum_mul, fun π : Equiv.Perm Rw => Equiv.sum_comp π t, ← mul_sum] at this
    simp only [prod_insert n, card_insert_of_notMem n, pow_succ]
    have T0 : 0 ≤ ∑ x, t x := sum_nonneg fun x _ => ht x
    nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Rw)) #A), mul_le_mul_of_nonneg_left ih T0]

def Np (c a : ℕ) : ℤ := ∑ k ∈ range (c+1), c.choose k * (256 ^ k * (256 * c - 255 * k) ^ a)
/-- P(a) with -1/256 replaced by +1/256: 257^-c sum_i C(c,i) 256^(c-i) ((255 i + c)/256c)^a, i = c - k. -/
noncomputable def Pp (c a : ℕ) : ℝ := Np c a / (257 ^ c * (256 * c) ^ a)

variable (sl : Rw → Fin c) (hs : ∀ s, #{x | sl x = s} = m) (ρ : ι ↪ Rw)
include hs
theorem count_reg' (hc : 0 < c) (hm : 0 < m) {ζ : F} (hζ : ζ ∈ Z) (κ : ι → F) :
    (#{o | Ker ζ κ (reg sl ρ o)} : ℝ) ≤ Pp c (wt κ) * Fintype.card (Equiv.Perm Rw × (ι → Fin 256)) := by
  have hR : Fintype.card Rw = c * m := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := sl) (t := univ) fun _ _ => mem_univ _]; simp [hs]
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (257 : ℂ) ^ c * #{o | Ker ζ κ (reg sl ρ o)} =
      ∑ χ : Fin c → F, ∑ π : Equiv.Perm Rw, ∏ r, (256 - if χ (sl (π (ρ r))) * κ r ≠ 0 then 257 else 0 : ℂ) := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ind]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun π _ => ?_
    simp only [← inner hζ]
    exact (Fintype.prod_sum fun r (u : Fin 256) => ψ (ζ ^ (u : ℕ) * (χ (sl (π (ρ r))) * κ r))).symm
  have b (χ : Fin c → F) : ‖∑ π : Equiv.Perm Rw, ∏ r, (256 - if χ (sl (π (ρ r))) * κ r ≠ 0 then 257 else 0 : ℂ)‖ ≤
      256 ^ (Fintype.card ι - wt κ) * Fintype.card (Equiv.Perm Rw) / c ^ wt κ * (256 * c - 255 * (wt χ : ℝ)) ^ wt κ := by
    let t (x : Rw) : ℝ := 256 - if χ (sl x) ≠ 0 then 255 else 0
    have k := mac ρ t (fun x => by simp only [t]; split <;> norm_num) {r | κ r ≠ 0}
    have st : ∑ x, t x = m * (256 * c - 255 * (wt χ : ℝ)) := by
      rw [← sum_fiberwise univ sl, sum_congr rfl fun s _ => show _ = (m : ℝ) * (256 - if χ s ≠ 0 then 255 else 0) by
        rw [sum_congr rfl fun x hx => show t x = 256 - if χ s ≠ 0 then 255 else 0 by simp only [t, (mem_filter.1 hx).2], sum_const, hs, nsmul_eq_mul],
        ← mul_sum, sum_sub_distrib, ← sum_filter]
      simp [wt, mul_comm]
    have p (π : Equiv.Perm Rw) : ‖∏ r, (256 - if χ (sl (π (ρ r))) * κ r ≠ 0 then 257 else 0 : ℂ)‖ =
        256 ^ (Fintype.card ι - wt κ) * ∏ r with κ r ≠ 0, t (π (ρ r)) := by
      rw [norm_prod, prod_congr rfl fun r _ => show _ = if κ r ≠ 0 then t (π (ρ r)) else 256 by
        by_cases z : κ r = 0 <;> by_cases y : χ (sl (π (ρ r))) = 0 <;> simp [t, z, y] <;> norm_num, prod_ite, prod_const, mul_comm]
      congr 2
      have := card_filter_add_card_filter_not (s := univ) fun r => κ r ≠ 0
      rw [card_univ] at this; unfold wt; omega
    refine (norm_sum_le ..).trans ?_
    simp only [p, ← mul_sum]
    rw [st, hR, Nat.cast_mul, ← le_div_iff₀ (by positivity)] at k
    refine (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq ?_
    simp only [wt, mul_pow]; field_simp
  have n := (congrArg norm e).le.trans ((norm_sum_le ..).trans (sum_le_sum fun χ _ => b χ))
  rw [← mul_sum, sum_wt fun k => (256 * c - 255 * (k : ℝ)) ^ wt κ, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat, ← le_div_iff₀' (by positivity)] at n
  refine n.trans_eq ?_
  simp only [Pp, Np, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, mul_pow]
  push_cast
  nth_rewrite 2 [← Nat.sub_add_cancel (wt_le κ)]
  rw [pow_add]; field_simp

noncomputable def L16R (Q d c R a0 : ℕ) : ℝ :=
  16 * ∑ a ∈ range Q, Q.choose (a+1) * (256 ^ a * (if a + 1 ≤ a0 then fac R c (a+1) * P c (a+1) else Pp c (a+1)) ^ d)
open Classical in
/-- Regular form, any Q <= R: the factor on supports a <= a0 <= R/2, Pp above. -/
theorem sparse_regular (hc : 0 < c) (hm : 0 < m) {a0 : ℕ} (h0 : 2 * a0 ≤ Fintype.card Rw) :
    (#{ω : Fin d → Equiv.Perm Rw × (ι → Fin 256) | Sing fun j => reg sl ρ (ω j)} : ℝ) ≤
      L16R (Fintype.card ι) d c (Fintype.card Rw) a0 * Fintype.card (Equiv.Perm Rw × (ι → Fin 256)) ^ d :=
  union (reg sl ρ) (fun a => if a ≤ a0 then fac (Fintype.card Rw) c a * P c a else Pp c a) fun _ m κ => by
    split
    · exact count_reg sl hs ρ hc hm m κ (by omega)
    · exact count_reg' sl hs ρ hc hm m κ
omit hs

/-- slot = rank div m -/
theorem div_slots (s : Fin c) : #{x : Fin (c * m) | x.divNat = s} = m := by
  rw [← card_equiv finProdFinEquiv (s := {s} ×ˢ univ) fun p => by
    simp only [mem_product, mem_singleton, mem_univ, and_true, mem_filter, true_and, show (finProdFinEquiv p).divNat = p.1 from
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)]]
  simp

def kk (c R a : ℕ) : ℕ := 8 * (3 * a * c * R + 2 * a ^ 3) / (4 * R ^ 2) + 1
theorem fac_pow {R0 R : ℕ} (h0 : 0 < R0) (h : R0 ≤ R) (a : ℕ) : fac R c a ^ 8 ≤ 2 ^ kk c R0 a := by
  have r0 : (0 : ℝ) < R0 := by exact_mod_cast h0
  have r : (R0 : ℝ) ≤ R := by exact_mod_cast h
  have k : ((8 * (3 * a * c * R0 + 2 * a ^ 3) : ℕ) : ℝ) < (4 * R0 ^ 2 * kk c R0 a : ℕ) := Nat.cast_lt.2 (Nat.lt_mul_div_succ _ (by positivity))
  push_cast at k
  rw [fac, ← Real.exp_nat_mul, ← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_le_exp]
  have x : (a : ℝ) * (c - 1) / (2 * R) + a ^ 3 / (3 * R ^ 2) ≤ a * c / (2 * R0) + a ^ 3 / (3 * R0 ^ 2) := by gcongr; linarith
  have y : (a : ℝ) * c / (2 * R0) + a ^ 3 / (3 * R0 ^ 2) ≤ kk c R0 a / 12 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_left k r0]
  push_cast
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (kk c R0 a)]
def okR (Q c R a0 e : ℕ) : Bool := decide ((2 : ℤ) ^ e * (16 * ∑ a ∈ range Q, ch Q (a+1) * (256 ^ a *
  ((if a + 1 ≤ a0 then 2 ^ kk c R (a+1) * (∑ i ∈ range (c+1), ch c i * (256 ^ (c - i) * (257 * i - c : ℤ) ^ (a+1))) ^ 8
    else (∑ k ∈ range (c+1), ch c k * (256 ^ k * (256 * c - 255 * k : ℤ) ^ (a+1))) ^ 8) * ((256 * c) ^ (Q - (a+1))) ^ 8))) ≤ (257 ^ c * (256 * c) ^ Q) ^ 8)
theorem L16R_le {Q e R0 a0 : ℕ} (hc : 0 < c) (h0 : 0 < R0) (h : okR Q c R0 a0 e = true) {R : ℕ} (hR : R0 ≤ R) : L16R Q 8 c R a0 ≤ 1 / 2 ^ e := by
  have h := of_decide_eq_true h
  simp only [ch, ← Nat.choose_eq_descFactorial_div_factorial] at h
  have h : (2 : ℤ) ^ e * (16 * ∑ a ∈ range Q, Q.choose (a+1) * (256 ^ a * ((if a + 1 ≤ a0 then 2 ^ kk c R0 (a+1) * Nn c (a+1) ^ 8
    else Np c (a+1) ^ 8) * ((256 * c) ^ (Q - (a+1))) ^ 8))) ≤ (257 ^ c * (256 * c) ^ Q) ^ 8 := h
  have h := (Int.cast_le (R := ℝ)).2 h
  push_cast at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_of_mul_le_mul_right (le_trans ?_ (h.trans_eq (one_mul _).symm)) (by positivity)
  rw [L16R, mul_assoc, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a m => ?_) (by norm_num)) (by positivity)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have q (N : ℝ) : (N / (257 ^ c * (256 * c) ^ (a+1))) ^ 8 * (257 ^ c * (256 * c) ^ Q) ^ 8 = N ^ 8 * ((256 * c) ^ (Q - (a+1))) ^ 8 := by
    rw [← mul_pow, ← mul_pow]; congr 1
    nth_rewrite 1 [← Nat.sub_add_cancel (Nat.succ_le_of_lt (mem_range.1 m))]
    rw [pow_add _ (Q - _)]; field_simp
  split
  · rw [mul_pow, mul_assoc, P_eq, q, mul_assoc]
    exact mul_le_mul_of_nonneg_right (fac_pow h0 hR _) (by positivity)
  · rw [Pp, q]
/-- The regular code on the tables' classes, for EVERY R >= 1,024 (a0 = 1, 23, 42, 47, 50). -/
theorem rowsR {R : ℕ} (h : 1024 ≤ R) : L16R 24 8 4 R 1 ≤ 1 / 2 ^ 58 ∧ L16R 56 8 8 R 23 ≤ 1 / 2 ^ 57 ∧ L16R 120 8 16 R 42 ≤ 1 / 2 ^ 51 ∧
    L16R 240 8 32 R 47 ≤ 1 / 2 ^ 76 ∧ L16R 496 8 64 R 50 ≤ 1 / 2 ^ 71 :=
  ⟨L16R_le (by decide) (by decide) (by decide +kernel) h, L16R_le (by decide) (by decide) (by decide +kernel) h,
   L16R_le (by decide) (by decide) (by decide +kernel) h, L16R_le (by decide) (by decide) (by decide +kernel) h,
   L16R_le (by decide) (by decide) (by decide +kernel) h⟩
end LookupBox.SegmentedCode
