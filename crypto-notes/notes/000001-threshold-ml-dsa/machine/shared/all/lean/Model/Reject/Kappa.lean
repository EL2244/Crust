import Model.Reject.Words3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def KapAt (n k : Nat) (A : Nat → Nat → ℝ) (m : Nat) (f : Nat → ℝ) : Prop :=
  ∀ (φ : List Nat → ℝ) (π : Nat → Nat), (∀ i, π i ≤ 1) →
    sumVec n m (fun w => parI n π w * (hat k A φ w * hat k A φ w)) ≤ f (ones n π) * nsq k m φ

namespace KapAux

theorem nsum_zero (f : Nat → Nat) : sumTo 0 f = 0 := by rw [sumTo]
theorem nsum_succ (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = sumTo n f + f n := by rw [sumTo]
theorem nsum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rw [nsum_zero, nsum_zero]
  | succ n ih => rw [nsum_succ, nsum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]
theorem nsum_upd {n i : Nat} (hi : i < n) (f : Nat → Nat) (v : Nat) : sumTo n (upd f i v) + f i = sumTo n f + v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nsum_succ, nsum_succ]
    by_cases e : i = n
    · subst e
      rw [nsum_congr (f := upd f i v) (g := f) (fun j hj => upd_ne f v (by omega)), upd_self]; omega
    · have := ih (by omega)
      rw [upd_ne f v (show n ≠ i by omega)]; omega
theorem nsum_term {n i : Nat} (hi : i < n) (f : Nat → Nat) : f i ≤ sumTo n f := by
  have := nsum_upd hi f 0; omega
theorem nsum_const (n c : Nat) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => rw [nsum_zero]; omega
  | succ n ih => rw [nsum_succ, ih, Nat.succ_mul]
theorem nsum_pos {n : Nat} {f : Nat → Nat} (h : 0 < sumTo n f) : ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => rw [nsum_zero] at h; omega
  | succ n ih =>
    rw [nsum_succ] at h
    by_cases e : 0 < f n
    · exact ⟨n, by omega, e⟩
    · obtain ⟨i, hi, h'⟩ := ih (by omega)
      exact ⟨i, by omega, h'⟩
theorem cast_nsum (n : Nat) (f : Nat → Nat) : ((sumTo n f : Nat) : ℝ) = sumTo n (fun i => ((f i : Nat) : ℝ)) := by
  induction n with
  | zero => rw [nsum_zero, sumTo_zero, Noise.cast_zero]
  | succ n ih => rw [nsum_succ, sumTo_succ, Noise.cast_add, ih]

theorem parI_nil (n : Nat) (π : Nat → Nat) : parI n π [] ≤ iv (ones n π = 0) := by
  by_cases h : ones n π = 0
  · rw [iv_true h]
    rcases parI_01 n π [] with e | e <;> rw [e] <;> grind
  · obtain ⟨i, hi, hp⟩ := nsum_pos (n := n) (f := π) (Nat.pos_of_ne_zero h)
    rw [iv_false h, parI, prodTo_eq_zero hi (iv_false (by simp; omega))]
    exact Std.le_refl _

theorem split {n k m : Nat} {A : Nat → Nat → ℝ} {f : Nat → ℝ} (h : KapAt n k A m f) (φ : List Nat → ℝ) (π : Nat → Nat)
    (hπ : ∀ i, π i ≤ 1) :
    sumVec n (m + 1) (fun w => parI n π w * (hat k A φ w * hat k A φ w))
      ≤ sumTo n (fun i => f (ones n (upd π i (1 - π i))) * nsq k m (contr k (A i) φ)) := by
  rw [sumVec_succ]
  apply sumTo_le; intro i hi
  have := h (contr k (A i) φ) (upd π i (1 - π i)) (fun j => by
    by_cases e : j = i
    · subst e; rw [upd_self]; omega
    · rw [upd_ne _ _ e]; exact hπ j)
  refine Std.le_trans (Std.le_of_eq (sumVec_congr (fun w _ _ => ?_))) this
  rw [parI_cons hi π (hπ i)]; rfl

end KapAux
open KapAux

variable {n k m : Nat} {A : Nat → Nat → ℝ} {x : ℝ} {f f' : Nat → ℝ}

theorem kap_zero (n k : Nat) (A : Nat → Nat → ℝ) : KapAt n k A 0 (fun r => iv (r = 0)) := fun φ π _ => by
  rw [sumVec_zero, nsq, sumVec_zero]
  exact mul_le_right (sq_nn (φ [])) (parI_nil n π)

theorem KapAt.mono (h : KapAt n k A m f) (hf : ∀ r, f r ≤ f' r) : KapAt n k A m f' := fun φ π hπ =>
  Std.le_trans (h φ π hπ) (mul_le_right (nsq_nonneg k m φ) (hf _))

theorem KapAt.step (hA : Orth n k A) (hx : Rows n k A x) (h : KapAt n k A m f) (h0 : ∀ r, 0 ≤ f r)
    (h1 : ∀ r, f (r + 1) ≤ f' r)
    (h2 : ∀ r, f (r + 2) + ((r : ℝ) + 1) * x * (f r - f (r + 2)) ≤ f' (r + 1) ∨ f r ≤ f' (r + 1)) :
    KapAt n k A (m + 1) f' := fun φ π hπ => by
  have _ := h0
  refine Std.le_trans (split h φ π hπ) ?_
  have hS := nsq_contr_sum hA m φ
  have S0 := nsq_nonneg k (m + 1) φ
  have s0 : ∀ i, 0 ≤ nsq k m (contr k (A i) φ) := fun i => nsq_nonneg _ _ _
  have sx : ∀ i, i < n → nsq k m (contr k (A i) φ) ≤ x * nsq k (m + 1) φ := fun i hi =>
    Std.le_trans (nsq_contr k m (A i) φ) (mul_le_right S0 (hx i hi))
  have e : sumTo n (fun i => f (ones n (upd π i (1 - π i))) * nsq k m (contr k (A i) φ))
      = f (ones n π + 1) * nsq k (m + 1) φ
        + (f (ones n π - 1) - f (ones n π + 1)) * sumTo n (fun i => ((π i : Nat) : ℝ) * nsq k m (contr k (A i) φ)) := by
    rw [← hS, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr; intro i hi
    have u := nsum_upd hi π (1 - π i)
    have hi1 := hπ i
    by_cases c : π i = 0
    · rw [show ones n (upd π i (1 - π i)) = ones n π + 1 by unfold ones; omega, c, Noise.cast_zero]; grind
    · rw [show ones n (upd π i (1 - π i)) = ones n π - 1 by unfold ones; omega, show π i = 1 by omega, Noise.cast_one]
      grind
  rw [e]
  have σ0 : 0 ≤ sumTo n (fun i => ((π i : Nat) : ℝ) * nsq k m (contr k (A i) φ)) :=
    sumTo_nonneg (fun i _ => mul_nonneg' (Noise.cast_nonneg _) (s0 i))
  have σ1 : sumTo n (fun i => ((π i : Nat) : ℝ) * nsq k m (contr k (A i) φ)) ≤ nsq k (m + 1) φ := by
    rw [← hS]
    apply sumTo_le; intro i _
    have := mul_le_right (s0 i) (Noise.cast_le (K := ℝ) (hπ i))
    rw [Noise.cast_one] at this; grind
  have σ2 : sumTo n (fun i => ((π i : Nat) : ℝ) * nsq k m (contr k (A i) φ))
      ≤ ((ones n π : Nat) : ℝ) * (x * nsq k (m + 1) φ) := by
    rw [ones, cast_nsum, ← sumTo_mul_right]
    exact sumTo_le (fun i hi => mul_le_left (Noise.cast_nonneg _) (sx i hi))
  generalize sumTo n (fun i => ((π i : Nat) : ℝ) * nsq k m (contr k (A i) φ)) = σ at *
  generalize nsq k (m + 1) φ = S at *
  have a1 := mul_le_right S0 (h1 (ones n π))
  cases hr : ones n π with
  | zero =>
    rw [hr] at a1 σ2
    rw [Noise.cast_zero] at σ2
    have : σ = 0 := by grind
    rw [this]; grind
  | succ r =>
    rw [hr] at a1 σ2
    rw [Noise.cast_add, Noise.cast_one] at σ2
    rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega]
    rw [show r + 1 + 1 = r + 2 by omega] at a1
    rcases Std.le_total (a := f r) (b := f (r + 2)) with c | c
    · have := mul_nonneg' (show 0 ≤ f (r + 2) - f r by grind) σ0
      grind
    · rcases h2 r with d | d
      · have b1 := mul_le_left (show 0 ≤ f r - f (r + 2) by grind) σ2
        have b2 := mul_le_right S0 d
        grind
      · have b1 := mul_le_left (show 0 ≤ f r - f (r + 2) by grind) σ1
        have b2 := mul_le_right S0 d
        grind

theorem KapAt.const (hA : Orth n k A) {B : ℝ} (h : KapAt n k A m (fun _ => B)) (j : Nat) :
    KapAt n k A (m + j) (fun _ => B) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro φ π hπ
    refine Std.le_trans (split ih φ π hπ) (Std.le_of_eq ?_)
    rw [sumTo_mul_left, nsq_contr_sum hA]; rfl

end Rej
