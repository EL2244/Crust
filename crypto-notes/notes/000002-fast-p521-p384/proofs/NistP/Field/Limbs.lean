import NistP.Field.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Limb vectors: basic facts
-/
namespace NistP.Limbs
open Finset

theorem sumTo_eq (n : ℕ) (f : ℕ → ℤ) : sumTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

theorem valAt_eq (L : ℕ) (e : ℕ → ℕ) (x : ℕ → ℤ) :
    valAt L e x = ∑ i ∈ range L, x i * 2 ^ e i := sumTo_eq _ _

theorem horner_eq (B : ℤ) (l : List ℤ) :
    horner B l = ∑ i ∈ range l.length, ofList l i * B ^ i := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [horner, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [ofList, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, add_comm x]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem hornerN_cast (B : ℕ) (l : List ℕ) :
    (hornerN B l : ℤ) = horner B (l.map (↑)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [hornerN, horner, ih]

/-- Limbs in the radix `2^w` stand at the positions `w i`. -/
theorem horner_two_pow (w : ℕ) (l : List ℤ) :
    horner (2 ^ w) l = valAt l.length (fun i => w * i) (ofList l) := by
  rw [horner_eq, valAt_eq]; exact sum_congr rfl fun i _ => by rw [pow_mul]

theorem horner_append (B : ℤ) (l m : List ℤ) :
    horner B (l ++ m) = horner B l + B ^ l.length * horner B m := by
  induction l with
  | nil => simp [horner]
  | cons x xs ih => simp [horner, ih]; ring

theorem hornerN_append (B : ℕ) (l m : List ℕ) :
    hornerN B (l ++ m) = hornerN B l + B ^ l.length * hornerN B m := by
  induction l with
  | nil => simp [hornerN]
  | cons x xs ih => simp [hornerN, ih]; ring

/-- Saturated words: digits below `B` give a value below `B^length`. -/
theorem hornerN_lt {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) : hornerN B l < B ^ l.length := by
  induction l with
  | nil => simp [hornerN]
  | cons x xs ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x List.mem_cons_self
    rw [hornerN, List.length_cons, pow_succ']
    nlinarith

/-- Saturated words are unique. -/
theorem hornerN_inj {B : ℕ} {l m : List ℕ} (hl : ∀ x ∈ l, x < B) (hm : ∀ x ∈ m, x < B)
    (hlen : l.length = m.length) (h : hornerN B l = hornerN B m) : l = m := by
  induction l generalizing m with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons x xs ih =>
    cases m with
    | nil => simp at hlen
    | cons y ys =>
      have hx := hl x List.mem_cons_self
      have hy := hm y List.mem_cons_self
      simp only [hornerN] at h
      have e : x = y := by
        have := congrArg (· % B) h
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
      subst e
      have h' : hornerN B xs = hornerN B ys :=
        Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
      rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by simpa using hlen) h']

theorem valAt_congr {L : ℕ} {e : ℕ → ℕ} {x y : ℕ → ℤ} (h : ∀ i < L, x i = y i) :
    valAt L e x = valAt L e y := by
  rw [valAt_eq, valAt_eq]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem valAt_add (L : ℕ) (e : ℕ → ℕ) (x y : ℕ → ℤ) :
    valAt L e (fun i => x i + y i) = valAt L e x + valAt L e y := by
  simp only [valAt_eq, add_mul, sum_add_distrib]

theorem valAt_sub (L : ℕ) (e : ℕ → ℕ) (x y : ℕ → ℤ) :
    valAt L e (fun i => x i - y i) = valAt L e x - valAt L e y := by
  simp only [valAt_eq, sub_mul, sum_sub_distrib]

theorem valAt_smul (L : ℕ) (e : ℕ → ℕ) (c : ℤ) (x : ℕ → ℤ) :
    valAt L e (fun i => c * x i) = c * valAt L e x := by
  simp only [valAt_eq, mul_sum, mul_assoc]

theorem valAt_mono {L : ℕ} {e : ℕ → ℕ} {x y : ℕ → ℤ} (h : ∀ i < L, x i ≤ y i) :
    valAt L e x ≤ valAt L e y := by
  rw [valAt_eq, valAt_eq]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i (mem_range.1 hi)) (by positivity)

theorem abs_valAt_le {L : ℕ} {e : ℕ → ℕ} {x b : ℕ → ℤ} (h : ∀ i < L, |x i| ≤ b i) :
    |valAt L e x| ≤ valAt L e b := by
  rw [abs_le]
  refine ⟨?_, valAt_mono fun i hi => (abs_le.1 (h i hi)).2⟩
  have := valAt_mono (e := e) (x := fun i => -1 * b i) (y := x)
    fun i hi => by have := (abs_le.1 (h i hi)).1; linarith
  rw [valAt_smul] at this; linarith

end NistP.Limbs
