import Mathlib
import MoulinTracked.Proof.Lines18.KernRun

open Finset

namespace MoulinTracked.Proof.Lines18.Kern

@[simp] lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := rfl
lemma sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
lemma allTo_iff (f : ℕ → Bool) (n : ℕ) : allTo f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [show allTo f (n + 1) = (allTo f n && f n) from rfl, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

section sg
variable {M : Type} [AddCommMonoid M]

def sg : List ℕ → (ℤ → M) → ℤ → M
  | [], φ, x => φ x
  | w :: l, φ, x => sg l φ (x + w) + sg l φ (x - w)

lemma sg_perm {l l' : List ℕ} (h : l.Perm l') (φ : ℤ → M) (x : ℤ) : sg l φ x = sg l' φ x := by
  induction h generalizing x with
  | nil => rfl
  | cons w _ ih => simp only [sg, ih]
  | swap a b l =>
    simp only [sg]
    rw [show x + b + a = x + a + b by ring, show x + b - a = x - a + b by ring, show x - b + a = x + a - b by ring,
      show x - b - a = x - a - b by ring]
    abel
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma sg_append (l l' : List ℕ) (φ : ℤ → M) (x : ℤ) : sg (l ++ l') φ x = sg l (sg l' φ) x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, sg, ih]

lemma sg_add (l : List ℕ) (φ ψ : ℤ → M) (x : ℤ) : sg l (fun y => φ y + ψ y) x = sg l φ x + sg l ψ x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [sg, ih]; abel

lemma sg_map {N : Type} [AddCommMonoid N] (g : M →+ N) (l : List ℕ) (φ : ℤ → M) (x : ℤ) :
    sg l (fun y => g (φ y)) x = g (sg l φ x) := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [sg, ih, map_add]

lemma sg_sum {κ : Type} (s : Finset κ) (l : List ℕ) (φ : κ → ℤ → M) (x : ℤ) :
    sg l (fun y => ∑ i ∈ s, φ i y) x = ∑ i ∈ s, sg l (φ i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih => simp only [sg, ih, sum_add_distrib]

lemma sg_zero (k : ℕ) (φ : ℤ → M) (x : ℤ) : sg (List.replicate k 0) φ x = 2 ^ k • φ x := by
  induction k with
  | zero => simp [sg]
  | succ k ih => simp only [List.replicate_succ, sg, Nat.cast_zero, add_zero, sub_zero, ih, pow_succ, mul_nsmul, two_nsmul]

lemma sg_mono [PartialOrder M] [IsOrderedAddMonoid M] (l : List ℕ) {φ ψ : ℤ → M} (x : ℤ)
    (h : ∀ y, |y - x| ≤ l.sum → (y - x - l.sum) % 2 = 0 → φ y ≤ ψ y) : sg l φ x ≤ sg l ψ x := by
  induction l generalizing x with
  | nil => exact h x (by simp) (by simp)
  | cons w l ih =>
    simp only [List.sum_cons, Nat.cast_add] at h
    refine add_le_add (ih _ fun y h1 h2 => h y ?_ (by omega)) (ih _ fun y h1 h2 => h y ?_ (by omega)) <;>
      rw [abs_le] at h1 ⊢ <;> omega

lemma sg_const (l : List ℕ) (m : M) (x : ℤ) : sg l (fun _ => m) x = 2 ^ l.length • m := by
  induction l generalizing x with
  | nil => simp [sg]
  | cons w l ih => simp only [sg, ih, List.length_cons, pow_succ, mul_nsmul, two_nsmul]

def side {n : ℕ} (w : Fin n → ℕ) (ζ : Fin n → Bool) (b : Bool) : List ℕ :=
  ((List.ofFn fun i => (w i, ζ i)).filter fun e => e.2 == b).map Prod.fst

def ssum {n : ℕ} (w : Fin n → ℕ) (ζ σ : Fin n → Bool) (b : Bool) : ℤ :=
  ∑ i, if ζ i = b then (if σ i then (w i : ℤ) else -w i) else 0

lemma sum_signs : ∀ {n : ℕ} (w : Fin n → ℕ) (ζ : Fin n → Bool) (F : ℤ → ℤ → M) (x y : ℤ),
    ∑ σ : Fin n → Bool, F (x + ssum w ζ σ true) (y + ssum w ζ σ false) =
      sg (side w ζ true) (fun p => sg (side w ζ false) (F p) y) x
  | 0, w, ζ, F, x, y => by simp [ssum, side, sg]
  | n + 1, w, ζ, F, x, y => by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have e : ∀ (s b : Bool) (σ : Fin n → Bool), ssum w ζ (Fin.consEquiv (fun _ => Bool) (s, σ)) b =
        (if ζ 0 = b then (if s then (w 0 : ℤ) else -w 0) else 0) + ssum (fun i => w i.succ) (fun i => ζ i.succ) σ b :=
      fun s b σ => by simp [ssum, Fin.sum_univ_succ, Fin.consEquiv]
    simp only [e, ← add_assoc, sum_signs]
    cases h : ζ 0 <;> simp [side, List.ofFn_succ, h, sg, sg_add, sub_eq_add_neg]

end sg

lemma tr_eq (f : ℕ → ℕ) (w k : ℕ) (x : ℤ) : tr f w k x.natAbs = sg (List.replicate k w) (fun y => f y.natAbs) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e : tr f w (k + 1) x.natAbs = tr f w k (x.natAbs + w) + tr f w k (x.natAbs - w + (w - x.natAbs)) := rfl
    rw [e, List.replicate_succ, sg, ← ih, ← ih]
    rcases le_total 0 x with h | h
    · rw [show (x + w).natAbs = x.natAbs + w by omega, show (x - w).natAbs = x.natAbs - w + (w - x.natAbs) by omega]
    · rw [show (x - w).natAbs = x.natAbs + w by omega, show (x + w).natAbs = x.natAbs - w + (w - x.natAbs) by omega,
        add_comm]

def pat (T : Typ) (k1 k2 k3 k4 : ℕ) : List ℕ :=
  List.replicate k4 T.w4 ++ List.replicate k3 T.w3 ++ List.replicate k2 T.w2 ++ List.replicate k1 T.w1

lemma tr4_eq (T : Typ) (f : ℕ → ℕ) (k1 k2 k3 k4 : ℕ) (x : ℤ) :
    tr4 T f k1 k2 k3 k4 x.natAbs = sg (pat T k1 k2 k3 k4) (fun y => f y.natAbs) x := by
  simp only [tr4, pat, sg_append, tr_eq]

lemma digit_eq (c : ℕ → ℕ) {x N n : ℕ} (h : ∑ i ∈ range N, c i < x) (hn : n < N) :
    (∑ i ∈ range N, c i * x ^ i) / x ^ n % x = c n := by
  induction n generalizing c N with
  | zero =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ'] at h ⊢
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one, Nat.div_one, Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  | succ n ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ'] at h ⊢
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
    rw [mul_comm (x ^ n), ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (a := c 0) (by omega), zero_add]
    exact ih (fun i => c (i + 1)) (by omega) (by omega)

end MoulinTracked.Proof.Lines18.Kern
