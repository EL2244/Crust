import Graupel.Proof.Rejection.NumTabKron
import Graupel.Proof.Rejection.NumTabRows

open Finset Polynomial
namespace Mldsa.LawG.Tab

lemma sum_getD (l : List ℤ) (n : ℕ) (h : l.length = n) (f : ℤ → ℤ) :
    ∑ i : Fin n, f (l.getD i 0) = (l.map f).sum := by
  subst h
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

lemma sum_expand (rows : List (ℕ × ℕ)) (f : ℤ → ℤ) :
    ((expand rows).map f).sum = (rows.map fun r => (r.1 : ℤ) * f r.2).sum := by
  induction rows with
  | nil => simp [expand]
  | cons r rs ih =>
    have : expand (r :: rs) = List.replicate r.1 (r.2 : ℤ) ++ expand rs := by simp [expand]
    rw [this, List.map_append, List.sum_append, ih]; simp

def mom {α : Type} [Fintype α] (X : α → ℤ) (k : ℕ) : ℤ := ∑ a, X a ^ k

def Ev {α : Type} [Fintype α] (X : α → ℤ) (u : ℕ → ℕ) : Prop :=
  (∀ i, mom X (2 * i) = u i) ∧ ∀ k, Odd k → mom X k = 0

lemma cast_rows (rows : List (ℕ × ℕ)) (k : ℕ) :
    (((rows.map fun r => r.1 * r.2 ^ k).sum : ℕ) : ℤ) = (rows.map fun r => (r.1 : ℤ) * (r.2 : ℤ) ^ k).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; push_cast; rfl

lemma ev_layout (z : ℕ) (rows : List (ℕ × ℕ)) (h : (layout z rows).length = 769) :
    Ev (fun φ : F => (layout z rows).getD φ 0) (mT z rows) := by
  have key : ∀ k, mom (fun φ : F => (layout z rows).getD φ 0) k =
      ((expand rows).map fun x => (-x) ^ k).sum + z * 0 ^ k + ((expand rows).map fun x => x ^ k).sum := by
    intro k
    unfold mom
    rw [sum_getD _ 769 h fun x => x ^ k]
    simp only [layout, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      List.map_map, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rfl
  constructor
  · intro i
    rw [key]
    have : (fun x : ℤ => (-x) ^ (2 * i)) = fun x => x ^ (2 * i) := by
      funext x; exact Even.neg_pow (even_two_mul i) x
    rw [this, sum_expand, mT, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cast_rows]
    push_cast; ring
  · intro k hk
    rw [key]
    have : (fun x : ℤ => (-x) ^ k) = fun x => -x ^ k := by funext x; exact Odd.neg_pow hk x
    rw [this, zero_pow hk.pos.ne', sum_expand, sum_expand]
    have : ∀ l : List (ℕ × ℕ), (l.map fun r => (r.1 : ℤ) * -(r.2 : ℤ) ^ k).sum
        = -(l.map fun r => (r.1 : ℤ) * (r.2 : ℤ) ^ k).sum := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [this]; ring

lemma sum_even {R : Type} [AddCommMonoid R] (f : ℕ → R) (hf : ∀ k, Odd k → f k = 0) (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), f k = ∑ i ∈ range (j + 1), f (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf (2 * j + 1) (odd_two_mul_add_one j), add_zero, sum_range_succ _ (j + 1)]
    rfl

def plus {α β : Type} (X : α → ℤ) (Y : β → ℤ) (p : α × β) : ℤ := X p.1 + Y p.2

lemma mom_plus {α β : Type} [Fintype α] [Fintype β] (X : α → ℤ) (Y : β → ℤ) (n : ℕ) :
    mom (plus X Y) n = ∑ k ∈ range (n + 1), mom X k * mom Y (n - k) * n.choose k := by
  unfold mom plus
  simp only [add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]

lemma Ev.plus {α β : Type} [Fintype α] [Fintype β] {X : α → ℤ} {Y : β → ℤ} {u v : ℕ → ℕ}
    (hX : Ev X u) (hY : Ev Y v) : Ev (Tab.plus X Y) (bconv u v) := by
  constructor
  · intro j
    rw [mom_plus, sum_even _ (fun k hk => by rw [hX.2 k hk]; simp), bconv]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [hX.1, show 2 * j - 2 * i = 2 * (j - i) by omega, hY.1]
  · intro n hn
    rw [mom_plus]
    refine sum_eq_zero fun k hk => ?_
    have := mem_range.1 hk
    rcases Nat.even_or_odd k with h | h
    · rw [hY.2 (n - k) (Nat.Odd.sub_even (by omega) hn h)]; simp
    · rw [hX.2 k h]; simp

abbrev Pair := F × F

def negP : Pair ≃ Pair := Equiv.prodCongr Fin.revPerm Fin.revPerm

def bq (ub : List (ℕ × ℕ)) (j : ℕ) : ℚ := ((ub.getD j (0, 0)).1 : ℚ) / 2 ^ (ub.getD j (0, 0)).2

lemma exp_le_partial {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 20) :
    Real.exp x ≤ ∑ j ∈ range 101, x ^ j / j.factorial + 1 / 2 ^ 90 := by
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := 101) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; push_cast
    rw [div_le_iff₀ (by norm_num)]; linarith)
  have e : Complex.exp x - ∑ m ∈ range 101, (x : ℂ) ^ m / m.factorial
      = ((Real.exp x - ∑ j ∈ range 101, x ^ j / j.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h0] at hb
  have h2 : x ^ 101 / (Nat.factorial 101 : ℝ) * 2 ≤ 1 / 2 ^ 90 := by
    have : x ^ 101 ≤ 20 ^ 101 := pow_le_pow_left₀ h0 h1 _
    have hn : 20 ^ 101 * 2 * 2 ^ 90 ≤ Nat.factorial 101 := by decide +kernel
    have hn' : (20 : ℝ) ^ 101 * 2 * 2 ^ 90 ≤ Nat.factorial 101 := by exact_mod_cast hn
    have hp : (0 : ℝ) < Nat.factorial 101 := by exact_mod_cast Nat.factorial_pos _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by positivity)]
    nlinarith
  linarith [le_abs_self (Real.exp x - ∑ j ∈ range 101, x ^ j / j.factorial)]

end Mldsa.LawG.Tab
