import Model.Sign.Real
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind
attribute [local irreducible] sumTo
attribute [local instance] Semiring.natCast Ring.intCast

namespace Exp

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem mul_le_of_abs {x y a b : K} (h1 : -a ≤ x) (h2 : x ≤ a) (h3 : -b ≤ y) (h4 : y ≤ b) : x * y ≤ a * b := by
  have p1 : 0 ≤ (a - x) * (b + y) := OrderedRing.mul_nonneg (by grind) (by grind)
  have p2 : 0 ≤ (a + x) * (b - y) := OrderedRing.mul_nonneg (by grind) (by grind)
  grind

/-- a^k / k!. -/
def term (a : K) (k : Nat) : K := a ^ k / (fact k : K)
/-- The partial sum of the first n terms. -/
def S (a : K) (n : Nat) : K := sumTo n (term a)

theorem S_zero (a : K) : S a 0 = 0 := sumTo_zero _
theorem S_succ (a : K) (n : Nat) : S a (n + 1) = S a n + term a n := sumTo_succ _ _

theorem cast_nonneg (k : Nat) : (0 : K) ≤ (k : K) := Noise.cast_nonneg k

theorem term_zero (a : K) : term a 0 = 1 := by
  unfold term fact; rw [Semiring.pow_zero, Noise.cast_one]; grind

theorem term_succ (a : K) (k : Nat) : term a (k + 1) * ((k : K) + 1) = term a k * a := by
  unfold term
  have h1 : (fact k : K) ≠ 0 := by exact Noise.cast_ne (fact_pos k)
  have h2 : (k : K) + 1 ≠ 0 := by have := cast_nonneg (K := K) k; grind
  rw [fact, Noise.cast_mul, Noise.cast_add, Semiring.pow_succ, Noise.cast_one]
  grind

theorem le_of_mul_succ {x y : K} (k : Nat) (h : x * ((k : K) + 1) ≤ y * ((k : K) + 1)) : x ≤ y := by
  have := cast_nonneg (K := K) k
  apply Noise.le_of_mul_le (c := (k : K) + 1) (by grind); grind

theorem term_abs {a A : K} (h1 : -A ≤ a) (h2 : a ≤ A) (k : Nat) : - term A k ≤ term a k ∧ term a k ≤ term A k := by
  induction k with
  | zero => rw [term_zero, term_zero]; grind
  | succ k ih =>
    have p1 := mul_le_of_abs ih.1 ih.2 h1 h2
    have p2 := mul_le_of_abs (y := -a) (b := A) ih.1 ih.2 (by grind) (by grind)
    have e1 := term_succ a k
    have e2 := term_succ A k
    constructor <;> apply le_of_mul_succ k <;> grind

theorem term_nonneg {A : K} (h : 0 ≤ A) (k : Nat) : 0 ≤ term A k := by
  have := term_abs (a := A) (A := A) (by grind) (by grind) k; grind

theorem S_diff {a A : K} (h1 : -A ≤ a) (h2 : a ≤ A) (n j : Nat) :
    -(S A (n + j) - S A n) ≤ S a (n + j) - S a n ∧ S a (n + j) - S a n ≤ S A (n + j) - S A n := by
  induction j with
  | zero => rw [Nat.add_zero]; grind
  | succ j ih =>
    have := term_abs h1 h2 (n + j)
    rw [← Nat.add_assoc, S_succ, S_succ]; grind

theorem S_mono {A : K} (h : 0 ≤ A) {n m : Nat} (hnm : n ≤ m) : S A n ≤ S A m := by
  have := S_diff (a := A) (A := A) (by grind) (by grind) n (m - n)
  rw [show n + (m - n) = m by omega] at this; grind

section tail
variable {A : K} (hA : 0 ≤ A) {M : Nat} (hM : 2 * A ≤ (M : K))
include hA hM

theorem term_half {k : Nat} (hk : M ≤ k) : 2 * term A (k + 1) ≤ term A k := by
  have h1 : (M : K) ≤ (k : K) := Noise.cast_le hk
  have h2 := Noise.mul_le_left (term_nonneg hA k) (show 2 * A ≤ (k : K) + 1 by grind)
  have e := term_succ A k
  apply le_of_mul_succ k; grind

theorem tail_le {n : Nat} (hn : M ≤ n) (j : Nat) : S A (n + j) - S A n + 2 * term A (n + j) ≤ 2 * term A n := by
  induction j with
  | zero => rw [Nat.add_zero]; grind
  | succ j ih =>
    have := term_half hA hM (k := n + j) (by omega)
    rw [← Nat.add_assoc, S_succ]; grind

theorem term_decay (j : Nat) : term A (M + j) * ((j : K) + 1) ≤ term A M := by
  induction j with
  | zero => rw [Nat.add_zero, Noise.cast_zero]; grind
  | succ j ih =>
    have h1 := term_half hA hM (k := M + j) (by omega)
    have h2 := term_nonneg hA (M + j + 1)
    have h3 := cast_nonneg (K := K) j
    have h4 := Noise.mul_le_right (show (0 : K) ≤ (j : K) + 1 by grind) h1
    have h5 := Noise.mul_nonneg' h2 h3
    rw [← Nat.add_assoc, Noise.cast_add, Noise.cast_one]; grind

end tail

theorem tail_small (arch : ∀ a : K, ∃ n : Nat, a ≤ (n : K)) {A : K} (hA : 0 ≤ A) (ε : K) (hε : 0 < ε) :
    ∃ N, ∀ n j, N ≤ n → S A (n + j) - S A n ≤ ε := by
  obtain ⟨M, hM⟩ := arch (2 * A)
  obtain ⟨N, hN⟩ := arch (2 * term A M * ε⁻¹)
  refine ⟨M + N, fun n j hn => ?_⟩
  have h1 := tail_le hA hM (n := n) (by omega) j
  have h2 := term_nonneg hA (n + j)
  have h3 := term_decay hA hM (n - M)
  rw [show M + (n - M) = n by omega] at h3
  have h4 : (N : K) ≤ ((n - M : Nat) : K) := Noise.cast_le (by omega)
  have h5 := Noise.mul_le_left (show 0 ≤ ε by grind) (show 2 * term A M * ε⁻¹ ≤ ((n - M : Nat) : K) + 1 by grind)
  have h6 : ε * ε⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [show ε * (2 * term A M * ε⁻¹) = 2 * term A M * (ε * ε⁻¹) by grind, h6] at h5
  have h7 : 2 * term A n ≤ ε := by
    apply le_of_mul_succ (n - M)
    generalize ((n - M : Nat) : K) = y at *
    grind
  grind

theorem exists_abs (a : K) : ∃ A, 0 ≤ A ∧ -A ≤ a ∧ a ≤ A := by
  by_cases h : 0 ≤ a
  · exact ⟨a, h, by grind, by grind⟩
  · exact ⟨-a, by grind, by grind, by grind⟩

theorem S_cau (arch : ∀ a : K, ∃ n : Nat, a ≤ (n : K)) (a : K) (ε : K) (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → N ≤ n → S a m - S a n ≤ ε := by
  obtain ⟨A, hA, h1, h2⟩ := exists_abs a
  obtain ⟨N, hN⟩ := tail_small arch hA ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases Nat.le_total m n with h | h
  · have := S_diff h1 h2 m (n - m)
    have := hN m (n - m) hm
    rw [show m + (n - m) = n by omega] at *; grind
  · have := S_diff h1 h2 n (m - n)
    have := hN n (m - n) hn
    rw [show n + (m - n) = m by omega] at *; grind

theorem term_add (a b : K) (k : Nat) :
    term (a + b) k = sumTo (k + 1) (fun i => term a i * term b (k - i)) := by
  induction k with
  | zero => rw [sumTo_succ, sumTo_zero, term_zero, term_zero, term_zero]; grind
  | succ k ih =>
    have h0 : (k : K) + 1 ≠ 0 := by have := cast_nonneg (K := K) k; grind
    have e1 : sumTo (k + 1 + 1) (fun i => (i : K) * (term a i * term b (k + 1 - i)))
        = a * sumTo (k + 1) (fun i => term a i * term b (k - i)) := by
      rw [sumTo_succ', ← sumTo_mul_left, Noise.cast_zero,
        sumTo_congr (g := fun i => a * (term a i * term b (k - i))) (fun i _ => by
          have := term_succ a i
          rw [show k + 1 - (i + 1) = k - i by omega, Noise.cast_add, Noise.cast_one]
          grind)]
      grind
    have e2 : sumTo (k + 1 + 1) (fun i => ((k + 1 - i : Nat) : K) * (term a i * term b (k + 1 - i)))
        = b * sumTo (k + 1) (fun i => term a i * term b (k - i)) := by
      rw [sumTo_succ, ← sumTo_mul_left, show k + 1 - (k + 1) = 0 by omega, Noise.cast_zero,
        sumTo_congr (g := fun i => b * (term a i * term b (k - i))) (fun i hi => by
          have := term_succ b (k - i)
          rw [show k + 1 - i = k - i + 1 by omega, Noise.cast_add, Noise.cast_one]
          grind)]
      grind
    have e3 : sumTo (k + 1 + 1) (fun i => term a i * term b (k + 1 - i)) * ((k : K) + 1)
        = sumTo (k + 1 + 1) (fun i => (i : K) * (term a i * term b (k + 1 - i)))
          + sumTo (k + 1 + 1) (fun i => ((k + 1 - i : Nat) : K) * (term a i * term b (k + 1 - i))) := by
      rw [← sumTo_add, ← sumTo_mul_right]
      apply sumTo_congr; intro i hi
      have : (i : K) + ((k + 1 - i : Nat) : K) = (k : K) + 1 := by
        rw [← Noise.cast_add, show i + (k + 1 - i) = k + 1 by omega, Noise.cast_add, Noise.cast_one]
      grind
    have e4 := term_succ (a + b) k
    rw [ih] at e4
    rw [e1, e2] at e3
    generalize sumTo (k + 1 + 1) (fun i => term a i * term b (k + 1 - i)) = u at *
    generalize sumTo (k + 1) (fun i => term a i * term b (k - i)) = w at *
    have : (term (a + b) (k + 1) - u) * ((k : K) + 1) = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h
    · grind
    · exact absurd h h0

theorem S_add (a b : K) (n : Nat) : S (a + b) n = sumTo n (fun i => term a i * S b (n - i)) := by
  induction n with
  | zero => rw [S_zero, sumTo_zero]
  | succ n ih =>
    have e : sumTo (n + 1) (fun i => term a i * S b (n + 1 - i))
        = sumTo (n + 1) (fun i => term a i * S b (n - i)) + sumTo (n + 1) (fun i => term a i * term b (n - i)) := by
      rw [← sumTo_add]
      apply sumTo_congr; intro i hi
      rw [show n + 1 - i = n - i + 1 by omega, S_succ]; grind
    rw [S_succ, ih, term_add, e, sumTo_succ n (fun i => term a i * S b (n - i)), Nat.sub_self, S_zero,
      Semiring.mul_zero, Semiring.add_zero]

theorem defect_eq (a b : K) (n : Nat) :
    S a n * S b n - S (a + b) n = sumTo n (fun i => term a i * (S b n - S b (n - i))) := by
  rw [S_add, S, ← sumTo_mul_right, ← sumTo_sub]
  exact sumTo_congr (fun i _ => by grind)

theorem defect_abs {a A b B : K} (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) (n : Nat) :
    S a n * S b n - S (a + b) n ≤ S A n * S B n - S (A + B) n ∧
    S (a + b) n - S a n * S b n ≤ S A n * S B n - S (A + B) n := by
  have key : ∀ i, i < n → term a i * (S b n - S b (n - i)) ≤ term A i * (S B n - S B (n - i)) ∧
      - (term a i * (S b n - S b (n - i))) ≤ term A i * (S B n - S B (n - i)) := fun i hi => by
    have t := term_abs ha1 ha2 i
    have d := S_diff hb1 hb2 (n - i) i
    rw [show n - i + i = n by omega] at d
    have p1 := mul_le_of_abs t.1 t.2 d.1 d.2
    have p2 := mul_le_of_abs (y := -(S b n - S b (n - i))) (b := S B n - S B (n - i)) t.1 t.2 (by grind) (by grind)
    grind
  have h1 := sumTo_le (fun i hi => (key i hi).1)
  have h2 := sumTo_le (fun i hi => (key i hi).2)
  rw [sumTo_neg] at h2
  rw [← defect_eq, ← defect_eq] at h1 h2
  grind

theorem square_le {A B : K} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : Nat) : S A n * S B n ≤ S (A + B) (n + n) := by
  rw [S_add, sumTo_split, S, ← sumTo_mul_right]
  have h1 : sumTo n (fun i => term A i * S B n) ≤ sumTo n (fun i => term A i * S B (n + n - i)) :=
    sumTo_le (fun i hi => Noise.mul_le_left (term_nonneg hA i) (S_mono hB (by omega)))
  have h2 : 0 ≤ sumTo n (fun i => term A (n + i) * S B (n + n - (n + i))) :=
    sumTo_nonneg (fun i _ => Noise.mul_nonneg' (term_nonneg hA _) (by
      have := S_mono hB (n := 0) (m := n + n - (n + i)) (by omega)
      rwa [S_zero] at this))
  generalize sumTo n (fun i => term A i * S B n) = u at *
  generalize sumTo n (fun i => term A i * S B (n + n - i)) = v at *
  generalize sumTo n (fun i => term A (n + i) * S B (n + n - (n + i))) = w at *
  grind

theorem term_neg (x : K) (j : Nat) :
    term (-x) (2 * j) = term x (2 * j) ∧ term (-x) (2 * j + 1) = - term x (2 * j + 1) := by
  have step : ∀ k (u : K), term (-x) k = u * term x k → term (-x) (k + 1) = -u * term x (k + 1) := fun k u h => by
    have e1 := term_succ (-x) k
    have e2 := term_succ x k
    have e : term (-x) (k + 1) * ((k : K) + 1) = -u * term x (k + 1) * ((k : K) + 1) := by
      rw [e1, h, Semiring.mul_assoc (-u), e2]; grind
    apply Std.le_antisymm <;> apply le_of_mul_succ k <;> rw [e] <;> exact Std.le_refl _
  induction j with
  | zero =>
    have := step 0 1 (by rw [term_zero, term_zero]; grind)
    exact ⟨by rw [term_zero, term_zero], by grind⟩
  | succ j ih =>
    have a := step (2 * j + 1) (-1) (by grind)
    have b := step (2 * j + 1 + 1) 1 (by grind)
    exact ⟨by rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; grind,
      by rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega]; grind⟩

theorem term_anti {x : K} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) : term x (k + 1) ≤ term x k := by
  have e := term_succ x k
  have := cast_nonneg (K := K) k
  have := Noise.mul_le_left (term_nonneg h0 k) (show x ≤ (k : K) + 1 by grind)
  apply le_of_mul_succ k; grind

theorem alt_bounds {x : K} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m n : Nat) (hn : 2 * m ≤ n) :
    S (-x) (2 * m) ≤ S (-x) n ∧ (2 * m + 1 ≤ n → S (-x) n ≤ S (-x) (2 * m + 1)) := by
  have key : ∀ j, S (-x) (2 * m) ≤ S (-x) (2 * (m + j)) ∧ S (-x) (2 * (m + j) + 1) ≤ S (-x) (2 * m + 1) := by
    intro j
    induction j with
    | zero => exact ⟨Std.le_refl _, Std.le_refl _⟩
    | succ j ih =>
      have a := term_neg x (m + j)
      have b := term_neg x (m + j + 1)
      have c := term_anti h0 h1 (2 * (m + j))
      have d := term_anti h0 h1 (2 * (m + j) + 1)
      rw [show 2 * (m + j + 1) = 2 * (m + j) + 1 + 1 by omega] at b
      rw [show 2 * (m + (j + 1)) = 2 * (m + j) + 1 + 1 by omega]
      generalize 2 * (m + j) = t at *
      have s1 := S_succ (-x) t
      have s2 := S_succ (-x) (t + 1)
      have s3 := S_succ (-x) (t + 1 + 1)
      grind
  have k := key (n / 2 - m)
  have a := term_neg x (m + (n / 2 - m))
  have p := term_nonneg h0 (2 * (m + (n / 2 - m)))
  have s := S_succ (-x) (2 * (m + (n / 2 - m)))
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show 2 * (m + (n / 2 - m)) = n by omega] at *; grind
  · rw [show 2 * (m + (n / 2 - m)) + 1 = n by omega] at *; grind

theorem S_small (a : K) : S a 1 = 1 ∧ S a 2 = 1 + a ∧ S a 3 = 1 + a + a ^ 2 / 2 ∧
    S a 4 = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
  have e1 := term_succ a 0
  have e2 := term_succ a 1
  have e3 := term_succ a 2
  have s1 := S_succ a 0
  have s2 := S_succ a 1
  have s3 := S_succ a 2
  have s4 := S_succ a 3
  rw [term_zero] at e1 s1
  rw [S_zero] at s1
  rw [Noise.cast_lit] at e1 e2 e3
  simp only [Nat.zero_add, Nat.reduceAdd] at *
  grind

/-- The sequence x tends to y. -/
def IsLim (x : Nat → K) (y : K) : Prop := ∀ ε : K, 0 < ε → ∃ N, ∀ n, N ≤ n → x n - y ≤ ε ∧ y - x n ≤ ε

theorem le_of_forall_pos {a b : K} (h : ∀ ε : K, 0 < ε → a - b ≤ ε) : a ≤ b := by
  apply LinearOrder.le_of_not_lt; intro hl
  have := h ((a - b) / 2) (by grind); grind

theorem IsLim.le {x : Nat → K} {y c : K} (h : IsLim x y) (N : Nat) (hc : ∀ n, N ≤ n → x n ≤ c) : y ≤ c :=
  le_of_forall_pos (fun ε hε => by
    obtain ⟨M, hM⟩ := h ε hε
    have := hM (N + M) (by omega); have := hc (N + M) (by omega); grind)

theorem IsLim.ge {x : Nat → K} {y c : K} (h : IsLim x y) (N : Nat) (hc : ∀ n, N ≤ n → c ≤ x n) : c ≤ y :=
  le_of_forall_pos (fun ε hε => by
    obtain ⟨M, hM⟩ := h ε hε
    have := hM (N + M) (by omega); have := hc (N + M) (by omega); grind)

theorem IsLim.eq_of_near {x x' : Nat → K} {y y' : K} (h : IsLim x y) (h' : IsLim x' y')
    (hn : ∀ ε : K, 0 < ε → ∃ N, ∀ n, N ≤ n → x n - x' n ≤ ε ∧ x' n - x n ≤ ε) : y = y' := by
  have key : ∀ ε : K, 0 < ε → y - y' ≤ ε ∧ y' - y ≤ ε := fun ε hε => by
    obtain ⟨N1, h1⟩ := h (ε / 3) (by grind)
    obtain ⟨N2, h2⟩ := h' (ε / 3) (by grind)
    obtain ⟨N3, h3⟩ := hn (ε / 3) (by grind)
    have := h1 (N1 + N2 + N3) (by omega)
    have := h2 (N1 + N2 + N3) (by omega)
    have := h3 (N1 + N2 + N3) (by omega)
    grind
  exact Std.le_antisymm (le_of_forall_pos (fun ε hε => (key ε hε).1)) (le_of_forall_pos (fun ε hε => (key ε hε).2))

theorem IsLim.unique {x : Nat → K} {y y' : K} (h : IsLim x y) (h' : IsLim x y') : y = y' :=
  h.eq_of_near h' (fun ε hε => ⟨0, fun n _ => by grind⟩)

theorem IsLim.mul {x x' : Nat → K} {y y' : K} (h : IsLim x y) (h' : IsLim x' y') :
    IsLim (fun n => x n * x' n) (y * y') := fun ε hε => by
  obtain ⟨A, hA, a1, a2⟩ := exists_abs y
  obtain ⟨B, hB, b1, b2⟩ := exists_abs y'
  have hδ : 0 < ε * (A + 1 + B)⁻¹ := Noise.mul_pos' hε (Noise.inv_pos' (by grind))
  have e : (A + 1) * (ε * (A + 1 + B)⁻¹) + B * (ε * (A + 1 + B)⁻¹) = ε := by grind
  generalize ε * (A + 1 + B)⁻¹ = δ at *
  obtain ⟨N1, h1⟩ := h 1 (by grind)
  obtain ⟨N2, h2⟩ := h δ hδ
  obtain ⟨N3, h3⟩ := h' δ hδ
  refine ⟨N1 + N2 + N3, fun n hn => ?_⟩
  have c1 := h1 n (by omega)
  have c2 := h2 n (by omega)
  have c3 := h3 n (by omega)
  have p1 := mul_le_of_abs (x := x n) (y := x' n - y') (a := A + 1) (b := δ) (by grind) (by grind) (by grind) c3.1
  have p2 := mul_le_of_abs (x := x n) (y := y' - x' n) (a := A + 1) (b := δ) (by grind) (by grind) (by grind) c3.2
  have p3 := mul_le_of_abs (x := y') (y := x n - y) (b := δ) b1 b2 (by grind) c2.1
  have p4 := mul_le_of_abs (x := y') (y := y - x n) (b := δ) b1 b2 (by grind) c2.2
  show x n * x' n - y * y' ≤ ε ∧ y * y' - x n * x' n ≤ ε
  grind

end Exp

open Real Exp

/-- exp x = ∑_k x^k / k!, the limit of the partial sums, for every real x. -/
noncomputable def exp (x : ℝ) : ℝ := Classical.choose (Real.complete (S x) (S_cau Real.archimedean x))

theorem exp_isLim (x : ℝ) : IsLim (S x) (exp x) :=
  Classical.choose_spec (Real.complete (S x) (S_cau Real.archimedean x))

theorem exp_add (a b : ℝ) : exp (a + b) = exp a * exp b := by
  obtain ⟨A, hA, a1, a2⟩ := exists_abs a
  obtain ⟨B, hB, b1, b2⟩ := exists_abs b
  apply (exp_isLim (a + b)).eq_of_near ((exp_isLim a).mul (exp_isLim b))
  intro ε hε
  obtain ⟨N, hN⟩ := tail_small Real.archimedean (A := A + B) (by grind) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n n hn
  have := defect_abs a1 a2 b1 b2 n
  have := square_le hA hB n
  show S (a + b) n - S a n * S b n ≤ ε ∧ S a n * S b n - S (a + b) n ≤ ε
  grind

theorem exp_neg_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : Nat) :
    S (-x) (2 * m) ≤ exp (-x) ∧ exp (-x) ≤ S (-x) (2 * m + 1) :=
  ⟨(exp_isLim _).ge (2 * m) (fun n hn => (alt_bounds h0 h1 m n hn).1),
   (exp_isLim _).le (2 * m + 1) (fun n hn => (alt_bounds h0 h1 m n (by omega)).2 hn)⟩

theorem exp_neg_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) ∧ exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have a := (exp_neg_taylor h0 h1 2).1
  have b := (exp_neg_taylor h0 h1 1).2
  rw [show 2 * 2 = 4 from rfl, (S_small _).2.2.2] at a
  rw [show 2 * 1 + 1 = 3 from rfl, (S_small _).2.2.1] at b
  rw [show 1 - x + x ^ 2 / 2 - x ^ 3 / 6 = 1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 by grind,
    show 1 - x + x ^ 2 / 2 = 1 + -x + (-x) ^ 2 / 2 by grind]
  exact ⟨a, b⟩

theorem exp_zero : exp 0 = 1 := by
  have := exp_neg_bounds (x := 0) (by grind) (by grind)
  rw [show -(0 : ℝ) = 0 by grind] at this
  grind

theorem exp_mul_exp_neg (a : ℝ) : exp a * exp (-a) = 1 := by
  rw [← exp_add, show a + -a = 0 by grind, exp_zero]

theorem exp_ne_zero (a : ℝ) : exp a ≠ 0 := fun h => by
  have := exp_mul_exp_neg a
  rw [h, Semiring.zero_mul] at this
  exact Field.zero_ne_one this

theorem exp_pos (a : ℝ) : 0 < exp a := by
  have := OrderedRing.sq_pos (exp_ne_zero (a / 2))
  rwa [Semiring.pow_two, ← exp_add, show a / 2 + a / 2 = a by grind] at this

theorem exp_neg (a : ℝ) : exp (-a) = (exp a)⁻¹ :=
  Field.eq_inv_of_mul_eq_one (by rw [CommSemiring.mul_comm]; exact exp_mul_exp_neg a)

theorem exp_nat_mul (j : Nat) (a : ℝ) : exp (j * a) = exp a ^ j := by
  induction j with
  | zero => rw [Semiring.pow_zero, Noise.cast_zero, Semiring.zero_mul, exp_zero]
  | succ j ih => rw [Semiring.pow_succ, ← ih, ← exp_add, Noise.cast_add, Noise.cast_one]; congr 1; grind

theorem add_one_le_exp (x : ℝ) : 1 + x ≤ exp x := by
  by_cases h : 0 ≤ x
  · exact (exp_isLim x).ge 2 (fun n hn => by have := S_mono h hn; rwa [(S_small x).2.1] at this)
  · by_cases h' : -1 ≤ x
    · have := (exp_neg_taylor (x := -x) (by grind) (by grind) 1).1
      rwa [show - -x = x by grind, show 2 * 1 = 2 from rfl, (S_small x).2.1] at this
    · have := exp_pos x; grind

theorem exp_le_exp {a b : ℝ} (h : a ≤ b) : exp a ≤ exp b := by
  have h1 := add_one_le_exp (b - a)
  have h3 := Noise.mul_le_left (Std.le_of_lt (exp_pos a)) (show 1 ≤ exp (b - a) by grind)
  rwa [← exp_add, show a + (b - a) = b by grind, Semiring.mul_one] at h3

theorem ofRat_S (a : Rat) (n : Nat) : ofRat (S a n) = S (ofRat a) n := by
  induction n with
  | zero => rw [S_zero, S_zero]; rfl
  | succ n ih => rw [S_succ, S_succ, ofRat_add, ih, term, term, ofRat_div, ofRat_pow]; rfl

end Sig
