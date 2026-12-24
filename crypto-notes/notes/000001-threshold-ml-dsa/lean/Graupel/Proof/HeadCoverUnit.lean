import Common.Laws
import Graupel.Statement.RejectionSimulator
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

section
variable {α : Type} [Fintype α]
theorem mean_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)
theorem mean_add (f g : α → ℝ) : uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp only [uniformMean, sum_add_distrib, add_div]
theorem mean_mul (c : ℝ) (f : α → ℝ) : uniformMean (fun a => c * f a) = c * uniformMean f := by
  simp only [uniformMean, ← mul_sum, mul_div_assoc]
theorem mean_const [Nonempty α] (c : ℝ) : uniformMean (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformMean, sum_const, card_univ, nsmul_eq_mul]; field_simp
theorem mean_equiv (e : α ≃ α) (f : α → ℝ) : uniformMean (fun a => f (e a)) = uniformMean f := by
  rw [uniformMean, uniformMean, e.sum_comp]
theorem mean_prod {n : ℕ} (f : Fin n → α → ℝ) : uniformMean (fun φ : Fin n → α => ∏ i, f i (φ i)) = ∏ i, uniformMean (f i) := by
  simp only [uniformMean, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow]
  rw [Fintype.prod_sum]
end

def rowsA : List (ℕ × ℕ) := [(36, 14), (28, 7), (26, 4), (27, 7), (38, 10), (17, 16), (35, 22), (26, 24), (26, 26),
  (21, 31), (19, 27), (17, 32), (19, 32), (17, 40), (16, 137)]
def rowsB : List (ℕ × ℕ) := [(40, 27), (36, 21), (32, 25), (32, 41), (28, 49), (28, 68), (24, 77), (24, 63), (20, 75),
  (20, 99), (20, 112), (16, 134), (16, 137), (16, 202), (16, 140)]
def signed (rows : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  (17, 0) :: rows.map (fun r => (r.1, (r.2 : ℤ))) ++ rows.reverse.map (fun r => (r.1, -(r.2 : ℤ))) ++ [(16, 0)]
def expand (l : List (ℕ × ℤ)) : List ℤ := l.flatMap fun r => List.replicate r.1 r.2
def wsum {R : Type} [Semiring R] (g : ℤ → R) (l : List (ℕ × ℤ)) : R := (l.map fun r => r.1 * g r.2).sum

theorem listA : (List.finRange 769).map (fun i : Fin 769 => step0 i) = expand (signed rowsA) := by decide +kernel
theorem listB : (List.finRange 769).map (fun i : Fin 769 => step1 i) = expand (signed rowsB) := by decide +kernel
theorem sum_expand {R : Type} [Semiring R] (g : ℤ → R) (l : List (ℕ × ℤ)) : ((expand l).map g).sum = wsum g l := by
  induction l with
  | nil => simp [expand, wsum]
  | cons r l ih => simp only [expand, wsum] at ih; simp [expand, wsum, ih]
theorem sumA {R : Type} [Semiring R] (g : ℤ → R) : ∑ φ : ZP, g (step0 φ) = wsum g (signed rowsA) := by
  rw [← sum_expand, ← listA, List.map_map]; exact Fin.sum_univ_def (n := 769) fun i => g (step0 i)
theorem sumB {R : Type} [Semiring R] (g : ℤ → R) : ∑ φ : ZP, g (step1 φ) = wsum g (signed rowsB) := by
  rw [← sum_expand, ← listB, List.map_map]; exact Fin.sum_univ_def (n := 769) fun i => g (step1 i)
theorem wsum_signed (g : ℤ → ℝ) (rows : List (ℕ × ℕ)) :
    wsum g (signed rows) = 33 * g 0 + (rows.map fun r => r.1 * (g r.2 + g (-r.2))).sum := by
  simp only [wsum, signed, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_map,
    List.map_reverse, List.sum_reverse, mul_add, List.sum_map_add, List.map_nil, List.sum_nil, Function.comp_def]
  push_cast; ring

theorem tables : ∀ i : Fin 769, let φ : ZP := i
    step0 (-φ) = -step0 φ ∧ step1 (-φ) = -step1 φ ∧ |step0 φ| ≤ 137 ∧ |step1 φ| ≤ 202 := by decide +kernel
theorem unit_neg (φ : ZP × ZP) : unitValue (-φ) = -unitValue φ := by
  simp only [unitValue, Prod.fst_neg, Prod.snd_neg, (tables φ.1).1, (tables φ.2).2.1]; ring
theorem unit_le (φ : ZP × ZP) : |unitValue φ| ≤ 339 :=
  (abs_add_le _ _).trans (by have := (tables φ.1).2.2.1; have := (tables φ.2).2.2.2; omega)
theorem card_pair : (Fintype.card (ZP × ZP) : ℝ) = 769 ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; norm_num

def mom (k : ℕ) : ℤ := wsum (fun a => wsum (fun b => (a + b) ^ k) (signed rowsB)) (signed rowsA)
def moms : List ℤ := [591361, 0, 4818177190, 0, 117769846679230, 0, 4797712302687298510, 0, 273621356523434611440190, 0,
  20016911958212525373723264430, 0, 1747566268152537192555366817928350]
theorem mom_eq : ∀ k < 13, mom k = moms.getD k 0 := by decide +kernel
theorem mean_pow (k : ℕ) : uniformMean (fun φ => (unitValue φ : ℝ) ^ k) = mom k / 769 ^ 2 := by
  have : ∑ φ, unitValue φ ^ k = mom k := by
    rw [Fintype.sum_prod_type, mom, ← sumA]
    exact sum_congr rfl fun a _ => sumB fun b => (step0 a + b) ^ k
  rw [uniformMean, card_pair, ← this]; push_cast; rfl
theorem mean_poly (c : ℕ → ℝ) : uniformMean (fun φ => ∑ m ∈ range 13, c m * (unitValue φ : ℝ) ^ m) =
    ∑ m ∈ range 13, c m * (moms.getD m 0 / 769 ^ 2) := by
  rw [uniformMean, sum_comm, sum_div]
  refine sum_congr rfl fun m hm => ?_
  rw [← mom_eq m (mem_range.1 hm), ← mean_pow, ← mean_mul]; rfl
end Graupel.Proof.Head.Cov
