import Refine.GraupelReshare.Proof.Values
import Graupel.Keygen.Checks.Statement
import Mathlib.LinearAlgebra.Lagrange
/-! # Values on one polynomial, tested through the first T points -/
noncomputable section
namespace Refine.GraupelKeygen.Shares
open Classical Finset Polynomial
open Refine.GraupelReshare.Values (prodOff)
open _root_.Graupel.Keygen.Checks (OnPoly)
variable (p T : ℕ)

/-- The weight of the point a among the points 1 to T in the value at u. -/
def wt (u a : ℕ) : ZMod p := prodOff p (List.range' 1 T) u a * (prodOff p (List.range' 1 T) a a)⁻¹
/-- The value at u of the polynomial through the first T values. -/
def through (y : ℕ → ZMod p) (u : ℕ) : ZMod p := ∑ i ∈ range T, wt p T u (i + 1) * y (i + 1)

theorem prodOff_eq (u a : ℕ) : prodOff p (List.range' 1 T) u a = ∏ j ∈ (Icc 1 T).erase a, ((u : ZMod p) - j) := by
  rw [prodOff, ← List.prod_toFinset _ ((List.nodup_range' ..).filter _)]
  refine prod_congr ?_ fun _ _ => rfl
  ext m
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, mem_erase, mem_Icc, ne_eq, decide_not, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]
  omega

variable [Fact p.Prime]
theorem eval_through (y : ℕ → ZMod p) (u : ℕ) :
    (Lagrange.interpolate (Icc 1 T) (fun n : ℕ => (n : ZMod p)) y).eval (u : ZMod p) = through p T y u := by
  rw [Lagrange.interpolate_apply, eval_finset_sum, through, range_eq_Ico, sum_Ico_add' (fun i => wt p T u i * y i) 0 T 1]
  refine sum_congr (by ext m; simp only [mem_Icc, mem_Ico]; omega) fun i _ => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod, mul_comm, wt, prodOff_eq, prodOff_eq, ← prod_inv_distrib, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ => by simp [Lagrange.basisDivisor, mul_comm]

theorem onPoly_iff {N : ℕ} (hp : 128 < p) (hT : T ≤ N) (hN : N ≤ 128) (a : ZMod p) (y : ℕ → ZMod p) :
    OnPoly T (Icc 1 N) a y ↔ through p T y 0 = a ∧ ∀ x, T ≤ x → x < N → through p T y (x + 1) = y (x + 1) := by
  have inj : Set.InjOn (fun n : ℕ => (n : ZMod p)) (Icc 1 T : Finset ℕ) := fun i hi j hj e => by
    have hi := (mem_Icc.1 (mem_coe.1 hi)).2; have hj := (mem_Icc.1 (mem_coe.1 hj)).2
    have := (ZMod.natCast_eq_natCast_iff' i j p).1 e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have card : #(Icc 1 T) = T := by simp
  constructor
  · rintro ⟨f, hf, h0, hy⟩
    have e : f = Lagrange.interpolate (Icc 1 T) (fun n : ℕ => (n : ZMod p)) y :=
      Lagrange.eq_interpolate_of_eval_eq _ inj (by rwa [card]) fun i hi => hy i (by simp only [mem_Icc] at hi ⊢; omega)
    refine ⟨?_, fun x h1 h2 => ?_⟩
    · rw [← eval_through, ← e, Nat.cast_zero, h0]
    · rw [← eval_through, ← e, hy _ (by simp only [mem_Icc]; omega)]
  · rintro ⟨h0, hy⟩
    refine ⟨Lagrange.interpolate (Icc 1 T) (fun n : ℕ => (n : ZMod p)) y, ?_, ?_, fun i hi => ?_⟩
    · have := Lagrange.degree_interpolate_lt (r := y) inj
      rwa [card] at this
    · rw [← h0, ← eval_through, Nat.cast_zero]
    · rw [mem_Icc] at hi
      by_cases h : i ≤ T
      · exact Lagrange.eval_interpolate_at_node _ inj (mem_Icc.2 ⟨hi.1, h⟩)
      · obtain ⟨x, rfl⟩ : ∃ x, i = x + 1 := ⟨i - 1, by omega⟩
        rw [eval_through, hy x (by omega) (by omega)]
end Refine.GraupelKeygen.Shares
