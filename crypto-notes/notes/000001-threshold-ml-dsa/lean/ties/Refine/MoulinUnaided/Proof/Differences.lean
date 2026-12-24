import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
/-! # Differences of order t vanish just on polynomials of degree below t -/
noncomputable section
namespace Refine.MoulinUnaided
open Finset Polynomial fwdDiff

variable {K : Type} [Field K]
theorem diff_sum (t i : ℕ) (y : ℕ → K) :
    (Δ_[1])^[t] y i = ∑ k ∈ range (t + 1), ((-1 : ℤ) ^ (t - k) * t.choose k) • y (i + k) := by
  simpa using fwdDiff_iter_eq_sum_shift (1 : ℕ) y t i
theorem diff_congr {t i : ℕ} {y z : ℕ → K} (h : ∀ k ≤ t, y (i + k) = z (i + k)) : (Δ_[1])^[t] y i = (Δ_[1])^[t] z i := by
  rw [diff_sum, diff_sum]
  exact sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
theorem diff_poly {t : ℕ} {f : K[X]} (hf : f.degree < t) (i : ℕ) : (Δ_[1])^[t] (fun j : ℕ => f.eval (j : K)) i = 0 := by
  by_cases h0 : f = 0
  · subst h0; rw [diff_sum]; simp
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((natDegree_lt_iff_degree_lt h0).2 hf)) (i : K)
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [diff_sum]
  simpa using h
/-- Values at 0, 1, ..., n - 1 lie on a polynomial of degree below t just when their differences of order t are 0. -/
theorem diff_iff {t n : ℕ} (inj : Set.InjOn (fun i : ℕ => (i : K)) (range t : Finset ℕ)) (y : ℕ → K) :
    (∀ i, i + t < n → (Δ_[1])^[t] y i = 0) ↔ ∃ f : K[X], f.degree < t ∧ ∀ i < n, f.eval (i : K) = y i := by
  constructor
  · intro h
    refine ⟨Lagrange.interpolate (range t) (fun i : ℕ => (i : K)) y, by simpa using Lagrange.degree_interpolate_lt y inj, ?_⟩
    set f := Lagrange.interpolate (range t) (fun i : ℕ => (i : K)) y with hf
    have deg : f.degree < t := (Lagrange.degree_interpolate_lt y inj).trans_eq (by rw [card_range])
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases lt : i < t
      · exact Lagrange.eval_interpolate_at_node y inj (mem_range.2 lt)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + t := ⟨i - t, by omega⟩
      have h1 := h j hi
      have h2 := diff_poly deg j
      rw [diff_sum, sum_range_succ] at h1 h2
      have h3 : ∑ k ∈ range t, ((-1 : ℤ) ^ (t - k) * t.choose k) • f.eval ((j + k : ℕ) : K) =
          ∑ k ∈ range t, ((-1 : ℤ) ^ (t - k) * t.choose k) • y (j + k) :=
        sum_congr rfl fun k hk => by rw [ih (j + k) (by have := mem_range.1 hk; omega) (by have := mem_range.1 hk; omega)]
      rw [h3] at h2
      have := h2.trans h1.symm
      simpa using this
  · rintro ⟨f, deg, h⟩ i hi
    rw [← diff_poly deg i]
    exact diff_congr fun k hk => (h _ (by omega)).symm
theorem cast_injOn {m t : ℕ} (h : t ≤ m) : Set.InjOn (fun i : ℕ => (i : ZMod m)) (range t : Finset ℕ) := by
  intro a ha b hb e
  have ha : a < t := by simpa using ha
  have hb : b < t := by simpa using hb
  have := (ZMod.natCast_eq_natCast_iff' a b m).1 e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
end Refine.MoulinUnaided
