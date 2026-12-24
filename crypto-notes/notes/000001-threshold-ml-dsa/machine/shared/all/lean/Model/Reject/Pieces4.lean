import Model.Reject.Pieces1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace PiecesAux

theorem sumTo_mono_len {a b : Nat} (h : a ≤ b) {f : Nat → ℝ} (hf : ∀ i, 0 ≤ f i) : sumTo a f ≤ sumTo b f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumTo_split]
  have := sumTo_nonneg (n := j) (f := fun i => f (a + i)) (fun i _ => hf _)
  grind

end PiecesAux
open PiecesAux

theorem many_le (n k0 : Nat) {χ B : ℝ} (h0 : 0 ≤ χ) (h1 : 2 * ((n : ℝ) * χ) ≤ 1) (hk : 0 < k0)
    (hB : ((n : ℝ) * χ) ^ k0 * (1 + 2 * ((n : ℝ) * χ) / ((k0 : ℝ) + 1)) ≤ B * (fact k0 : ℝ)) :
    sumTo n (fun k => if k0 ≤ k + 1 then (choose n (k + 1) : ℝ) * χ ^ (k + 1) else 0) ≤ B := by
  have x0 : 0 ≤ (n : ℝ) * χ := mul_nonneg' (Noise.cast_nonneg _) h0
  have s1 : ∀ k, (choose n k : ℝ) * χ ^ k ≤ term ((n : ℝ) * χ) k := fun k => by
    have a := Noise.cast_le (K := ℝ) (choose_le_pow n k)
    rw [Noise.cast_mul, Semiring.natCast_pow] at a
    have b := mul_le_right (pow_nonneg' h0 k) a
    have f := fact_pos' k
    apply Noise.le_of_mul_le f
    rw [term, CommSemiring.mul_pow]
    generalize ((fact k : Nat) : ℝ) = F at *
    generalize (n : ℝ) ^ k = P at *
    generalize χ ^ k = Q at *
    have : F * (P * Q / F) = P * Q := by grind
    grind
  generalize (n : ℝ) * χ = x at *
  have k1 : (0 : ℝ) < (k0 : ℝ) + 1 := by have := Noise.cast_nonneg (K := ℝ) k0; grind
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * ((k0 : ℝ) + 1) = x := ⟨x / ((k0 : ℝ) + 1), by grind⟩
  have ρ0 : 0 ≤ ρ := Noise.le_of_mul_le k1 (by grind)
  have ρ1 : 2 * ρ ≤ 1 := by
    have := mul_nonneg' ρ0 (Noise.cast_nonneg (K := ℝ) k0)
    grind
  have u0 := fun k => term_nonneg x0 k
  have step : ∀ j, term x (k0 + j + 1) ≤ ρ * term x (k0 + j) := fun j => by
    have a := term_succ x (k0 + j)
    have b := mul_nonneg' (u0 (k0 + j + 1)) (Noise.cast_nonneg (K := ℝ) j)
    rw [Noise.cast_add] at a
    apply Noise.le_of_mul_le k1
    generalize term x (k0 + j + 1) = s at *
    generalize term x (k0 + j) = t at *
    have e1 : ((k0 : ℝ) + 1) * (ρ * t) = t * x := by rw [← hρ]; grind
    have e2 : ((k0 : ℝ) + 1) * s + s * (j : ℝ) = t * x := by rw [← a]; grind
    rw [e1]
    generalize ((k0 : ℝ) + 1) * s = z at *
    grind
  have key : ∀ j, sumTo (k0 + j) (fun k => if k0 ≤ k + 1 then term x (k + 1) else 0) + 2 * ρ * term x (k0 + j)
      ≤ term x k0 * (1 + 2 * ρ) := fun j => by
    induction j with
    | zero =>
      rw [Nat.add_zero, sumTo_single k0 (k0 - 1) _ (by omega) (fun i _ _ => if_neg (by omega)), if_pos (by omega),
        show k0 - 1 + 1 = k0 by omega]
      grind
    | succ j ih =>
      rw [← Nat.add_assoc, sumTo_succ, if_pos (by omega)]
      have a := step j
      have b := mul_le_left (show 0 ≤ 2 * ρ by grind) a
      have d := mul_nonneg' (mul_nonneg' ρ0 (u0 (k0 + j))) (show 0 ≤ 1 - 2 * ρ by grind)
      generalize term x (k0 + j + 1) = s at *
      generalize term x (k0 + j) = t at *
      grind
  have s2 : sumTo n (fun k => if k0 ≤ k + 1 then (choose n (k + 1) : ℝ) * χ ^ (k + 1) else 0)
      ≤ sumTo n (fun k => if k0 ≤ k + 1 then term x (k + 1) else 0) :=
    sumTo_le (fun k _ => by
      split
      · exact s1 _
      · exact Std.le_refl _)
  have s3 := sumTo_mono_len (a := n) (b := k0 + n) (by omega) (f := fun k => if k0 ≤ k + 1 then term x (k + 1) else 0)
    (fun k => by
      split
      · exact u0 _
      · exact Std.le_refl _)
  have s4 := key n
  have s5 := mul_nonneg' ρ0 (u0 (k0 + n))
  have s6 : term x k0 * (1 + 2 * ρ) ≤ B := by
    have f := fact_pos' k0
    apply Noise.le_of_mul_le f
    have e : 2 * x / ((k0 : ℝ) + 1) = 2 * ρ := by grind
    rw [e] at hB
    rw [term]
    generalize ((fact k0 : Nat) : ℝ) = F at *
    generalize x ^ k0 = P at *
    have : F * (P / F * (1 + 2 * ρ)) = P * (1 + 2 * ρ) := by grind
    grind
  grind

end Rej
