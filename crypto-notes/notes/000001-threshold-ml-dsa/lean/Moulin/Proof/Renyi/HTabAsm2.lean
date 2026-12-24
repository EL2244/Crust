import Moulin.Model.Renyi.Defs

open Finset

namespace Moulin.Proof.Renyi.H.Asm

lemma mehler_eq (z a b : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    mehler z a b = (√(1 - z ^ 2))⁻¹ *
      Real.exp (z / (2 * (1 + z)) * (a ^ 2 + b ^ 2) - z / (2 * (1 - z ^ 2)) * (a - b) ^ 2) := by
  unfold mehler
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + z ≠ 0 := by linarith
  congr 2
  field_simp
  ring

def Gt (D : ℕ) (Gl : ℕ → ℕ) (GD : ℕ) (s s' : ℕ) : ℕ :=
  if ((s : ℤ) - s').natAbs ≤ D then Gl ((D : ℤ) + s' - s).toNat else GD

lemma gfac (P D : ℕ) (Gl : ℕ → ℕ) (GD : ℕ) (gg : ℝ) (hg : 0 ≤ gg)
    (hG : ∀ j ≤ 2 * D, Real.exp (-(gg * ((j : ℝ) - D) ^ 2)) * 2 ^ P ≤ Gl j)
    (hGD : Real.exp (-(gg * (D : ℝ) ^ 2)) * 2 ^ P ≤ GD) (s s' : ℕ) :
    Real.exp (-(gg * ((s : ℝ) - s') ^ 2)) * 2 ^ P ≤ Gt D Gl GD s s' := by
  unfold Gt
  split_ifs with hd
  · have hj : (((D : ℤ) + s' - s).toNat) ≤ 2 * D := by omega
    have hjj := hG _ hj
    have e : (((((D : ℤ) + s' - s).toNat : ℕ) : ℝ) - D) ^ 2 = ((s : ℝ) - s') ^ 2 := by
      have h0 : (((D : ℤ) + s' - s).toNat : ℤ) = (D : ℤ) + s' - s := Int.toNat_of_nonneg (by omega)
      have h1 : ((((D : ℤ) + s' - s).toNat : ℕ) : ℝ) = (((D : ℤ) + s' - s : ℤ) : ℝ) := by
        exact_mod_cast h0
      rw [h1]; push_cast; ring
    rwa [e] at hjj
  · have hd' : (D : ℝ) ^ 2 ≤ ((s : ℝ) - s') ^ 2 := by
      have h1 : (D : ℤ) ≤ |(s : ℤ) - s'| := by rw [Int.abs_eq_natAbs]; omega
      have h2 : (D : ℝ) ≤ |(s : ℝ) - s'| := by
        have := (Int.cast_le (R := ℝ)).2 h1
        push_cast at this; exact this
      rw [← sq_abs ((s : ℝ) - s')]
      have : (0 : ℝ) ≤ D := by positivity
      nlinarith
    have := Real.exp_le_exp.2 (show -(gg * ((s : ℝ) - s') ^ 2) ≤ -(gg * (D : ℝ) ^ 2) by nlinarith)
    calc _ ≤ Real.exp (-(gg * (D : ℝ) ^ 2)) * 2 ^ P := by gcongr
      _ ≤ _ := hGD

lemma term (P D : ℕ) (Ns Ns' Es Es' G : ℕ) (aa gg t t' : ℝ)
    (hE : Real.exp (aa * t ^ 2) * 2 ^ P ≤ Es) (hE' : Real.exp (aa * t' ^ 2) * 2 ^ P ≤ Es')
    (hGf : Real.exp (-(gg * (t - t') ^ 2)) * 2 ^ P ≤ G) :
    (Ns : ℝ) * Ns' * Real.exp (aa * (t ^ 2 + t' ^ 2) - gg * (t - t') ^ 2) ≤
      ((Ns * Es : ℕ) : ℝ) * ((Ns' * Es' : ℕ) : ℝ) * G / 2 ^ (3 * P) := by
  have hsplit : Real.exp (aa * (t ^ 2 + t' ^ 2) - gg * (t - t') ^ 2) =
      Real.exp (aa * t ^ 2) * Real.exp (aa * t' ^ 2) * Real.exp (-(gg * (t - t') ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hexp : (2 : ℝ) ^ (3 * P) = 2 ^ P * 2 ^ P * 2 ^ P := by rw [← pow_add, ← pow_add]; ring_nf
  rw [hsplit, le_div_iff₀ (by positivity), hexp]
  have h0 : (0 : ℝ) ≤ Ns := by positivity
  have h1 : (0 : ℝ) ≤ Ns' := by positivity
  calc (Ns : ℝ) * Ns' * (Real.exp (aa * t ^ 2) * Real.exp (aa * t' ^ 2) *
        Real.exp (-(gg * (t - t') ^ 2))) * (2 ^ P * 2 ^ P * 2 ^ P)
      = ((Ns : ℝ) * (Real.exp (aa * t ^ 2) * 2 ^ P)) * ((Ns' : ℝ) * (Real.exp (aa * t' ^ 2) * 2 ^ P)) *
          (Real.exp (-(gg * (t - t') ^ 2)) * 2 ^ P) := by ring
    _ ≤ ((Ns : ℝ) * Es) * ((Ns' : ℝ) * Es') * G := by gcongr
    _ = _ := by push_cast; ring

lemma split (D : ℕ) (Gl : ℕ → ℕ) (GD : ℕ) (A : ℕ → ℕ) (R : Finset ℕ) :
    ∑ s ∈ R, ∑ s' ∈ R, (A s : ℝ) * A s' * Gt D Gl GD s s' ≤
      ∑ s ∈ R, ∑ s' ∈ R, (A s : ℝ) * A s' *
        (if ((s : ℤ) - s').natAbs ≤ D then (Gl ((D : ℤ) + s' - s).toNat : ℝ) else 0) +
      (GD : ℝ) * (∑ s ∈ R, (A s : ℝ)) ^ 2 := by
  rw [pow_two, sum_mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s' _ => ?_
  unfold Gt
  have : (0 : ℝ) ≤ (GD : ℝ) * ((A s : ℝ) * A s') := by positivity
  split_ifs <;> push_cast <;> nlinarith

end Moulin.Proof.Renyi.H.Asm
