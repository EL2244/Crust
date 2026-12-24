import Rime.Proof.Lemmas.Laws.GHermMehlerPt2
import Rime.Proof.Lemmas.Sampler.SHermBasic

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S
open Mldsa.LawG

theorem mehler_eq_gN {A W : ℝ} (hA : 0 < A) (hAW : A < W) (l X : ℝ) :
    mehler (√A / √W) (X / √W) (l / √A) = gN (W - A) (X - l) / gN W X := by
  have hW : 0 < W := hA.trans hAW
  have hU : 0 < W - A := sub_pos.2 hAW
  have sA := Real.sqrt_pos.2 hA
  have sW := Real.sqrt_pos.2 hW
  have sU := Real.sqrt_pos.2 hU
  have hA2 : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hW2 : √W ^ 2 = W := Real.sq_sqrt hW.le
  have h1 : 1 - (√A / √W) ^ 2 = (W - A) / W := by rw [div_pow, hA2, hW2]; field_simp
  have h2 : √(1 - (√A / √W) ^ 2) = √(W - A) / √W := by
    rw [h1, Real.sqrt_div hU.le]
  unfold mehler gN
  rw [h2]
  have e1 : X / √W - √A / √W * (l / √A) = (X - l) / √W := by field_simp
  rw [e1, h1]
  have e2 : -((X - l) / √W) ^ 2 / (2 * ((W - A) / W)) + (X / √W) ^ 2 / 2 =
      -(X - l) ^ 2 / (2 * (W - A)) - (-X ^ 2 / (2 * W)) := by
    rw [div_pow, div_pow, hW2]; field_simp; ring
  rw [e2, Real.exp_sub]
  have e3 : √(2 * Real.pi * (W - A)) = √(2 * Real.pi) * √(W - A) := Real.sqrt_mul (by positivity) _
  have e4 : √(2 * Real.pi * W) = √(2 * Real.pi) * √W := Real.sqrt_mul (by positivity) _
  rw [e3, e4]
  have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi)
  field_simp

theorem hasSum_S0 {A W : ℝ} (hA : 0 < A) (hAW : A < W) (l X : ℝ) (a : ℕ → ℝ)
    (ha : ∀ n, a n = √A ^ n * He n (l / √A) / (n ! : ℝ)) :
    HasSum (fun n => a n * psi W X n) (gN (W - A) (X - l) / gN W X) := by
  have hW : 0 < W := hA.trans hAW
  have sA := Real.sqrt_pos.2 hA
  have sW := Real.sqrt_pos.2 hW
  have hρ0 : 0 ≤ √A / √W := by positivity
  have hρ1 : √A / √W < 1 := by
    rw [div_lt_one sW]; exact Real.sqrt_lt_sqrt hA.le hAW
  have hm := herm_mehler (√A / √W) (X / √W) (l / √A) hρ0 hρ1
  rw [mehler_eq_gN hA hAW] at hm
  convert hm using 1
  funext n
  rw [ha, psi_eq_He hW]
  unfold h
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsf : √(n ! : ℝ) ^ 2 = (n ! : ℝ) := Real.sq_sqrt hf.le
  have hsf0 : 0 < √(n ! : ℝ) := Real.sqrt_pos.2 hf
  rw [div_pow, inv_pow]
  field_simp
  rw [hsf]
  ring

end Rime.Lemmas.Sampler.S
