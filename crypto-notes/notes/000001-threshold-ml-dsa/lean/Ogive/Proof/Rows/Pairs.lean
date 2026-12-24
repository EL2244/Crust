import Ogive.Proof.Rows.Powers
import Ogive.Proof.Rows.Losses
/-! # Theorem 2 in numbers -/
noncomputable section
set_option exponentiation.threshold 900
namespace Ogive.Ints
open Real Common
open Rime.Constants (ec vector)

theorem pairs_K : ∀ r ∈ Pairs.rows, r.2 ≤ 12 := by decide +kernel
theorem exp_loss {x : ℝ} (h : x ≤ 1290) : exp (x / 4096) ≤ 1.3714 := by
  have e : exp (x / 4096) = exp (x / 4096 / 64) ^ 64 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le (exp_le_inv (y := 1290 / 4096 / 64) (by linarith) (by norm_num) (by norm_num)) 64).trans (by norm_num)
theorem toPairs : ToPairs := by
  rintro - drawn unf r h slots Γ ⟨e, e'⟩ hq 𝒜 q n cnt key target k0 t0 hk ht
  have one := Hop.chance_le_one (Pairs.game Unopened) 𝒜
  have f0 : 8 * (hashes q n : ℝ) / 2 ^ 256 ≤ Pairs.frontTerm (hashes q n) n := le_add_of_nonneg_left (by positivity)
  have a0 := rpow_nonneg k0 0.9996; have b0 := rpow_nonneg t0 0.9996
  have f1 : 0 ≤ 8 * (hashes q n : ℝ) / 2 ^ 256 := by positivity
  have z : (0 : ℝ) ≤ 1 / 2 ^ 218 := by positivity
  by_cases k1 : 1 ≤ key
  · linarith [one_le_rpow k1 (show (0 : ℝ) ≤ 0.9996 by norm_num)]
  by_cases t1 : 1 ≤ target
  · linarith [one_le_rpow t1 (show (0 : ℝ) ≤ 0.9996 by norm_num)]
  by_cases big : 2 ^ 256 ≤ hashes q n
  · have : (2 : ℝ) ^ 256 ≤ hashes q n := by exact_mod_cast big
    have : 1 ≤ 8 * (hashes q n : ℝ) / 2 ^ 256 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have near : Γ.D.Near Γ.ρ vector r.1.nonceError := by rw [e, e']; exact drawn _ (List.mem_append_right _ (List.mem_map_of_mem h))
  refine (unf slots Γ r.2 4096 _ _ (by rw [e]; exact h) (by norm_num) near 𝒜 q n cnt).trans ?_
  rw [add_assoc]
  refine add_le_add_right ?_ _
  have q' : (Γ.Qa : ℝ) ≤ 12 * 2 ^ 64 := by exact_mod_cast hq.trans (by have := pairs_K r h; omega)
  have q0 : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  obtain ⟨c0, c1⟩ := ec_pow (n := Γ.Qa) (by linarith)
  obtain ⟨d0, d1⟩ := ec_pow (n := 2 * Γ.Qa) (by push_cast; linarith)
  obtain ⟨g0, g1⟩ := fresh_small (m := Γ.Qa) (by linarith) (not_le.1 big).le
  have l : exp (Pairs.loss Γ.ρ 4096 Γ.Qa / 4096) ≤ 1.3714 := exp_loss (by rw [e]; exact (loss_row h hq).trans (by split_ifs <;> norm_num))
  have s0 : 0 ≤ Pairs.ε₃ Γ := by unfold Pairs.ε₃; positivity
  have s1 : Pairs.ε₃ Γ ≤ 1 / 2 ^ 301 := by unfold Pairs.ε₃; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have G : exp (vector + Γ.Qa * r.1.nonceError) ≤ 1.001 := by
    obtain ⟨u0, u1⟩ := unit_le; obtain ⟨v0, v1⟩ := vector_mem; obtain ⟨n0, n1, -⟩ := nonceError_le r.1
    have := mul_le_mul q' n1 n0 (by positivity)
    exact (exp_le_inv (y := 0.0007) (by linarith) (by norm_num) (by norm_num)).trans (by norm_num)
  have X0 : 0 ≤ key + target + Pairs.ε₃ Γ := by positivity
  have inner := (rpow_mono (p := 1 - 1 / 4096) (mul_le_of (by linarith) d1 (add_le_add_left (add_le_add hk ht) (Pairs.ε₃ Γ)) X0) (by positivity)
    (by norm_num) (by norm_num)).trans (mul_rpow_le (by norm_num) X0 (by norm_num))
  have Y0 := rpow_nonneg X0 (1 - 1 / 4096)
  have core : Pairs.coreTerm Γ 4096 (hashes q n) (Pairs.keyTerm (Pairs.front 𝒜)) (Pairs.targetTerm (Pairs.front 𝒜)) ≤
      Pairs.ε₂ Γ (hashes q n) + 1.372 * (key + target + Pairs.ε₃ Γ) ^ (1 - 1 / 4096 : ℝ) :=
    add_le_add_right ((mul_le_of (by positivity) (mul_le_mul c1 l (exp_pos _).le (by norm_num)) inner (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) Y0)) _
  have p0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ 14 := by norm_num
  have p1 : (1 - 1 / 2 ^ 14 : ℝ) ≤ 1 := by norm_num
  have outer := (rpow_mono (p := 1 - 1 / 2 ^ 14) core (add_nonneg g0 (by positivity)) (by norm_num) p1).trans
    ((rpow_add_le_add_rpow g0 (by positivity) p0 p1).trans (add_le_add (rpow_tiny 300 g0 g1 (by norm_num)) (mul_rpow_le (by norm_num) Y0 p1)))
  rw [← rpow_mul X0] at outer
  have w0 : (0.9996 : ℝ) ≤ (1 - 1 / 4096) * (1 - 1 / 2 ^ 14) := by norm_num
  have w1 : ((1 - 1 / 4096) * (1 - 1 / 2 ^ 14) : ℝ) ≤ 1 := by norm_num
  generalize ((1 - 1 / 4096) * (1 - 1 / 2 ^ 14) : ℝ) = w at outer w0 w1
  have split := (rpow_add_le_add_rpow (add_nonneg k0 t0) s0 (by linarith) w1).trans (add_le_add
    ((rpow_add_le_add_rpow k0 t0 (by linarith) w1).trans (add_le_add (rpow_le_rpow_of_exponent_ge' k0 (not_le.1 k1).le (by norm_num) w0)
      (rpow_le_rpow_of_exponent_ge' t0 (not_le.1 t1).le (by norm_num) w0))) (rpow_tiny 300 s0 s1 (by push_cast; linarith)))
  have last := mul_le_of (exp_pos _).le G (outer.trans (add_le_add_right (mul_le_mul_of_nonneg_left split (by norm_num)) _)) (by positivity)
  refine (add_le_add_right last _).trans ?_
  unfold Pairs.εA
  linarith
end Ogive.Ints
