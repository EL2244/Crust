import Faest.Proof.SepDefs
import Faest.Proof.Padm
import Faest.Proof.Levels
/-! The numbers of the separation. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal

theorem pow_anti {y : Rat} (h0 : 0 ≤ y) (h1 : y ≤ 1) {m n : Nat} (h : m ≤ n) : y ^ n ≤ y ^ m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg h0 : 0 ≤ y ^ k)
    exact Rat.le_trans (by rwa [Rat.mul_one] at this) ih

theorem small_pow {p : Rat} {n : Nat} (h0 : 0 ≤ p) (h1 : p ≤ 33 / 2 ^ 21) (hn : 1 - 33 / 2 ^ 20 ≤ n * p) :
    (1 - p) ^ n ≤ 0.36998 := by
  have e21 : (2 : Rat) ^ 21 = 2097152 := by decide +kernel
  have e20 : (2 : Rat) ^ 20 = 1048576 := by decide +kernel
  rw [e21] at h1; rw [e20] at hn
  have hy : 0 ≤ 1 - p := by grind
  have a1 := pow_anti hy (by grind) (Nat.div_mul_le_self n 180)
  rw [rat_pow_mul] at a1
  have a2 := one_sub_pow_le h0 (by grind) (n / 180)
  have a3 : (n : Rat) ≤ (n / 180 : Nat) * 180 + 180 := by
    have : n ≤ n / 180 * 180 + 180 := by omega
    exact_mod_cast this
  have a4 := Rat.mul_le_mul_of_nonneg_right a3 h0
  have a5 : 0 ≤ (1 - p) ^ (n / 180) := Rat.pow_nonneg hy
  generalize (1 - p) ^ (n / 180) = z at *
  generalize ((n / 180 : Nat) : Rat) = m at *
  have a6 : 0 ≤ m * p - 0.0055396 := by grind
  have a7 : z ≤ 1 / 1.0055396 := by have := Rat.mul_nonneg a5 a6; grind
  exact Rat.le_trans a1 (Rat.le_trans (pow_le_pow_of_le a5 a7 _) (by decide +kernel))

theorem inv_pow_le {a b : Nat} (h : b ≤ a) : (1 : Rat) / 2 ^ a ≤ 1 / 2 ^ b := by
  have e (n : Nat) : (1 : Rat) / 2 ^ n = (1 / 2) ^ n := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ← ih]; simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  rw [e, e]; exact pow_anti (by decide +kernel) (by decide +kernel) h

theorem figure_of {C : Ctx} (h : Good C) (a) : Figure C a := by
  intro qs hq ha hg
  obtain ⟨ht, hb, hm, -⟩ := h.sizes
  have hγ : gammaHidden C.bStar C.muBlocks qs ≤ 1.00001 := by
    have : qs * C.bStar * C.muBlocks ≤ 2 ^ 64 * 2 ^ 11 * 32 := Nat.mul_le_mul (Nat.mul_le_mul hq hb) hm
    have h1 : ((qs * C.bStar * C.muBlocks : Nat) : Rat) ≤ (2 ^ 64 * 2 ^ 11 * 32 : Nat) := Rat.natCast_le_natCast.2 this
    have h2 := div_le_div_right' (c := 2 ^ 128) (by decide +kernel) h1
    have h3 : ((2 ^ 64 * 2 ^ 11 * 32 : Nat) : Rat) / 2 ^ 128 ≤ 0.000001 := by decide +kernel
    unfold gammaHidden
    generalize ((qs * C.bStar * C.muBlocks : Nat) : Rat) / 2 ^ 128 = u at *
    have := inv_anti (a := 0.999999) (b := 1 - u) (by decide +kernel) (by grind)
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_trans this (by decide +kernel)
  have g1 : 1 ≤ C.g := Nat.le_add_left _ _
  have x1 := inv_pow_le ha
  have G1 := inv_pow_le g1
  have pa : (0 : Rat) < 2 ^ a := Rat.pow_pos (by decide)
  have pg : (0 : Rat) < 2 ^ C.g := Rat.pow_pos (by decide)
  have x0 : (0 : Rat) ≤ 1 / 2 ^ a := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 pa)
  have G0 : (0 : Rat) ≤ 1 / 2 ^ C.g := by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 pg)
  have one : (1 : Rat) ≤ qs * (C.P.tau * (1 / 2 ^ a) * (1 / 2 ^ C.g)) := by
    have h1 : ((2 ^ (a + C.g) : Nat) : Rat) ≤ (C.P.tau * qs : Nat) := Rat.natCast_le_natCast.2 hg
    rw [Rat.natCast_pow, Rat.natCast_mul, Swap.pow_add'] at h1
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg x0 G0)
    have e1 : (2 : Rat) ^ a * (1 / 2 ^ a) = 1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel _ (by grind)
    have e2 : (2 : Rat) ^ C.g * (1 / 2 ^ C.g) = 1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel _ (by grind)
    have e0 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e0] at this
    generalize (1 : Rat) / 2 ^ a = x at *
    generalize (1 : Rat) / 2 ^ C.g = G at *
    rw [show (2 : Rat) ^ a * 2 ^ C.g * (x * G) = 2 ^ a * x * (2 ^ C.g * G) by grind, e1, e2, Rat.one_mul] at this
    rwa [show (qs : Rat) * (C.P.tau * x * G) = C.P.tau * qs * (x * G) by grind]
  have e : C.p1 a = (1 - (1 - 1 / 2 ^ a) ^ C.P.tau) * (1 / 2 ^ C.g) := by
    rw [p1, Rat.div_def _ (2 ^ C.g), Rat.div_def _ (2 ^ C.g), Rat.one_mul]
  have t0 : (0 : Rat) ≤ C.P.tau := Rat.natCast_nonneg
  have t1 : (C.P.tau : Rat) ≤ 33 := by exact_mod_cast ht
  have e20 : (2 : Rat) ^ 20 = 1048576 := by decide +kernel
  have e21 : (2 : Rat) ^ 21 = 2097152 := by decide +kernel
  rw [e20] at x1; rw [Rat.pow_one] at G1
  rw [e]
  generalize (1 : Rat) / 2 ^ a = x at *
  generalize (1 : Rat) / 2 ^ C.g = G at *
  have y0 : 0 ≤ (1 - x) ^ C.P.tau := Rat.pow_nonneg (by grind)
  have y1 := one_sub_pow_le x0 (by grind) C.P.tau
  generalize (1 - x) ^ C.P.tau = y at *
  have v0 : 0 ≤ C.P.tau * x := Rat.mul_nonneg t0 x0
  have v1 : C.P.tau * x ≤ 33 / 1048576 := by have := Rat.mul_le_mul_of_nonneg_right t1 x0; grind
  generalize (C.P.tau : Rat) * x = v at *
  have y2 : y ≤ 1 := by have := Rat.mul_nonneg y0 v0; grind
  -- 1 - y ≥ v (1 - v)
  have y3 : v * (1 - 33 / 1048576) ≤ 1 - y := by
    have a1 := Rat.mul_le_mul_of_nonneg_right y1 (show 0 ≤ 1 - v by grind)
    have a2 := Rat.mul_le_mul_of_nonneg_left v1 v0
    have a3 := Rat.mul_le_mul_of_nonneg_right y2 (Rat.mul_nonneg v0 v0)
    have a4 := Rat.mul_le_mul_of_nonneg_left y1 v0
    grind
  have w0 : 0 ≤ v * (1 - 33 / 1048576) := Rat.mul_nonneg v0 (by grind)
  have b1 := Rat.mul_le_mul_of_nonneg_right y3 G0
  have b2 : (1 - y) * G ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_left G1 (show 0 ≤ 1 - y by grind); grind
  have b3 := small_pow (p := v * (1 - 33 / 1048576) * G) (n := qs) (Rat.mul_nonneg w0 G0)
    (by rw [e21]; have := Rat.mul_le_mul_of_nonneg_left G1 w0; grind) (by rw [e20]; grind)
  have b4 := pow_le_pow_of_le (a := 1 - (1 - y) * G) (b := 1 - v * (1 - 33 / 1048576) * G) (by grind) (by grind) qs
  have b5 : 0 ≤ (1 - (1 - y) * G) ^ qs := Rat.pow_nonneg (by grind)
  have b6 := Rat.mul_le_mul_of_nonneg_right hγ b5
  have b7 : (1 : Rat) / 2 ^ 50 ≤ 0.000001 := by decide +kernel
  generalize (1 - (1 - y) * G) ^ qs = z at *
  generalize (1 : Rat) / 2 ^ 50 = ε at *
  grind

end Faest.Sep

namespace Faest
theorem separationNumbers : SeparationNumbers := fun s T b => by
  have h : ∀ s : ParamSet, let C := faest s (Levels.T0 _) false
    let a := s.sepBits
    let Fits a := C.sepSigs a ≤ 2 ^ 64 ∧ (C.P.tau + C.W) * C.sepSigs a + 2 * C.W ≤ 2 ^ (C.P.lam - a)
    (20 ≤ a ∧ a < C.P.lam ∧ 2 ^ (a + C.g) ≤ C.P.tau * C.sepSigs a ∧ Fits a ∧ ¬Fits (a + 1)) ∧
    (C.P.lam = 128 → 2 ^ (64 + C.g) ≤ C.P.tau * 2 ^ 64 ∧
      2 ^ 448 ≤ (0.6 / C.prpBrk 64 (2 ^ 64 + (C.P.tau + C.W) * 2 ^ 64 + 2 * C.W)) ^ 10) := fun s => by
    cases s <;> decide +kernel
  exact h s

theorem Sep.claim_zero (C : Ctx) (Q qs t) : C.hybridClaim 0 Q qs t =
    let ρ := C.renyi qs ^ C.nh
    ⟨ρ * (C.nh * (C.P.tau * qs) : Nat), ρ, 0, ρ, ρ * C.statPart Q qs, 0, C.work t (3 * qs + 1)⟩ := by
  have e (n : Nat) : (1 : Rat) ^ n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  simp only [Ctx.hybridClaim, Rat.add_zero, e, Rat.one_mul]

theorem hybridNumbers : HybridNumbers := fun s T b => by
  have h : ∀ s : ParamSet, let C := faest s (Levels.T0 _) false
    let a := s.sepBits - 1
    let qs := C.sepSigs a
    let ρ := C.renyi qs ^ C.nh
    let c : Ctx.Claim := ⟨ρ * (C.nh * (C.P.tau * qs) : Nat), ρ, 0, ρ, ρ * C.statPart (qs + 2 ^ 32) qs, 0,
      C.work (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W) (3 * qs + 1)⟩
    20 ≤ a ∧ 2 ^ (a + C.g) ≤ C.P.tau * qs ∧ qs ≤ 2 ^ 64 ∧ C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 ∧
      c.T ≤ 2 * 2 ^ (C.P.lam - a) ∧ C.others a c 0.029 0 ≤ 0.03 ∧ c.prp ≤ 2 ^ 11 * (0.24 * 2 ^ a) := fun s => by
    cases s <;> decide +kernel
  simp only [Sep.claim_zero]
  exact h s
end Faest
