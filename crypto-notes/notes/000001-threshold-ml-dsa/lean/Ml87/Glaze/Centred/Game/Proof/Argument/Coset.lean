import Ml87.Glaze.Centred.Game.Proof.Argument.Plan
import Ml87.Glaze.Pingo.Folding.Prime
-- A copy of `Glaze.Centred.Game.Proof.Argument.Coset` at the constants of ML-DSA-87.
/-! # The points of the coset -/
noncomputable section
namespace Glaze.Game.Argument
open Function

/-- The generator of the subgroup of order `2¹³`. -/
def omega : Score := 148483674554 ^ 16

theorem omega_half : omega ^ 4096 = -1 := by
  show ((148483674554 : ZMod 16476570255361) ^ 16) ^ 4096 = -1
  reduce_mod_char

theorem omega_order : orderOf omega = 2 ^ 13 := by
  have h : omega ^ 2 ^ (12 + 1) = 1 := by rw [pow_succ, pow_mul, show 2 ^ 12 = 4096 by norm_num, omega_half]; norm_num
  refine orderOf_eq_prime_pow (fun e => ?_) h
  rw [show 2 ^ 12 = 4096 by norm_num, omega_half] at e
  revert e
  show ¬ ((-1 : ZMod 16476570255361) = 1)
  decide

theorem seven_ne : (7 : Score) ^ 1000003 ≠ 0 := pow_ne_zero _ (by show (7 : ZMod 16476570255361) ≠ 0; decide)

theorem point_pow (p : Fin 8192) : pointAt p ^ 8192 = (7 ^ 1000003) ^ 8192 := by
  have h : omega ^ 8192 = 1 := by have := pow_orderOf_eq_one omega; rwa [omega_order] at this
  rw [pointAt, mul_pow, ← pow_mul (148483674554 ^ 16 : Score), mul_comm _ 8192, pow_mul (148483674554 ^ 16 : Score)]
  rw [show (148483674554 ^ 16 : Score) = omega from rfl, h, one_pow, mul_one]

theorem small_pow : ∀ t < 83, ((t + 1 : ℕ) : Score) ^ 8192 ≠ (7 ^ 1000003) ^ 8192 := by
  have key : ∀ t < 83, Pingo.Folding.power prime (t + 1) 14 8192 ≠
      Pingo.Folding.power prime (Pingo.Folding.power prime 7 20 1000003) 14 8192 := by decide +kernel
  intro t h e
  refine key t h ?_
  rw [Pingo.Folding.power_eq _ _ _ _ (by norm_num), Pingo.Folding.power_eq _ _ _ _ (by norm_num),
    Pingo.Folding.power_eq _ _ _ _ (by norm_num), ← ZMod.natCast_eq_natCast_iff']
  rw [Nat.cast_pow, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, e, Nat.cast_ofNat]

theorem coset : Coset := by
  refine ⟨fun p p' e => ?_, fun p t h e => small_pow t h (by rw [← e, point_pow])⟩
  have e' : omega ^ (p.val % 32 * 256 + p.val / 32) = omega ^ (p'.val % 32 * 256 + p'.val / 32) := mul_left_cancel₀ seven_ne e
  have := pow_injOn_Iio_orderOf (x := omega) (by rw [omega_order]; have := p.2; simp only [Set.mem_Iio]; omega)
    (by rw [omega_order]; have := p'.2; simp only [Set.mem_Iio]; omega) e'
  have := p.2; have := p'.2
  ext; omega

end Glaze.Game.Argument
