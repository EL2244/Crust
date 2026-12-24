import Ml87.Glaze.Centred.Game.Proof.Argument.Points
import Ml87.Glaze.Groups.Proof.Argument.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Coset` for keys on small groups.
/-! # The points of the coset -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Function
export Glaze.Game.Argument (seven_ne once_on_lines all_places card_score degree_lt_iff_le_pred solve_line node_inj through_eval through_degree poly_eval
  natDegree_poly natDegree_through poly_coeffs one_equation power_le)

/-- The generator of the subgroup of order `2¹⁴`. -/
def generator : Score := 148483674554 ^ 8

theorem generator_half : generator ^ 8192 = -1 := by
  show ((148483674554 : ZMod 16476570255361) ^ 8) ^ 8192 = -1
  reduce_mod_char

theorem generator_order : orderOf generator = 2 ^ 14 := by
  have h : generator ^ 2 ^ (13 + 1) = 1 := by rw [pow_succ, pow_mul, show 2 ^ 13 = 8192 by norm_num, generator_half]; norm_num
  refine orderOf_eq_prime_pow (fun e => ?_) h
  rw [show 2 ^ 13 = 8192 by norm_num, generator_half] at e
  revert e
  show ¬ ((-1 : ZMod 16476570255361) = 1)
  decide

theorem point_pow (p : Fin 16384) : pointAt p ^ 16384 = (7 ^ 1000003) ^ 16384 := by
  have h : generator ^ 16384 = 1 := by have := pow_orderOf_eq_one generator; rwa [generator_order] at this
  rw [pointAt, mul_pow, ← pow_mul (148483674554 ^ 8 : Score), mul_comm _ 16384, pow_mul (148483674554 ^ 8 : Score)]
  rw [show (148483674554 ^ 8 : Score) = generator from rfl, h, one_pow, mul_one]

theorem small_pow : ∀ t < 56, ((t + 1 : ℕ) : Score) ^ 16384 ≠ (7 ^ 1000003) ^ 16384 := by
  have key : ∀ t < 56, Pingo.Folding.power prime (t + 1) 15 16384 ≠
      Pingo.Folding.power prime (Pingo.Folding.power prime 7 20 1000003) 15 16384 := by decide +kernel
  intro t h e
  refine key t h ?_
  rw [Pingo.Folding.power_eq _ _ _ _ (by norm_num), Pingo.Folding.power_eq _ _ _ _ (by norm_num),
    Pingo.Folding.power_eq _ _ _ _ (by norm_num), ← ZMod.natCast_eq_natCast_iff']
  rw [Nat.cast_pow, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, e, Nat.cast_ofNat]

theorem coset : Coset := by
  refine ⟨fun p p' e => ?_, fun p t h e => small_pow t h (by rw [← e, point_pow])⟩
  have e' : generator ^ (p.val % 32 * 512 + p.val / 32) = generator ^ (p'.val % 32 * 512 + p'.val / 32) := mul_left_cancel₀ seven_ne e
  have := pow_injOn_Iio_orderOf (x := generator) (by rw [generator_order]; have := p.2; simp only [Set.mem_Iio]; omega)
    (by rw [generator_order]; have := p'.2; simp only [Set.mem_Iio]; omega) e'
  have := p.2; have := p'.2
  ext; omega

end Glaze.Game.Joined.Argument
