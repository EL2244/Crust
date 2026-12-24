import Glaze.Game.Quantum.At228.Proof.Argument.Plan
import Pingo.Folding.Prime
import Glaze.Game.Proof.Argument.Coset
/-! # The points of the coset -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (omega omega_order point_pow seven_ne)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Function

theorem small_pow : ∀ t < 91, ((t + 1 : ℕ) : Score) ^ 8192 ≠ (7 ^ 1000003) ^ 8192 := by
  have key : ∀ t < 91, Pingo.Folding.power prime (t + 1) 14 8192 ≠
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

end Glaze.Game.At228.Argument
