import MoulinHelped.Live.Proof.Keygen.Plan
import MoulinMajority.Live.Proof.Keygen.Rate
open MoulinMajority
open Common
namespace MoulinHelped.Live
theorem keyLaw_fails : KeyLaw := fun cls A => (Moulin.Proof.KeyRate.fails_le cls A).trans (by
  rw [ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  norm_num)
end MoulinHelped.Live
