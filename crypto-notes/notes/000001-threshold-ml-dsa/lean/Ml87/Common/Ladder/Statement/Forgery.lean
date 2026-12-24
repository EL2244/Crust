import Ml87.Common.Hardness
-- A copy of `Common.Ladder.Statement.Forgery` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From a key-only forgery to the lattice problems -/
noncomputable section
namespace Common
open Classical Finset Function
namespace Ladder
variable (W : World)
variable {W}
/-! ## The low part of the key -/
/-- A uniform vector among those with the high part `t₁`. -/
def refill (t1 : Vec 8 (Fin 1024)) : PMF (Vec 8 Fq) := each _ fun i =>
  let lo : ℤ := max 0 (8192 * (t1 i).val - 4095); let hi : ℤ := min (q - 1) (8192 * (t1 i).val + 4096)
  Int.cast <$> interval lo (hi - lo).toNat
variable {N : ℕ}
end Ladder
end Common
