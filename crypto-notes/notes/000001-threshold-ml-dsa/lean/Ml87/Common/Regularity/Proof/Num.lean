import Ml87.Common.Regularity.Proof.NumPower
-- A copy of `Common.Regularity.Proof.Num` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Sums of powers -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset
open scoped BigOperators

theorem power_nonneg {psi : Fq → ℝ} (h : Shape psi) (m : ℕ) : 0 ≤ power psi m :=
  sum_nonneg fun x _ => pow_nonneg (h.2 x).1 m

theorem power_anti {psi : Fq → ℝ} (h : Shape psi) {m m' : ℕ} (hm : m ≤ m') : power psi m' ≤ power psi m :=
  sum_le_sum fun x _ => pow_le_pow_of_le_one (h.2 x).1 (h.2 x).2 hm

end Common.Regularity.Num

namespace Common.Regularity
open Finset _root_.Common.Regularity.Num

end Common.Regularity
