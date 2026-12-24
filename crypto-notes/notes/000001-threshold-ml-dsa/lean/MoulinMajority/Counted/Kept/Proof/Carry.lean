import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Cost.Proof.Table
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
import MoulinMajority.Proof.Packed.Base
namespace MoulinMajority.Counted.Kept.Base
end MoulinMajority.Counted.Kept.Base
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Kept.Sound
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
variable {a g e j m k y : ℕ}
  {n : ℕ → ℕ}

theorem _root_.MoulinMajority.Counted.Kept.Base.get_deep : ∀ {p : List Bool} {v : Val}, v.size ≤ p.length → v.get p = num 0
  | [], num _, h | [], pair .., h => by simp [Val.size] at h
  | b :: p, num _, _ => by
    have z : ∀ p : List Bool, (num 0).get p = num 0 := fun p => by
      induction p with
      | nil => rfl
      | cons b p ih => cases b <;> exact ih
    cases b <;> exact z p
  | b :: p, pair x y, h => by
    simp only [Val.size, List.length_cons] at h
    cases b
    exacts [get_deep (v := x) (by omega), get_deep (v := y) (by omega)]
theorem _root_.MoulinMajority.Counted.Kept.Base.long_key : ∀ n, ∃ k : Val, n ≤ k.path.length
  | 0 => ⟨num 0, Nat.zero_le _⟩
  | n + 1 => let ⟨k, h⟩ := long_key n; ⟨pair k k, by simp only [path, List.length_cons, List.length_append]; omega⟩

theorem _root_.MoulinMajority.Counted.Kept.Base.lane_key {Λ z : ℕ} (h : Λ < 2 ^ m) (hz : z ≠ 0) :
    (Λ + 2 ^ m * z) % 2 ^ m = Λ ∧ (Λ + 2 ^ m * z) / 2 ^ m = z ∧ (Λ + 2 ^ m * z).size = m + z.size := by
  refine ⟨(Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt h), by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add],
    le_antisymm (Nat.size_le.2 ?_) ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ m) (Nat.succ_le_of_lt (Nat.lt_size_self z))
    rw [Nat.mul_succ] at this
    rw [pow_add]; omega
  · have p : 0 < z.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hz)
    have := Nat.mul_le_mul_left (2 ^ m) (Nat.lt_size.1 (show z.size - 1 < z.size by omega))
    rw [← pow_add] at this
    exact (show m + z.size = m + (z.size - 1) + 1 by omega).le.trans (Nat.lt_size.2 (by omega))

end Cost.Kept.Sound
