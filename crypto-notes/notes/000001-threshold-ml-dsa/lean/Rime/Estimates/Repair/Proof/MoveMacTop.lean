import Rime.Estimates.Repair.Proof.MoveMacBadTop
import Rime.Estimates.Repair.Proof.MoveMacHop
noncomputable section
namespace Rime.Estimates.Repair.Moves
variable [M : Caps]
theorem macs (_ : Tools) : Macs := fun _ T c _ _ _ A _ N fit _ hN => by
  show (opened T c).chance ((moves 5 T).run A) ≤ (opened T c).chance ((moves 6 T).run A) + (N + 1 : ℕ) ^ 2 / 2 ^ 512
  rw [← flat_chance, ← flat_chance]
  exact (MacHop.hop_le T c fit.count A).trans
    (add_le_add (MacHop.record_le T c fit.count A) (MacHop.bad_le T c fit.count A N hN))
end Rime.Estimates.Repair.Moves
