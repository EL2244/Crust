import Rime.Estimates.Repair.Proof.MoveClashAct
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
variable [M : Caps]
theorem clashes (tl : Tools) : Clashes := fun _ T c _ _ _ A v N fit hv hN => by
  show (opened T c).chance ((moves 0 T).run A) ≤ (opened T c).chance ((moves 1 T).run A) + v.collide 1 _ (1 / 2 ^ 512)
  rw [← flat_chance, ← flat_chance]
  have h1 := Clash.hop_le T c fit.count A
  have h2 := Clash.bad_le_of tl fit c A v N hv hN (fun g => Clash.first_inv g c) fun g x s i => Clash.step_inv g x s i
  linarith
end Rime.Estimates.Repair.Moves
