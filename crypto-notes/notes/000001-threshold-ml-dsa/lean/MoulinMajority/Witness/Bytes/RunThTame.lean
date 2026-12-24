import MoulinMajority.Witness.Bytes.RunEndSays
import MoulinMajority.Witness.OnBytes.MachT
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.Run (kit Streams machTab)

theorem th_tame {L : ℕ} (S : Streams) (g₀ : (z : Box.Ora) → z.Ans) (h : Bytes → Dig)
    (hs : ∀ y, ¬ Short (g₀ (.h y))) (hgs : ∀ w y, ¬ Spent (S.gs w y)) (hpr : ∀ w y, ¬ Spent (S.prf w y))
    (g : (z : (whole kit L).Z) → (whole kit L).V z) (hg : ∀ w, (g (.inr w) : (game kit L).V w) = machTab S g₀ h w) :
    ReTame kit L g := by
  intro z
  rw [hg z]
  rcases z with ((e | e | o) | (f | e))
  · exact e.elim
  · exact e.elim
  · cases o with
    | h y => exact hs y
    | a _ => exact id
    | tie r w => exact id
  · cases f with
    | hash y => exact id
    | g w y => exact hgs w y
    | prf key w y => exact hpr w y
  · exact e.elim
end MoulinMajority.OnBytes.Witness
