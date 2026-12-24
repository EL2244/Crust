import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Plan
/-! # What a wallet knows of a ciphertext, a committee and a draw -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
variable {G : Setup}
/-- The answer c to the call of send for j stands for the ciphertext and the secret x, where y lists j: the name will hold the secret, or the wallet does. -/
def Machine.Made (M : Machine G) (b : Wallet G) (y : Bytes) (j : Party G) (c : Ct) (x : Bytes × (Fin 32 → Fin 256)) : Prop :=
  List.ofFn (M.W.sealed y j c).1 = x.1 ∧ if j ∈ G.corrupt then (M.W.sealed y j c).2 = x.2 else ((j, c), x.2) ∈ b.made
/-- The wallet has noted the first bytes of the hash of the bytes y of committee ρ. -/
def Machine.Knows (M : Machine G) (b : Wallet G) (y : Bytes) (ρ : ℕ) : Prop := b.tops.lookup ⟨(M.cx y).drop 2, 0, ρ, ρ⟩ = some ((M.cx y).take 2)
/-- The secret of a draw. -/
def Machine.Move.secretOf (M : Machine G) (u : Source) : Dig := M.spot (.secret (M.spot (.draw M.hedge u)) M.i (u.1 % 2 ^ 64))
end Refine.MoulinHelpedSealed.ChosenMoves
