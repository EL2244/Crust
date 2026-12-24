import Refine.MoulinHelpedSealed.ChosenMoves.Statement
/-! # The sealed game on the code with key generation and resharing: each start of six rounds on a message refuses the other role

The caller of `ChosenMoves/Statement` reads the role from the task, so the bounds do not read the code's own test. This claim does, for batches under keys that the code made or moved. A signer that is taken for a helper would sign with no approval.
No control shows that the call of the right role passes under such a key, and no witness starts six rounds. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables)
variable {G : Setup}

/-- Some machine holds a ready batch on which the call of the other role does not refuse, or changes the batch. -/
def Mistaken (X : Tables) (w : World X.K G) : Prop := ∃ i p s kept b phases, ∃ u m : Slice U8, (w.bench i).procs p = some (.using s kept) ∧ s.stands = .ready b phases ∧
  u.val.length < 2 ^ 60 ∧ m.val.length < 2 ^ 60 ∧
  (if decide (i ∉ s.t.signers) then moulin_helped.deposit.Ready.sign_long (X := X.ext) else moulin_helped.deposit.Ready.help_long (X := X.ext)) b u m ≠ .ok (.Err .Task, b)
/-- At all tables, spare tables, seeds, hedges and spare keys, an attacker reaches such a world with at most the chance on bytes that an honest machine makes one ciphertext to an honest party with two secrets or reads two values under one name. -/
def OneRole : Prop := ∀ (G : Setup) (α : Type) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α),
  Suits G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [], [])
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).toOuterMeasure {r | Mistaken X r.2} ≤
    (fixed (spared X e e') (((lift X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | RealKem.Twice X.K (wire X.K G) (asRead r.2) ∨ Split r.2}
end Refine.MoulinHelpedSealed.ChosenMoves
