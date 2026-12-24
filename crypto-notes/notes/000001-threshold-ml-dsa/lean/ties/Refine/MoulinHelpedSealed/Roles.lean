import Refine.MoulinHelpedSealed.Statement
/-! # The sealed game on the code: each start of six rounds refuses the other role

The caller of `Statement` reads the role from the task, so the bounds do not read the code's own test. This claim does. A signer that is taken for a helper would sign with no approval. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open Refine.Helped (Tables)

/-- In each world that an attacker reaches, the call of the other role refuses a ready batch and leaves it as it is. -/
def OneRole : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) (X : Tables) (A : Adversary G V α), Suits N → Refine.Helped.Sized X.K →
  ∀ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∀ r ∈ (lawWith (fun x w => .pure (World.move X x w)) (A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i).1 else none))
      (⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
  ∀ i p s b phases (u m : Slice U8), (r.2.bench i).procs p = some s → s.stands = .ready b phases → u.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
    (if decide (i ∉ s.t.signers) then moulin_helped.deposit.Ready.sign_long (X := X.ext) else moulin_helped.deposit.Ready.help_long (X := X.ext)) b u m = .ok (.Err .Task, b)
end Refine.MoulinHelpedSealed
