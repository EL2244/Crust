import LowerBounds.Generic.Dispersed.Statement
import Common.Tools.OracleTable
import Common.Tools.Same
import LowerBounds.Exact.Proof.Law
/-! # The games between the parts of the proof -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact

section Keyed
variable {K X : Type} {Y : X → Type} [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
/-- The game `p` with random functions for the honest parties before `n`, and the real ones under drawn keys for all others. -/
def mixed {N : ℕ} (F : K → (x : X) → Y x) (C : Finset (Fin N))
    (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop) (n : ℕ) : Game Prop := do
  let ks ← sample (unif (Fin N → K))
  aside (fun x : Fin N × X => unif (Y x.2)) ((p ks).via fun x =>
    if x.1 ∉ C ∧ x.1.val < n then call (R := Two (fun _ : Empty => Unit) fun x : Fin N × X => Y x.2) (.inr x)
    else pure (F (ks x.1) x.2))
end Keyed

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F)
/-- Game G5 of proofs/generic-dispersed.md, with its verdict. -/
def last (A : ω.Opener) : Game Prop := do
  let k ← S.Γ.keygen
  let (out, bk) ← ω.ideal (S.Γ.sign k.2) (fun _ => pure 0) none A k.1
  let sg ← (bk.kept (S.rep k.1 out.1)).elim (S.Γ.sign k.2 out.1) fun e => pure e.sig
  ω.wins k.1 A.corrupt bk.given out sg
end Wrap

end LowerBounds.Generic.Dispersed
