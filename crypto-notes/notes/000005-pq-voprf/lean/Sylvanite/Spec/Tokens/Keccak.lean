import Sylvanite.Spec.Tokens.Trial
/-! Double spending, for every hash function. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served Final Final.Model Final.Scheme Code Served

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind)

/-- Double spending needs no ideal function: with any hash function `O`, the code's SHAKE256 among them, and in any
model `N` that answers hash queries by `O`, it gives a collision of SHA-256. -/
def OnceAlways : Prop :=
  ∀ O (_ : Hashing O) (N : Model Bytes (Bridge.RB Bytes Block)), N.Fixed O → ∀ twice home,
    let S := D.spec.mapLeak noAttempt
    ∀ A, Pr (Served.ledger (M := N) (withTables Impl.Scheme.plain) (holdPlain id twice D.spec).left k .tables home A)
      Ledger.Twice ≤ S.real (collides S k home (naming (relayed k .tables A))) true

end Sylvanite.Impl.Tok
