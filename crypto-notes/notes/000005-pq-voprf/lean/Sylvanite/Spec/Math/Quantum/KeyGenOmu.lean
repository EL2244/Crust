import Sylvanite.Spec.Math.Quantum.KeyGen
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ViaZero
import Sylvanite.Spec.Final.RedCache
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Final.RedGuess
import Sylvanite.Spec.Lemmas.Math.Protocol.Observe
/-!
The server and final test of the one-key game, and the translations of a quantum forger on strings to forgers against
the typed game.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final Seeding
namespace Suite
variable {S : Suite}

/-- The server's calls, and the final test. -/
abbrev FQ (S : Suite) := S.OQ ⊕ S.Forgery
abbrev FR (S : Suite) : S.FQ → Type := SumR S.OR fun _ => Bool

open Classical in
noncomputable def omuJudge (sk : S.ServerKey) (n : S.H.Tag → ℕ) (fg : S.Forgery) : S.M Bool :=
  if S.OneMore n fg then
    allC (fg.2.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1)
  else pure false

/-- The server; hash calls do not reach it. -/
noncomputable def finalServer (sk : S.ServerKey) : ∀ g : S.FQ, (S.H.Tag → ℕ) →
    S.M (S.FR g × (S.H.Tag → ℕ))
  | .inl (.hash _), n => pure (Classical.arbitrary _, n)
  | .inl q, n => S.omuOracle sk q n
  | .inr fg, n => (·, n) <$> omuJudge sk n fg

/-- Back to the calls of the typed game. -/
noncomputable def toOQ {M : Reg S.Q} : ∀ x : (Op S.R M ⊕ S.Q) ⊕ S.FQ,
    Prog S.R M S.OQ S.OR (SumR (SumR OpR S.R) S.FR x)
  | .inl (.inl o) => ask (Q := Op S.R M ⊕ S.OQ) (R := SumR OpR S.OR) (.inl o)
  | .inl (.inr q) => ask (Q := Op S.R M ⊕ S.OQ) (R := SumR OpR S.OR) (.inr (.hash q))
  | .inr (.inl (.hash _)) => pure (Classical.arbitrary _)
  | .inr (.inl q) => ask (Q := Op S.R M ⊕ S.OQ) (R := SumR OpR S.OR) (.inr q)
  | .inr (.inr _) => pure false

end Suite

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg (TQ C N)}

/-- Hash calls through the server go to the oracle. -/
def fromOQ : ∀ x : (Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).OQ,
    Comp ((Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).FQ) (SumR (SumR OpR (TR C N)) (C.suite N).FR)
      (SumR (SumR OpR (TR C N)) (C.suite N).OR x)
  | .inr (.hash q) => ask (Q := (Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).FQ)
      (R := SumR (SumR OpR (TR C N)) (C.suite N).FR) (.inl (.inr (.inr (.inl q))))
  | .inr q => ask (Q := (Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).FQ)
      (R := SumR (SumR OpR (TR C N)) (C.suite N).FR) (.inr (.inl q))
  | .inl x => ask (Q := (Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).FQ)
      (R := SumR (SumR OpR (TR C N)) (C.suite N).FR) (.inl x)

def TypedForger.kadv (B : TypedForger (qrom (TR C N) M)) :
    (C.seeding N).KAdv Block (C.suite N).FR M (C.suite N).Forgery :=
  fun k => Comp.subst fromOQ (B k.pk k.π)

/-- The forger against the typed game. It asks for the key id and simulates the other hashes. -/
noncomputable def TypedForger.typed (B : TypedForger (qrom (TR C N) M)) :
    (C.suite N).QOmuAdv ((C.seeding N).keyReg Block M) := fun pk π =>
  liftR (askO (.inl (.kid pk π))) >>= fun kid => (B.kadv.typed ⟨pk, π, kid, 0⟩).subst toOQ

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M₀ : Reg Bytes}

/-- The forger against independent oracles. -/
noncomputable def TypedForger.apart (B : TypedForger (qromT β M₀)) : TypedForger (qromI β M₀) :=
  fun pk π => viaAdv (Final.apart β) β.lower (B pk π)

namespace Setting
variable (T : Setting C N) {M : Reg Bytes}

/-- The quantum forger against the typed protocol with ideal coins. -/
noncomputable def qforger (t₀ : (C.suite N).H.Tag) (A : Scheme.OneAdv (T.qmodel M) ℕ) :=
  ((cache T.W t₀ A).apart T.β).typed

end Setting

end Final
end Sylvanite
