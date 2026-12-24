import Sylvanite.Spec.Passwords.OprfTerms
import Sylvanite.Spec.Passwords.HardenArgon
import Sylvanite.Spec.Passwords.HardenNames
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Passwords.Login
/-! The resources of the reductions behind the OPRF's terms. -/
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk
variable {Leak : Type} {M : Model Bytes H}

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (D : Data C (proofs C.hashes c k))
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]

/-- The conjuncts `Uses` of `Simulates` and `SimulatesVerifiable`. -/
def _root_.Sylvanite.Final.Data.plainUses (n : Count) (g : ℕ × ℕ) (t : ℕ) (E : Env Rom free Leak Bool) : Prop :=
  Uses (D.setup fun _ _ => pure (Data.emptyTag, [])) (D.ucRed f ⊤ n.key (n.hash + g.1) n.finish E) t
    (n.eval + n.finish) ((n.hash + g.1) * (2 * n.finish + 1) + n.finish)
def _root_.Sylvanite.Final.Data.verUses (n : Count) (g : ℕ × ℕ) (t : ℕ) (E : Env Rom free Leak Bool) : Prop :=
  Uses (D.setup fun _ _ => pure (Data.emptyTag, [])) (D.ucRed f n.finish n.key (n.hash + g.1) 0 E) t
    (n.eval + n.finish) (n.hash + g.1 + n.finish * D.spec.nOut)

end Sylvanite.Pw
