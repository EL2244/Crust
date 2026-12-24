import Sylvanite.Spec.Leak.Defined
import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Spec.Traced.Final.QClaims
/-! The claims of Spec/Leak/Defined.lean for the API with its traces, in each model. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (f t w : ℕ)

section
variable [Dict]

/-- With a random oracle. -/
def DefinedT : Prop := ∀ m : Mode,
  DefinedIn (tracedPlay D cx m) (D.specL.addLeak (completeIn cx P lo hi c m))
    (Allowed P.nMain (P.e != 0)) (fun A s a _ => Within A s (fun _ => []) a) (·.told c) 0
    (fun a _ T => failBound f t a T) fun a _ T => n.client a.session T

/-- With a quantum random oracle. -/
def QDefinedT (M : Reg Final.Bytes) : Prop := ∀ m : Mode,
  DefinedIn (qtracedPlay D cx M m) (D.specL.addLeak (completeIn cx P lo hi c m))
    (Allowed P.nMain (P.e != 0)) (fun A s a _ => Within A s (fun _ => []) a) (·.told c) (2 ^ 11)
    (fun a _ T => qfailShown f t P.nMain a T) fun a _ T => n.qmade a.session (a.light w) T
end

/-- With only Keccak-f ideal. -/
def DefinedPT (l : ℕ) : Prop := ∀ m : Mode,
  DefinedIn (tracedPermPlay D cx.s.id m) (D.specL.addLeak (completeP cx P lo hi c m))
    (Allowed P.nMain (P.e != 0)) (fun A s => WithinP l A s fun _ => []) (·.told c) 0
    (fun a N T => failBound f t a T + slack N) fun a _ T => n.client a.session T

end Sylvanite.Impl.Code
