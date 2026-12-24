import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Proof.Math.Passwords.InstAll
import Sylvanite.Proof.Math.Passwords.ArgonInst
/-! A lemma for the resources of the reductions: `seen` keeps an environment's bound on corruption calls. -/
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Quantum

variable {Leak : Type} {M : Model Bytes H}

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes) {κ : Numbers}

variable {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) {M : Reg Bytes} {S X}
theorem seen_corrupt {E : Env (Qrom M) free Leak Bool} {m} (h : Calls E Call.wCorrupt m) :
    Calls (seen f (wider s) E) Call.wCorrupt m := cost_widen _ _
  (h.seeing (φ := Call.relabel f)|>.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl))

end Sylvanite.Pw
