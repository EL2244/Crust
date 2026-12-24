import Sylvanite.Proof.Math.Leak.ClientQrom
import Sylvanite.Proof.Math.Leak.PlusSuites
import Sylvanite.Proof.Math.Quantum.ZkPlus
import Sylvanite.Proof.Math.Quantum.ClientAttempt
/-! One attempt of Blind against a dummy attempt, before quantum continuations. -/
open ENNReal
namespace Sylvanite
open Quantum Leak Nizk

theorem Leak.attemptNear_qrom {S : Suite} {X : S.cl.Sim} {code : X.Code} {cp δ Good ε₁ ε₂}
    (hZ : X.QZK code (fun _ _ _ => True) cp δ) (hV : S.ViewHides X Good ε₁) (hS : S.ShortWhp ε₂) :
    AttemptNear S Good (Near.qrom S.cl.Q S.cl.R) fun T => 2 * (δ T + ε₂) + ε₁ :=
  fun T ck tag inputs h x w hw hg hh hx M => by
    have := Suite.attempt_qcc (M := M) (T := T) tag inputs hZ hV hS hw hg hh hx
    simp only [qhon_bind]
    exact this

/-- For the suite whose prover hands out what it shows. -/
theorem Consts.attemptNearPlus_qrom {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {hc : c.Ok}
    {Good cvk δ₀ δ εpk ε₁ ε₂ εx εT}
    (h : (C.full c k).ClientHyp (hc.sim (H := C.hashes)) Good c.cp cvk δ₀ εpk ε₁ ε₂ εx εT)
    (hz : (C.simPlus k hc).QZK (C.codePlus k hc) (fun _ _ _ => True) c.cp δ) :
    AttemptNear (C.fullPlus c k) Good (Near.qrom _ _) fun T => 2 * (δ T + ε₂) + ε₁ :=
  attemptNear_qrom hz (h.view.withCl (C.simPlus k hc).sim) h.short.withCl

end Sylvanite
