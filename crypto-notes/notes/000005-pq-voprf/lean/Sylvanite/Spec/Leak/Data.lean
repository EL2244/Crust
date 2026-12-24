import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Leak.Kept
import Sylvanite.Spec.Leak.RedKey
import Sylvanite.Spec.Leak.Simulator
/-!
The claims of Spec/Final for the parties that show what the code declassifies. Left out is what
the code computes from the public arguments of a call alone.
-/
namespace Sylvanite.Final.Data
open Scheme Bridge Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

noncomputable abbrev specL := scheme D.W (Leak.parties (shows _ c k) D.W) D.Good D.β
noncomputable abbrev simL := (Leak.clientSim (shows _ c k) D.W D.Good).lower D.β.lower
noncomputable abbrev lastL := Leak.last (shows _ c k) D.W D.Good D.β

/-- The reductions end with `redKey`, which plays the discarded attempts of KeyGen. -/
noncomputable def redL : Reductions (C.suite (proofs C.hashes c k)) Leak.Shown :=
  reductions D.β.lower (typed D.W (Leak.parties (shows _ c k) D.W) D.Good)
    (Leak.lastT _ D.W D.Good) (Leak.clientSim _ D.W D.Good) (Leak.echo _ D.W D.Good) (asString D.W)
    fun A => D.base (Leak.redKey (shows _ c k) D.W (Leak.keptShown C c k) A)

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (Γ : Play Rom Leak.Shown) (n : Numbers)

def SecureL : Prop :=
  Final.Secure (Z := C.suite _) Γ D.specL D.simL D.lastL (D.specL.simulator D.lastL D.simL (M := Rom))
    (D.setup fun _ _ => pure (emptyTag, [])) D.redL.own n

def VerifiableL : Prop := Final.Verifiable Γ D.specL D.simL n

/-! The same for parties that read lazily (Spec/Final/Lazy.lean). -/
noncomputable abbrev lazySpecL := lazy D.β D.W (Leak.parties (shows _ c k) D.W) D.Good
noncomputable abbrev lazySimL := (Leak.clientSim (shows _ c k) D.W D.Good).lower (lazyRead D.β)
noncomputable abbrev lazyLastL := (Leak.lastT (shows _ c k) D.W D.Good).left (lazyRead D.β)

def LazySecureL : Prop :=
  Final.Secure (Z := C.suite _) (D.lazySpecL.play D.lazyGood Rom) D.lazySpecL D.lazySimL D.lazyLastL
    (D.lazySpecL.simulator D.lazyLastL D.lazySimL) (D.setup fun _ _ => pure (emptyTag, []))
    D.redL.own n

def LazyVerifiableL : Prop :=
  Final.Verifiable (D.lazySpecL.play D.lazyGood Rom) D.lazySpecL D.lazySimL n

/-! The same against quantum adversaries. -/
variable {M : Quantum.Reg Bytes} (Γ : Play (Qrom M) Leak.Shown) (n : Numbers)

def QUnforgeableL {R : Type 1} [QRed R (C.suite (proofs C.hashes c k))]
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak.Shown) Forgery → R) (g : ℕ) : Prop :=
  Final.QUnforgeable (Z := C.suite _) Γ D.specL n red g
def QPrivateL (w : ℕ) : Prop := Final.QPrivate Γ D.specL D.simL n w
def QVerifiableL (w : ℕ) : Prop := Final.QVerifiable Γ D.specL D.simL n w

end Sylvanite.Final.Data
