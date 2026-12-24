import Sylvanite.TCB.Model.Ct
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Impl.Pw.Gate
import Sylvanite.Proof.Impl.Pw.Login
import Sylvanite.Proof.Impl.Pw.PlaySim
import Sylvanite.Proof.Math.Final.IdealFn
/-! Short key references. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.RecoverPlay
open Sylvanite.Pw
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

/-- References of new keys fit their length byte. -/
def ShortRefs (ans : ∀ q : Call K St SK, η → q.Ans × η) : Prop := ∀ h, ∀ k ∈ (ans (.oprf .gen) h).1, k.2.2.length < 256

end Sylvanite.Impl.Pw.RecoverPlay
