import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.LazySecure
import Sylvanite.Proof.Math.Final.SecureSuites
/-! The claims for the parties that read lazily, in the suites. -/
namespace Sylvanite.Final
open Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

namespace Data
theorem secure₀_of [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {n D'} (e : D = D')
    (a : D.Secure₀ n) : D'.Secure₀ n := e ▸ a

abbrev Lazier := Final.Lazier (typed D.W (attempts D.W) D.Good) (lastT D.W D.Good)
  (clientSim D.W D.Good) (lazyRead D.β) D.β.lower (goodKey D.W D.Good)

theorem lazySecure [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {n} (z : D.Lazier)
    (a : D.Secure₀ n) : D.LazySecure n := z.secure a
end Data
end Sylvanite.Final

namespace Sylvanite.Suites
open Final
set_option maxRecDepth 8000

protected noncomputable def _root_.Sylvanite.SuiteId.lazier (s : SuiteId) : s.D.Lazier :=
  lazier s.fits s.proofFits s.small s.lazyFits _

protected theorem _root_.Sylvanite.SuiteId.secure₀ (s : SuiteId) : s.D.Secure₀ s.numbers :=
  (s.setting.data (s.setup ·)).secure₀_of rfl
    (Setting.secure₀ (k := s.numbers) s.clientCores s.serverCores)

protected theorem _root_.Sylvanite.SuiteId.lazy_secure (s : SuiteId) : s.D.LazySecure s.numbers :=
  s.D.lazySecure s.lazier s.secure₀

end Sylvanite.Suites
