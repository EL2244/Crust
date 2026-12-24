import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Sponge.Lazy
import Sylvanite.Proof.Math.Final.FinalSuites
import Sylvanite.Spec.Sponge.Data
/-! The claims in the permutation model for the suites. -/
namespace Sylvanite.Final.Data
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {D : Data C N}
  [Nonempty (Fin (C.suite N).P.m)] {Leak : Type} {l : ℕ} {f : ℕ → Leak} {Γ k}

theorem Secure.perm (H : D.Secure f ((D.spec.mapLeak f).play D.good Rom) k)
    (h : Carries Γ ((D.spec.mapLeak f).play D.good Rom) (Shake.sponge.emul l)
    (Shake.sponge.limited l) (exactPrice l) (Pw.price (exactPrice l) (2 ^ 57)) (2 ^ 57) slack)
    (hn : P.nMain ≤ 32) : D.SecureP l f Γ k :=
  Final.Secure.perm h (exactPrice_le hn) (fun _ _ _ _ => le_rfl) H

end Sylvanite.Final.Data

namespace Sylvanite.Suites
open Final Nizk Suite Consts
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) {l : ℕ} (hl : 2 ^ 15 ≤ l)
  {T : Equiv.Perm Shake.State → Scheme Bytes (Bridge.RB Bytes Block) Leak}
include hl

protected theorem _root_.Sylvanite.SuiteId.secureP (s : SuiteId) (ρ : ∀ π, Nonempty ((T π).Refines (s.D.spec.mapLeak f) (Shake.sponge.hash π))) :
    s.D.SecureP l f (Shake.sponge.play T s.D.good) s.numbers :=
  (s.secure f).perm (carries s.fits s.proofFits s.small s.lazyFits s.lazySizes
    (by cases s <;> decide) _ f hl ρ) (by cases s <;> decide)

protected theorem _root_.Sylvanite.SuiteId.verifiableP (s : SuiteId) (hv : s.verifiable) (ρ : ∀ π, Nonempty ((T π).Refines (s.D.spec.mapLeak f) (Shake.sponge.hash π))) :
    s.D.VerifiableP l f (Shake.sponge.play T s.D.good) s.numbers :=
  ((s.verifiable' hv) f).perm (carries s.fits s.proofFits s.small s.lazyFits s.lazySizes
    (by cases s <;> first | exact absurd hv (by decide) | decide) _ f hl ρ)

end Sylvanite.Suites
