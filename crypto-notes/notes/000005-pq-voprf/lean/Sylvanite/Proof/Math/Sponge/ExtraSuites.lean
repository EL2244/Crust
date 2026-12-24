import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Sponge.Extra
import Sylvanite.Proof.Math.Sponge.QSecure
/-! Completed leakage in the permutation model, for each suite. -/
namespace Sylvanite.Suites
open Final Nizk Suite Consts
set_option maxRecDepth 8000
variable {L : Type} {E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak.Shown → L)} {c l : ℕ}
  (hE : Completes E c) (b : Brief E) (hl : 2 ^ 17 ≤ l)
  {T : Equiv.Perm Shake.State → Scheme Bytes (Bridge.RB Bytes Block) L}

include b hl in
protected theorem _root_.Sylvanite.SuiteId.carriesT (s : SuiteId) (ρ : ∀ π, Nonempty ((T π).Refines (s.D.specL.addLeak E) (Shake.sponge.hash π))) :
    Carries (Shake.sponge.play T s.D.good) ((s.D.specL.addLeak E).play s.D.good Rom)
      (Shake.sponge.emul l) (Shake.sponge.limited l) (extraPrice l)
      (Pw.price (extraPrice l) (2 ^ 57)) (2 ^ 57) slack :=
  carriesT s.fits s.proofFits s.small s.lazyFits s.lazySizes (by cases s <;> decide) _
    (s.std.costsLeak (shows_ok ..)) b hl ρ

include hE b hl in
protected theorem _root_.Sylvanite.SuiteId.securePT (s : SuiteId) (ρ : ∀ π, Nonempty ((T π).Refines (s.D.specL.addLeak E) (Shake.sponge.hash π))) {n}
    (s' : s.D.SecureL (s.D.specL.play s.D.good Rom) n) :
    s.D.SecurePT E c l (Shake.sponge.play T s.D.good) n :=
  s'.permT hE (s.carriesT b hl ρ) (by cases s <;> decide)

include hE b hl in
protected theorem _root_.Sylvanite.SuiteId.verifiablePT (s : SuiteId) (hv : s.verifiable) (ρ : ∀ π, Nonempty ((T π).Refines (s.D.specL.addLeak E) (Shake.sponge.hash π))) {n}
    (s' : s.D.VerifiableL (s.D.specL.play s.D.good Rom) n) :
    s.D.VerifiablePT E c l (Shake.sponge.play T s.D.good) n :=
  s'.permT hE (s.carriesT b hl ρ)

end Sylvanite.Suites
