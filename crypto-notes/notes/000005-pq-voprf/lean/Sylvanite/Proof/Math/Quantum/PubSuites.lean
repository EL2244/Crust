import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.PubSuites
import Sylvanite.Proof.Math.Quantum.ThinPub
/-! The classical start of the reductions for each suite. -/
namespace Sylvanite.Suites
open Nizk Consts Final Cost

theorem prices_le {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} (z : LazySizes C c k) (he : P.e ≤ 8) :
    tryPrice C k ≤ 2 ^ 33 ∧ pubPrice C k ≤ 2 ^ 33 := by
  obtain ⟨h₁, -, h₂, h₃, -, -, -, -, h₄, h₅⟩ := z
  have a := Nat.mul_le_mul h₃ h₂
  have b := Nat.mul_le_mul (Nat.add_le_add_left he 8) h₂
  have d := (Nat.le_mul_of_pos_right k.l k.logD.succ_pos).trans h₅
  unfold tryPrice pubPrice provePrice
  omega

theorem gauss_publishes {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)
    (s : C.Small c k) (z : LazyFits c k) (y : LazySizes C c k) (he : P.e ≤ 8) (g b) :
    Publishes h f (gaussParts C c k g b) (pubS (bridge h (proofBytes h f))
      (k.J * (gaussTries * (g.length + 1))) (gaussZ P.q k.J g b)) (2 ^ 34) :=
  have l := pubS_publishes h f s z _ fun _ _ e => (Sampler.run_queries e).2.2.le
  ⟨l.same, l.shown, l.quiet, fun A mat => (l.size A mat).mono
    ((prices_le y he).2.trans (Nat.pow_le_pow_right two_pos (by omega)))⟩

protected theorem _root_.Sylvanite.SuiteId.tries_pos (s : SuiteId) : 0 < s.P.keyTries := by cases s <;> decide

protected theorem _root_.Sylvanite.SuiteId.tryL_law (s : SuiteId) : CodeLaw (Z := s.seeded) s.bridge s.tryL (digestOf · 0) ⟨0, s.tries_pos⟩ (2 ^ 33) :=
  have l := tryL_law s.fits s.proofFits s.small s.lazyFits ⟨0, s.tries_pos⟩
  ⟨fun ws => (l.bound ws).mono (prices_le s.lazySizes (by cases s <;> decide)).1, l.eval⟩

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.publishes (s : SuiteId) : Publishes s.fits s.proofFits s.parts s.pubL (2 ^ 34) :=
  gauss_publishes _ _ s.small s.lazyFits s.lazySizes (by cases s <;> decide) _ _

end Sylvanite.Suites
