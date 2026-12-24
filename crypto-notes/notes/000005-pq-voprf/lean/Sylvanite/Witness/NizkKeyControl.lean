import Sylvanite.Spec.Suite
import Sylvanite.Witness.NizkKeyChecks
import Sylvanite.Proof.Math.Final.SecureSuites
/-! Control: with the real key verifier the claim holds, so `KeyFails` tells the verifiers apart. -/
namespace Sylvanite.Witness.Cheat
open Nizk Suites Final
set_option maxRecDepth 8000

section
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

open Classical in
variable (C k) in
noncomputable def keyReal : KeyVerifier C k := fun A => whole (underA k C.hashes A).iop

theorem keyHolds {T : Setting C (proofs C.hashes c k)} {setup n}
    [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (h : (T.data setup).Secure₀ n) :
    ¬ KeyFails T (keyReal C k) := fun f =>
  f n fun A m t a b => (keyLoss_whole T A).trans_le (h.key A m t a b)
end

protected theorem _root_.Sylvanite.SuiteId.keyHolds (s : SuiteId) : ¬ KeyFails s.setting (keyReal s.C s.key) :=
  keyHolds (Setting.secure₀ (k := s.numbers) s.clientCores s.serverCores)

end Sylvanite.Witness.Cheat
