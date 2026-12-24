import Sylvanite.Spec.Uc.QMixDummy
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Quantum.ClientSim
/-! The test for sessions that an all-dummy client cannot stand in for. -/
namespace Sylvanite.Final.Uc
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR C N q))

/-- Some session has a key without a witness, or a point that is zero or cancels the key. -/
noncomputable def unfitJ : List ((C.suite N).ClientKey × Bytes × List Bytes) →
    Comp Bytes (Bridge.RB Bytes Block) Bool
  | [] => pure false
  | a :: l => do
    let b ← (testStart W Good a.1 a.2.1 a.2.2).subst ι
    (b || ·) <$> unfitJ l

end Sylvanite.Final.Uc
