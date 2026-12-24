import Sylvanite.Spec.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Spec.Math.Protocol.Bytes.Proofs
import Sylvanite.Spec.Lemmas.Math.Nizk.ClientSuites
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
/-! The L1 norm of `t` in the four suites, and `Consts.ProofFits` for each. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk

set_option maxRecDepth 4000 in
theorem P192T_t_l1 : ∑ i, |Neg.coeff P192T.t i| = 11 :=
  (Finset.sum_congr rfl fun i _ => congrArg abs (coeff_ofList (d := 256) _ i)).trans (by decide +kernel)

theorem P192T_proofFits : Consts.ProofFits cl_P192T keyCfg_P192T := by constructor <;> decide +kernel

set_option maxRecDepth 4000 in
theorem V192_t_l1 : ∑ i, |Neg.coeff V192.t i| = 1531 :=
  (Finset.sum_congr rfl fun i _ => congrArg abs (coeff_ofList (d := 64) _ i)).trans (by decide +kernel)

theorem V192_proofFits : Consts.ProofFits cl_V192 keyCfg_V192 := by constructor <;> decide +kernel

set_option maxRecDepth 4000 in
theorem V192T_t_l1 : ∑ i, |Neg.coeff V192T.t i| = 1531 :=
  (Finset.sum_congr rfl fun i _ => congrArg abs (coeff_ofList (d := 64) _ i)).trans (by decide +kernel)

theorem V192T_proofFits : Consts.ProofFits cl_V192T keyCfg_V192T := by constructor <;> decide +kernel

set_option maxRecDepth 4000 in
theorem B192_t_l1 : ∑ i, |Neg.coeff B192.t i| = 1531 :=
  (Finset.sum_congr rfl fun i _ => congrArg abs (coeff_ofList (d := 64) _ i)).trans (by decide +kernel)

theorem B192_proofFits : Consts.ProofFits cl_B192 keyCfg_B192 := by constructor <;> decide +kernel

end Sylvanite.Suites
