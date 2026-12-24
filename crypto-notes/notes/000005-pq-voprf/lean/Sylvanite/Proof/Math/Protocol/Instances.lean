import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
import Sylvanite.Proof.Math.Nizk.ClientSuites
import Sylvanite.Proof.Math.PkCert.SuiteTables
/-! The complete suites. Written by tools/gen/instances.py from params/suites.json. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk

theorem P192T_maskFits : consts_P192T.GaussFits consts_P192T.ladY0 consts_P192T.J0 ∧
    consts_P192T.GaussFits consts_P192T.ladY1 consts_P192T.J1 ∧
    consts_P192T.GaussFits consts_P192T.ladG consts_P192T.Jg :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

set_option maxRecDepth 4000 in
theorem P192T_expands : suite_P192T.ExpandsUniformly (consts_P192T.fullResample cl_P192T keyCfg_P192T) :=
  Consts.full_expands (by decide +kernel) (by decide +kernel)
    (show 256 * 256 ≤ 17 * 2 ^ 20 by norm_num)

theorem V192_maskFits : consts_V192.GaussFits consts_V192.ladY0 consts_V192.J0 ∧
    consts_V192.GaussFits consts_V192.ladY1 consts_V192.J1 ∧
    consts_V192.GaussFits consts_V192.ladG consts_V192.Jg :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

set_option maxRecDepth 4000 in
theorem V192_expands : suite_V192.ExpandsUniformly (consts_V192.fullResample cl_V192 keyCfg_V192) :=
  Consts.full_expands (by decide +kernel) (by decide +kernel)
    (show 512 * 256 ≤ 17 * 2 ^ 20 by norm_num)

theorem V192T_maskFits : consts_V192T.GaussFits consts_V192T.ladY0 consts_V192T.J0 ∧
    consts_V192T.GaussFits consts_V192T.ladY1 consts_V192T.J1 ∧
    consts_V192T.GaussFits consts_V192T.ladG consts_V192T.Jg :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

set_option maxRecDepth 4000 in
theorem V192T_expands : suite_V192T.ExpandsUniformly (consts_V192T.fullResample cl_V192T keyCfg_V192T) :=
  Consts.full_expands (by decide +kernel) (by decide +kernel)
    (show 512 * 256 ≤ 17 * 2 ^ 20 by norm_num)

theorem B192_maskFits : consts_B192.GaussFits consts_B192.ladY0 consts_B192.J0 ∧
    consts_B192.GaussFits consts_B192.ladY1 consts_B192.J1 ∧
    consts_B192.GaussFits consts_B192.ladG consts_B192.Jg :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

set_option maxRecDepth 4000 in
theorem B192_expands : suite_B192.ExpandsUniformly (consts_B192.fullResample cl_B192 keyCfg_B192) :=
  Consts.full_expands (by decide +kernel) (by decide +kernel)
    (show 512 * 256 ≤ 17 * 2 ^ 20 by norm_num)

end Sylvanite.Suites
