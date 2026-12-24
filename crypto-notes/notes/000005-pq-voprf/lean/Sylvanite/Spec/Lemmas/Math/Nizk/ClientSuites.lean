import Sylvanite.Spec.Math.Nizk.ClientSuites
/-! The four configurations of the client's proof meet `Ok` and `Norms 202`. -/
open Polynomial ENNReal
namespace Sylvanite.Nizk
open Suites Math.Projection

theorem cl_P192T_ok : cl_P192T.Ok :=
  .of_num numA_P192T rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cl_P192T_norms : cl_P192T.Norms 202 :=
  ⟨⟨_, sound_P192T_xi, by decide +kernel⟩, ⟨_, sound_P192T_w, by decide +kernel⟩⟩

theorem cl_V192_ok : cl_V192.Ok :=
  .of_num numA_V192 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cl_V192_norms : cl_V192.Norms 202 :=
  ⟨⟨_, sound_V192_xi, by decide +kernel⟩, ⟨_, sound_V192_w, by decide +kernel⟩⟩

theorem cl_V192T_ok : cl_V192T.Ok :=
  .of_num numA_V192T rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cl_V192T_norms : cl_V192T.Norms 202 :=
  ⟨⟨_, sound_V192T_xi, by decide +kernel⟩, ⟨_, sound_V192T_w, by decide +kernel⟩⟩

theorem cl_B192_ok : cl_B192.Ok :=
  .of_num numA_B192 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cl_B192_norms : cl_B192.Norms 202 :=
  ⟨⟨_, sound_B192_xi, by decide +kernel⟩, ⟨_, sound_B192_w, by decide +kernel⟩⟩

end Sylvanite.Nizk
