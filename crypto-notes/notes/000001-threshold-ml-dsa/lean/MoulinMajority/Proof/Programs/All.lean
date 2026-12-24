import MoulinMajority.Proof.Packed.AlgKron
import MoulinMajority.Proof.Packed.ProgTop
import MoulinMajority.Proof.Programs.BatchAll
import MoulinMajority.Proof.Programs.MakeTop
import MoulinMajority.Proof.Programs.Planned
import MoulinMajority.Proof.Programs.Programs
import MoulinMajority.Proof.Programs.Solve
import MoulinMajority.Proof.Programs.Traced
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority

theorem planned : Planned := planned_of shapeMake Prog.shapeBatch
theorem programs : ProgramLaws :=
  programs_of (programsMake solves lawSolved traced) (Prog.programsBatch solves lawSolved traced)
    (Prog.programs sizes shapes kinds kron)
end MoulinMajority
