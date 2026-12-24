import Solution
import Witness.ArmCalls

/-!
# A run for each aarch64 theorem

Each theorem here has the name of a theorem of `Solution.lean`, and follows from it by a call that
meets all its hypotheses (`Witness/ArmCalls.lean`). `tools/Runs.lean` checks that every claim is
here.
-/

namespace FrodoAsm.Witness.Runs.Arm

open FrodoAsm.Arm ArmCalls

theorem FRODO_SAMPLE_SUBROUTINE_CORRECT :
    sample_runs (entry frodo_sample_mc) :=
  sample_runs_of Solution.Arm.FRODO_SAMPLE_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_SAMPLE_SUBROUTINE_SAFE :
    sample_quiet (entry frodo_sample_mc) :=
  sample_quiet_of Solution.Arm.FRODO_SAMPLE_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_PREP_DOT_SUBROUTINE_CORRECT :
    prep_runs (entry frodo_prep_dot_mc) .Dot :=
  prep_runs_of Solution.Arm.FRODO_PREP_DOT_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_PREP_DOT_SUBROUTINE_SAFE :
    prep_quiet (entry frodo_prep_dot_mc) :=
  prep_quiet_of Solution.Arm.FRODO_PREP_DOT_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_PREP_MLA_SUBROUTINE_CORRECT :
    prep_runs (entry frodo_prep_mla_mc) .Mla :=
  prep_runs_of Solution.Arm.FRODO_PREP_MLA_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_PREP_MLA_SUBROUTINE_SAFE :
    prep_quiet (entry frodo_prep_mla_mc) :=
  prep_quiet_of Solution.Arm.FRODO_PREP_MLA_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AS_DOT_SUBROUTINE_CORRECT :
    as_tile_runs (entry frodo_as_dot_mc) .Dot 4 :=
  as_tile_runs_of Solution.Arm.FRODO_AS_DOT_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_AS_DOT_SUBROUTINE_SAFE :
    as_tile_quiet (entry frodo_as_dot_mc) 4 :=
  as_tile_quiet_of Solution.Arm.FRODO_AS_DOT_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_AS_MLA_SUBROUTINE_CORRECT :
    as_tile_runs (entry frodo_as_mla_mc) .Mla 8 :=
  as_tile_runs_of Solution.Arm.FRODO_AS_MLA_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_AS_MLA_SUBROUTINE_SAFE :
    as_tile_quiet (entry frodo_as_mla_mc) 8 :=
  as_tile_quiet_of Solution.Arm.FRODO_AS_MLA_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_SA_DOT_SUBROUTINE_CORRECT :
    sa_tile_runs (entry frodo_sa_dot_mc) .Dot :=
  sa_tile_runs_of Solution.Arm.FRODO_SA_DOT_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_SA_DOT_SUBROUTINE_SAFE :
    sa_tile_quiet (entry frodo_sa_dot_mc) .Dot :=
  sa_tile_quiet_of Solution.Arm.FRODO_SA_DOT_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_SA_MLA_SUBROUTINE_CORRECT :
    sa_tile_runs (entry frodo_sa_mla_mc) .Mla :=
  sa_tile_runs_of Solution.Arm.FRODO_SA_MLA_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_SA_MLA_SUBROUTINE_SAFE :
    sa_tile_quiet (entry frodo_sa_mla_mc) .Mla :=
  sa_tile_quiet_of Solution.Arm.FRODO_SA_MLA_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT :
    rows_as_runs (entry frodo_rows_as_dot_mc) .Dot 64 :=
  rows_as_runs_of Solution.Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE :
    rows_as_quiet (entry frodo_rows_as_dot_mc) 64 :=
  rows_as_quiet_of Solution.Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT :
    rows_as_runs (entry frodo_rows_as_mla_mc) .Mla 0 :=
  rows_as_runs_of Solution.Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE :
    rows_as_quiet (entry frodo_rows_as_mla_mc) 0 :=
  rows_as_quiet_of Solution.Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT :
    rows_sa_runs (entry frodo_rows_sa_dot_mc) .Dot :=
  rows_sa_runs_of Solution.Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE :
    rows_sa_quiet (entry frodo_rows_sa_dot_mc) :=
  rows_sa_quiet_of Solution.Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT :
    rows_sa_runs (entry frodo_rows_sa_mla_mc) .Mla :=
  rows_sa_runs_of Solution.Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE :
    rows_sa_quiet (entry frodo_rows_sa_mla_mc) :=
  rows_sa_quiet_of Solution.Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_SQUEEZE2_SUBROUTINE_CORRECT :
    squeeze_runs (entry frodo_squeeze2_mc) 2 224 :=
  squeeze_runs_of Solution.Arm.FRODO_SQUEEZE2_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_SQUEEZE2_SUBROUTINE_SAFE :
    squeeze_quiet (entry frodo_squeeze2_mc) 2 224 :=
  squeeze_quiet_of Solution.Arm.FRODO_SQUEEZE2_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_SQUEEZE3_SUBROUTINE_CORRECT :
    squeeze_runs (entry frodo_squeeze3_mc) 3 224 :=
  squeeze_runs_of Solution.Arm.FRODO_SQUEEZE3_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_SQUEEZE3_SUBROUTINE_SAFE :
    squeeze_quiet (entry frodo_squeeze3_mc) 3 224 :=
  squeeze_quiet_of Solution.Arm.FRODO_SQUEEZE3_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem FRODO_SQUEEZE4_SUBROUTINE_CORRECT :
    squeeze_runs (entry frodo_squeeze4_mc) 4 624 :=
  squeeze_runs_of Solution.Arm.FRODO_SQUEEZE4_SUBROUTINE_CORRECT (by decide +kernel) (by decide)

theorem FRODO_SQUEEZE4_SUBROUTINE_SAFE :
    squeeze_quiet (entry frodo_squeeze4_mc) 4 624 :=
  squeeze_quiet_of Solution.Arm.FRODO_SQUEEZE4_SUBROUTINE_SAFE (by decide +kernel) (by decide)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT :
    keccak_runs (entry sha3_keccak_f1600_x1_scalar_mc) 128 :=
  keccak_runs_of Solution.Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT
    (by decide +kernel) (by decide)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE :
    keccak_quiet (entry sha3_keccak_f1600_x1_scalar_mc) 128 :=
  keccak_quiet_of Solution.Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE
    (by decide +kernel) (by decide)

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT :
    keccak_runs (entry sha3_keccak_f1600_x1_sha3_mc) 64 :=
  keccak_runs_of Solution.Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT
    (by decide +kernel) (by decide)

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE :
    keccak_quiet (entry sha3_keccak_f1600_x1_sha3_mc) 64 :=
  keccak_quiet_of Solution.Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE
    (by decide +kernel) (by decide)

end FrodoAsm.Witness.Runs.Arm
