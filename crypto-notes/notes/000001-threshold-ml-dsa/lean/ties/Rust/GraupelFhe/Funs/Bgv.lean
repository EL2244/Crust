-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::bgv::PRIMES]
    Source: 'graupel/fhe/src/bgv.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.bgv.PRIMES : Array Std.U64 34#usize :=
  Array.make 34#usize [
    232798721#u64, 234572801#u64, 232207361#u64, 231024641#u64, 236346881#u64,
    236938241#u64, 230039041#u64, 378470401#u64, 378273281#u64, 1001566721#u64,
    268477441#u64, 269660161#u64, 1002355201#u64, 95208961#u64, 94026241#u64,
    1000975361#u64, 536166401#u64, 537349121#u64, 266506241#u64, 19909121#u64,
    20697601#u64, 21091841#u64, 16360961#u64, 21880321#u64, 14784001#u64,
    24640001#u64, 24837121#u64, 13009921#u64, 47308801#u64, 935925761#u64,
    931392001#u64, 939079681#u64, 939671041#u64, 929420801#u64
    ]

/-- [graupel_fhe::bgv::LEVELS]
    Source: 'graupel/fhe/src/bgv.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.bgv.LEVELS : Std.Usize := 29#usize

end graupel_fhe
