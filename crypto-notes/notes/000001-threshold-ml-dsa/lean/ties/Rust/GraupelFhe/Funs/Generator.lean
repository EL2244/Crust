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

/-- [graupel_fhe::generator::ATTEMPTS]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.generator.ATTEMPTS : Std.Usize := 7#usize

/-- [graupel_fhe::generator::POLYS]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.generator.POLYS : Std.Usize := 11#usize

/-- [graupel_fhe::generator::RATIO]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.generator.RATIO : Std.I64 := 6#i64

/-- [graupel_fhe::generator::NONCE_SCALE]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.generator.NONCE_SCALE : Result (Array Std.U64 2#usize) := do
  let i ← lift (IScalar.hcast .U64 generator.RATIO)
  let i1 ← i * 32876#u64
  ok (Array.make 2#usize [ i1, 32876#u64 ])

/-- [graupel_fhe::generator::MASK_OFFSET]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.generator.MASK_OFFSET : Std.U64 := 349665143377#u64

/-- [graupel_fhe::generator::nonce_place::LAST]
    Source: 'graupel/fhe/src/generator.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.generator.nonce_place.LAST
  : Array (Std.Usize × Std.Usize × Std.Usize) 11#usize :=
  Array.make 11#usize [
    (0#usize, 5#usize, 1#usize), (0#usize, 11#usize, 1#usize), (0#usize,
    17#usize, 1#usize), (0#usize, 18#usize, 0#usize), (0#usize, 18#usize,
    1#usize), (0#usize, 19#usize, 0#usize), (0#usize, 19#usize, 1#usize),
    (1#usize, 18#usize, 0#usize), (1#usize, 18#usize, 1#usize), (1#usize,
    19#usize, 0#usize), (1#usize, 19#usize, 1#usize)
    ]

/-- [graupel_fhe::generator::nonce_place]:
    Source: 'graupel/fhe/src/generator.rs' -/
def _root_.graupel_fhe.generator.nonce_place
  (k : Std.Usize) (j : Std.Usize) : Result generator.NoncePlace := do
  if k < 6#usize
  then
    let ciphertext ← k / 3#usize
    let i ← k % 3#usize
    let i1 ← 6#usize * i
    let i2 ← j / 2#usize
    let place ← i1 + i2
    let coordinate ← j % 2#usize
    ok { ciphertext, place, coordinate }
  else
    let (ciphertext, place, coordinate) ←
      Array.index_usize generator.nonce_place.LAST j
    ok { ciphertext, place, coordinate }

end graupel_fhe
