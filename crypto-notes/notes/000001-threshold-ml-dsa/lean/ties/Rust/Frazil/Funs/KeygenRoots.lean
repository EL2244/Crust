-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::keygen::roots::ODD]
    Source: 'frazil/src/keygen/roots.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.roots.ODD : Result Std.U64 := do
  let i ← seed_engine.large.P
  let i1 ← i - 1#u64
  i1 >>> 6#i32

/-- [frazil::keygen::roots::THIRD]
    Source: 'frazil/src/keygen/roots.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.roots.THIRD : Std.U64 := 112470112651307#u64

/-- [frazil::keygen::roots::ROOT]
    Source: 'frazil/src/keygen/roots.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.roots.ROOT : Std.U64 := 142677775827555#u64

/-- [frazil::keygen::roots::powers]: loop body 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.roots.powers_loop.body
  (g : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← e - 1#usize
    let i1 ← Array.index_usize out i
    let i2 ← seed_engine.large.mul i1 g
    let a ← Array.update out e i2
    ok (cont (iter1, a))

/-- [frazil::keygen::roots::powers]: loop 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop]
def _root_.frazil.keygen.roots.powers_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 64#usize)
  (g : Std.U64) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.roots.powers_loop.body g iter1 out1)
    (iter, out)

/-- [frazil::keygen::roots::powers]:
    Source: 'frazil/src/keygen/roots.rs' -/
def _root_.frazil.keygen.roots.powers : Result (Array Std.U64 64#usize) := do
  let out := Array.repeat 64#usize 1#u64
  let i ← keygen.roots.ODD
  let g ← seed_engine.large.power 31#u64 i
  keygen.roots.powers_loop { start := 1#usize, «end» := 64#usize } out g

/-- [frazil::keygen::roots::half_of]: loop body 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.roots.half_of_loop.body
  (powers : Array Std.U64 64#usize) (x : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (half : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some e =>
    let i ← 2#usize * e
    let i1 ← Array.index_usize powers i
    if i1 = x
    then ok (cont (iter1, e))
    else ok (cont (iter1, half))

/-- [frazil::keygen::roots::half_of]: loop 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop]
def _root_.frazil.keygen.roots.half_of_loop
  (iter : core.ops.range.Range Std.Usize) (powers : Array Std.U64 64#usize)
  (x : Std.U64) (half : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, half1) => keygen.roots.half_of_loop.body powers x iter1 half1)
    (iter, half)

/-- [frazil::keygen::roots::half_of]:
    Source: 'frazil/src/keygen/roots.rs' -/
@[reducible]
def _root_.frazil.keygen.roots.half_of
  (powers : Array Std.U64 64#usize) (x : Std.U64) : Result Std.Usize := do
  keygen.roots.half_of_loop { start := 0#usize, «end» := 32#usize } powers x
    64#usize

/-- [frazil::keygen::roots::over_root]:
    Source: 'frazil/src/keygen/roots.rs' -/
def _root_.frazil.keygen.roots.over_root
  (powers : Array Std.U64 64#usize) (square : Std.U64) : Result Std.U64 := do
  let i ← keygen.roots.ODD
  let i1 ← i / 2#u64
  let w ← seed_engine.large.power square i1
  let i2 ← seed_engine.large.mul w w
  let i3 ← seed_engine.large.mul square i2
  let half ← keygen.roots.half_of powers i3
  if half = 64#usize
  then ok 0#u64
  else
    let i4 ← 64#usize - half
    let i5 ← i4 % 64#usize
    let i6 ← Array.index_usize powers i5
    let inverse ← seed_engine.large.mul w i6
    let i7 ← seed_engine.large.mul square inverse
    let i8 ← seed_engine.large.P
    let i9 ← i8 / 2#u64
    if i7 > i9
    then let i10 ← seed_engine.large.P
         i10 - inverse
    else ok inverse

/-- [frazil::keygen::roots::over_cube]:
    Source: 'frazil/src/keygen/roots.rs' -/
def _root_.frazil.keygen.roots.over_cube (cube : Std.U64) : Result Std.U64 := do
  let i ← seed_engine.large.P
  let i1 ← i - 1#u64
  let i2 ← i1 - keygen.roots.THIRD
  let t ← seed_engine.large.power cube i2
  let i3 ← seed_engine.large.mul t t
  let i4 ← seed_engine.large.mul t cube
  let i5 ← seed_engine.large.mul i3 i4
  if i5 = 1#u64
  then ok t
  else ok 0#u64

/-- [frazil::keygen::roots::bits]: loop body 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.roots.bits_loop.body
  (points : Slice Std.U64) (squares : Slice Std.U64)
  (powers : Array Std.U64 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let i1 ← Slice.index_usize squares i
    let inverse ← keygen.roots.over_root powers i1
    let i2 ← Slice.index_usize points i
    let i3 ← seed_engine.large.mul i2 inverse
    let i4 ← seed_engine.large.add i3 1#u64
    let i5 ← seed_engine.large.P
    let i6 ← i5 / 2#u64
    let i7 ← i6 + 1#u64
    let i8 ← seed_engine.large.mul i4 i7
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1, good && (inverse != 0#u64)))

/-- [frazil::keygen::roots::bits]: loop 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop]
def _root_.frazil.keygen.roots.bits_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64)
  (squares : Slice Std.U64) (out : alloc.vec.Vec Std.U64)
  (powers : Array Std.U64 64#usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => keygen.roots.bits_loop.body points squares
      powers iter1 out1 good1)
    (iter, out, good)

/-- [frazil::keygen::roots::bits]:
    Source: 'frazil/src/keygen/roots.rs' -/
def _root_.frazil.keygen.roots.bits
  (points : Slice Std.U64) (squares : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    Std.U64))
  := do
  let powers ← keygen.roots.powers
  let i := Slice.len squares
  let (out1, good) ←
    keygen.roots.bits_loop { start := 0#usize, «end» := i } points squares out
      powers true
  if good
  then ok (core.result.Result.Ok (), out1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, out1)

/-- [frazil::keygen::roots::trits]: loop body 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.roots.trits_loop.body
  (points : Slice Std.U64) (kept : Slice Std.U64) (cubes : Slice Std.U64)
  (scale : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let i1 ← Slice.index_usize cubes i
    let t ← keygen.roots.over_cube i1
    let i2 ← Slice.index_usize points i
    let i3 ← Slice.index_usize kept i
    let i4 ← seed_engine.large.mul i3 t
    let i5 ← seed_engine.large.sub i2 i4
    let i6 ← seed_engine.large.mul t scale
    let i7 ← seed_engine.large.mul i5 i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1, good && (t != 0#u64)))

/-- [frazil::keygen::roots::trits]: loop 0:
    Source: 'frazil/src/keygen/roots.rs' -/
@[rust_loop]
def _root_.frazil.keygen.roots.trits_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64)
  (kept : Slice Std.U64) (cubes : Slice Std.U64) (out : alloc.vec.Vec Std.U64)
  (scale : Std.U64) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => keygen.roots.trits_loop.body points kept cubes
      scale iter1 out1 good1)
    (iter, out, good)

/-- [frazil::keygen::roots::trits]:
    Source: 'frazil/src/keygen/roots.rs' -/
def _root_.frazil.keygen.roots.trits
  (points : Slice Std.U64) (kept : Slice Std.U64) (cubes : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    Std.U64))
  := do
  let scale ← seed_engine.large.inverse keygen.roots.ROOT
  let i := Slice.len cubes
  let (out1, good) ←
    keygen.roots.trits_loop { start := 0#usize, «end» := i } points kept cubes
      out scale true
  if good
  then ok (core.result.Result.Ok (), out1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, out1)

end frazil
