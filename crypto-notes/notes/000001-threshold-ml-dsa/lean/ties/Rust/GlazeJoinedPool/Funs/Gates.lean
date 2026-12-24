-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedPool.Types
import Rust.GlazeJoinedPool.Funs.Place
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::gates::COMB_64]
    Source: 'glaze/joined/src/gates.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.gates.COMB_64 : Array Std.U64 64#usize :=
  Array.make 64#usize [
    3927599708#u64, 5595215979#u64, 12514039749#u64, 16092576927#u64,
    21287963256#u64, 26442310687#u64, 30651793590#u64, 36192126143#u64,
    40822341555#u64, 45770255273#u64, 51165414621#u64, 55795028112#u64,
    61254744501#u64, 66345627256#u64, 71396116803#u64, 76988152972#u64,
    81948559695#u64, 87545822628#u64, 92902238229#u64, 98225135647#u64,
    104002659922#u64, 109240124282#u64, 115135851100#u64, 120618759588#u64,
    126386346587#u64, 132254029521#u64, 137876483739#u64, 144058564421#u64,
    149668864465#u64, 156025111199#u64, 161763337717#u64, 168193232056#u64,
    174135333480#u64, 180606126440#u64, 186768261392#u64, 193293010640#u64,
    199662070964#u64, 206270417459#u64, 212828097776#u64, 219548891480#u64,
    226282457750#u64, 233138147200#u64, 240042357285#u64, 247049431230#u64,
    254124962263#u64, 261296086854#u64, 268547495021#u64, 275893429296#u64,
    283327671593#u64, 290858528207#u64, 298484119827#u64, 306210092729#u64,
    314036704317#u64, 321968475312#u64, 330006782045#u64, 338155764558#u64,
    346417425720#u64, 354795942030#u64, 363293637968#u64, 371915102266#u64,
    380662532120#u64, 389541882352#u64, 398552782642#u64, 407713757321#u64
    ]

/-- [glaze_joined::gates::coefficients]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.coefficients_loop0_loop0.body
  (table : Slice Std.U64) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← lift (~~~ j)
    let i1 ← lift (i &&& s)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← core.num.U64.count_ones i2
    let i4 ← i3 % 2#u32
    let i5 ← Slice.index_usize table j
    let i6 ← lift (UScalar.hcast .I64 i5)
    let x ← moulin_core.field.Fp.from_i64 i6
    if i4 = 1#u32
    then
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub sum x
      ok (cont (iter1, sum1))
    else
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum x
      ok (cont (iter1, sum1))

/-- [glaze_joined::gates::coefficients]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.coefficients_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (s : Std.Usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => gates.coefficients_loop0_loop0.body table s iter1
      sum1)
    (iter, sum)

/-- [glaze_joined::gates::coefficients]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.coefficients_loop0.body
  (table : Slice Std.U64) (inverse : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i := Slice.len table
    let sum ←
      gates.coefficients_loop0_loop0 { start := 0#usize, «end» := i } table s
        moulin_core.field.Fp.ZERO
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul sum inverse
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_joined::gates::coefficients]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.coefficients_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (inverse : moulin_core.field.Fp) (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => gates.coefficients_loop0.body table inverse iter1
      out1)
    (iter, out)

/-- [glaze_joined::gates::coefficients]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.coefficients
  (table : Slice Std.U64) : Result (alloc.vec.Vec moulin_core.field.Fp) := do
  let i := Slice.len table
  let i1 ← lift (UScalar.hcast .I64 i)
  let f ← moulin_core.field.Fp.from_i64 i1
  let inverse ← moulin_core.field.Fp.inv f
  let i2 := Slice.len table
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let i3 := Slice.len table
  gates.coefficients_loop0 { start := 0#usize, «end» := i3 } table inverse out

/-- [glaze_joined::gates::of_index]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.of_index
  (index : Std.Usize) : Result (alloc.vec.Vec moulin_core.field.Fp) := do
  if index = 6#usize
  then let s ← lift (Array.to_slice gates.COMB_64)
       gates.coefficients s
  else let s ← lift (Array.to_slice glaze.tables.COMB)
       gates.coefficients s

/-- [glaze_joined::gates::top]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.top
  (chain : Std.Usize) (far : Std.U64) : Result moulin_core.field.Fp := do
  let i ← glaze.params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I64 i)
  let unit ← moulin_core.field.Fp.from_i64 i1
  let i2 ← lift (UScalar.hcast .I64 far)
  let f ← moulin_core.field.Fp.from_i64 i2
  let f1 ← moulin_core.field.Fp.inv unit
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let i3 ← lift (UScalar.hcast .I64 chain)
  let f3 ← moulin_core.field.Fp.from_i64 i3
  moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::new]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.new
  (place1 : place.Placement) (far : Std.U64) : Result gates.Gates := do
  let p ← place.Placement.Insts.CoreCloneClone.clone place1
  let v ← gates.of_index place1.index
  ok
    {
      place := p,
      far,
      stage := 0#usize,
      coefficients := v,
      inverses := (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp)),
      stored := (alloc.vec.Vec.new moulin_mpc.program.Stored),
      next_bit := none,
      chain := moulin_mpc.program.Wires.NONE,
      pairs :=
        (alloc.vec.Vec.new
          (moulin_mpc.program.Wires
          ×
          moulin_mpc.program.Stored)),
      triple := moulin_mpc.program.Wires.NONE,
      level := (alloc.vec.Vec.new moulin_mpc.program.Wires),
      e := moulin_mpc.program.Wires.NONE
    }

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::rounds]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.rounds (self : gates.Gates) : Result Std.Usize := do
  let i ← self.place.chain - 2#usize
  let i1 ← self.place.index - 2#usize
  core.cmp.Ord.max.trait_default core.cmp.OrdUsize i i1

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::number]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.number
  (self : gates.Gates) (s : place.Sign) : Result Std.Usize := do
  match s with
  | place.Sign.Chain i => ok i
  | place.Sign.Index i => self.place.chain + i

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::sources]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.sources_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (s : place.Sign)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i3 ←
      place.Placement.sign
        {
          coins := i,
          chain := i1,
          index := i2,
          shape := a,
          first := a1,
          layout := l
        } s k
    let w1 ← moulin_mpc.program.Wire.slot i3
    let w2 ← alloc.vec.Vec.push w w1
    ok (cont (iter1, w2))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::sources]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.sources_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout)
  (s : place.Sign) (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, w1) => gates.Gates.sources_loop.body i i1 i2 a a1 l s iter1
      w1)
    (iter, w)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::sources]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.sources
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let w := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.coins
  let w1 ←
    gates.Gates.sources_loop { start := 0#usize, «end» := self.place.coins }
      self.place.coins self.place.chain self.place.index self.place.shape
      self.place.first self.place.layout s w
  let s1 := alloc.vec.Vec.deref w1
  moulin_mpc.program.Program.list program s1

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::twin]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.twin_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (s : place.Sign) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i3 ←
      place.Placement.twin
        {
          coins := i,
          chain := i1,
          index := i2,
          shape := a,
          first := a1,
          layout := l
        } s j k
    let w1 ← moulin_mpc.program.Wire.slot i3
    let w2 ← alloc.vec.Vec.push w w1
    ok (cont (iter1, w2))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::twin]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.twin_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout)
  (s : place.Sign) (j : Std.Usize) (w : alloc.vec.Vec moulin_mpc.program.Wire)
  :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, w1) => gates.Gates.twin_loop.body i i1 i2 a a1 l s j iter1 w1)
    (iter, w)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::twin]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.twin
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (j : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let w := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.coins
  let w1 ←
    gates.Gates.twin_loop { start := 0#usize, «end» := self.place.coins }
      self.place.coins self.place.chain self.place.index self.place.shape
      self.place.first self.place.layout s j w
  let s1 := alloc.vec.Vec.deref w1
  moulin_mpc.program.Program.list program s1

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::by_sign]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.by_sign
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (j : Std.Usize) (y : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let (r, program2) ← gates.Gates.twin self program1 s j
  let i ← gates.Gates.number self s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Stored) self.stored i
  moulin_mpc.program.Program.times_sign program2 a s1 y r

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::signed]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.signed
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (scale : moulin_core.field.Fp) :
  Result (moulin_mpc.program.Input × moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let i ← gates.Gates.number self s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Stored) self.stored i
  let f ← moulin_mpc.program.Factor.stored scale s1
  ok ({ wires := a, factor := f }, program1)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::product]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.product_loop.body
  (x : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (both : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) x k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) y k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let both1 ← alloc.vec.Vec.push both f2
    ok (cont (iter1, both1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::product]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.product_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (both : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, both1) => gates.Gates.product_loop.body x y iter1 both1)
    (iter, both)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::product]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.product
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (t : place.Sign) :
  Result ((moulin_mpc.program.Wires × moulin_mpc.program.Stored) ×
    moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let (b, program2) ← gates.Gates.sources self program1 t
  let (wires, program3) ← moulin_mpc.program.Program.products_of program2 a b
  let i ← gates.Gates.number self s
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) self.inverses i
  let i1 ← gates.Gates.number self t
  let y ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) self.inverses i1
  let i2 := alloc.vec.Vec.len x
  let both := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let i3 := alloc.vec.Vec.len x
  let both1 ←
    gates.Gates.product_loop { start := 0#usize, «end» := i3 } x y both
  let s1 := alloc.vec.Vec.deref both1
  let (s2, program4) ← moulin_mpc.program.Program.store program3 s1
  ok ((wires, s2), program4)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::merge]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.merge
  (self : gates.Gates) (program : moulin_mpc.program.Program)
  («at» : Std.Usize) (s : place.Sign) (j : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← «at» + 1#usize
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level i
  let (w1, program1) ← gates.Gates.by_sign self program s j w
  let w2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level «at»
  moulin_mpc.program.Program.combine program1 w2 moulin_core.field.Fp.ONE w1
    moulin_core.field.Fp.ONE

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::second]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.second
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let i ← place.Placement.twins self.place (place.Sign.Index 4#usize)
  let last ← i - 1#usize
  let (out, program1) ←
    gates.Gates.merge self program 0#usize (place.Sign.Index 4#usize) last
  let (w, program2) ←
    gates.Gates.merge self program1 2#usize (place.Sign.Index 5#usize) last
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ out, w ] : Array
      moulin_mpc.program.Wires 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok ({ self with level := ret }, program2)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::third]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.third_loop.body
  (self : gates.Gates) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, level))
  | some j =>
    let i ← 2#usize * j
    let (w, program1) ←
      gates.Gates.merge self program i (place.Sign.Index 6#usize) j
    let level1 ← alloc.vec.Vec.push level w
    ok (cont (iter1, program1, level1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::third]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.third_loop
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, level1) => gates.Gates.third_loop.body self iter1
      program1 level1)
    (iter, program, level)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::third]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.third
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let level := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires 4#usize
  let (program1, level1) ←
    gates.Gates.third_loop { start := 0#usize, «end» := 4#usize } self program
      level
  ok ({ self with level := level1 }, program1)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::form]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.form_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (i3 : Std.U64) (i4 : Std.Usize)
  (c : alloc.vec.Vec moulin_core.field.Fp)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (t : Std.Usize)
  (c1 : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (program, inputs))
  | some i5 =>
    let i6 ← 1#usize <<< i5
    let i7 ← lift (t ||| i6)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c1 i7
    let (i8, program1) ←
      gates.Gates.signed
        {
          place :=
            {
              coins := i,
              chain := i1,
              index := i2,
              shape := a,
              first := a1,
              layout := l
            },
          far := i3,
          stage := i4,
          coefficients := c,
          inverses := v,
          stored := v1,
          next_bit := o,
          chain := w,
          pairs := v2,
          triple := w1,
          level := v3,
          e := w2
        } program (place.Sign.Index i5) f
    let inputs1 ← alloc.vec.Vec.push inputs i8
    ok (cont (iter1, program1, inputs1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::form]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.form_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout) (i3 : Std.U64)
  (i4 : Std.Usize) (c : alloc.vec.Vec moulin_core.field.Fp)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (program : moulin_mpc.program.Program)
  (t : Std.Usize) (c1 : alloc.vec.Vec moulin_core.field.Fp)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Input))
  := do
  loop
    (fun (iter1, program1, inputs1) => gates.Gates.form_loop0.body i i1 i2 a a1
      l i3 i4 c v v1 o w v2 w1 v3 w2 t c1 iter1 program1 inputs1)
    (iter, program, inputs)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::form]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.form_loop1.body
  (v : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (t : Std.Usize) (c : alloc.vec.Vec moulin_core.field.Fp)
  (masks : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some p =>
    let (w, inv) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_mpc.program.Wires × moulin_mpc.program.Stored)) v p
    let i ← Array.index_usize masks p
    let i1 ← lift (t ||| i)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c i1
    let f1 ← moulin_mpc.program.Factor.stored f inv
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := w, factor := f1 } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::form]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.form_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (t : Std.Usize) (c : alloc.vec.Vec moulin_core.field.Fp)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input)
  (masks : Array Std.Usize 3#usize) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => gates.Gates.form_loop1.body v t c masks iter1
      inputs1)
    (iter, inputs)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::form]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.form
  (self : gates.Gates) (program : moulin_mpc.program.Program) (t : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let ones ← moulin_mpc.program.Program.ones program self.place.coins
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) self.coefficients t
  let f1 ← moulin_mpc.program.Factor.number f
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ { wires := ones, factor := f1 } ] : Array
      moulin_mpc.program.Input 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (program1, inputs) ←
    gates.Gates.form_loop0 { start := 0#usize, «end» := 3#usize }
      self.place.coins self.place.chain self.place.index self.place.shape
      self.place.first self.place.layout self.far self.stage self.coefficients
      self.inverses self.stored self.next_bit self.chain self.pairs self.triple
      self.level self.e program t self.coefficients ret
  let inputs1 ←
    gates.Gates.form_loop1 { start := 0#usize, «end» := 3#usize } self.pairs t
      self.coefficients inputs
      (Array.make 3#usize [ 3#usize, 5#usize, 6#usize ])
  let i ← lift (t ||| 7#usize)
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) self.coefficients i
  let f3 ← moulin_mpc.program.Factor.number f2
  let inputs2 ←
    alloc.vec.Vec.push inputs1 ({ wires := self.triple, factor := f3 } :
      moulin_mpc.program.Input)
  let s := alloc.vec.Vec.deref inputs2
  moulin_mpc.program.Program.lanes program1 s

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::leaves]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.leaves_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (i3 : Std.U64) (i4 : Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v3 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (w2 : moulin_mpc.program.Wires)
  (wide : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires) × moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires)) ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (v4, program, level))
  | some j =>
    let i5 ← b <<< 3#i32
    let i6 ← j >>> wide
    let i7 ← 4#usize + b
    let i8 ← i6 <<< i7
    let i9 ← lift (i5 ||| i8)
    let i10 ← lift (j &&& wide)
    let i11 ← i10 <<< 6#i32
    let given ← lift (i9 ||| i11)
    let (w3, program1) ←
      gates.Gates.form
        {
          place :=
            {
              coins := i,
              chain := i1,
              index := i2,
              shape := a,
              first := a1,
              layout := l
            },
          far := i3,
          stage := i4,
          coefficients := v,
          inverses := v1,
          stored := v2,
          next_bit := o,
          chain := w,
          pairs := v3,
          triple := w1,
          level := v4,
          e := w2
        } program given
    let i12 ← 5#usize - b
    let i13 ← 1#usize <<< i12
    let i14 ← lift (given ||| i13)
    let (w4, program2) ←
      gates.Gates.form
        {
          place :=
            {
              coins := i,
              chain := i1,
              index := i2,
              shape := a,
              first := a1,
              layout := l
            },
          far := i3,
          stage := i4,
          coefficients := v,
          inverses := v1,
          stored := v2,
          next_bit := o,
          chain := w,
          pairs := v3,
          triple := w1,
          level := v4,
          e := w2
        } program1 i14
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ w3, w4 ] : Array
        moulin_mpc.program.Wires 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i15 ← 5#usize - b
    let (w5, program3) ←
      gates.Gates.merge
        {
          place :=
            {
              coins := i,
              chain := i1,
              index := i2,
              shape := a,
              first := a1,
              layout := l
            },
          far := i3,
          stage := i4,
          coefficients := v,
          inverses := v1,
          stored := v2,
          next_bit := o,
          chain := w,
          pairs := v3,
          triple := w1,
          level := ret,
          e := w2
        } program2 0#usize (place.Sign.Index i15) j
    let level1 ← alloc.vec.Vec.push level w5
    ok (cont (iter1, ret, program3, level1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::leaves]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.leaves_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout) (i3 : Std.U64)
  (i4 : Std.Usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v3 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v4 : alloc.vec.Vec moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (program : moulin_mpc.program.Program)
  (wide : Std.Usize) (level : alloc.vec.Vec moulin_mpc.program.Wires)
  (b : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) × moulin_mpc.program.Program
    × (alloc.vec.Vec moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, v5, program1, level1) => gates.Gates.leaves_loop0_loop0.body i
      i1 i2 a a1 l i3 i4 v v1 v2 o w v3 w1 w2 wide b iter1 v5 program1 level1)
    (iter, v4, program, level)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::leaves]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.leaves_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (i3 : Std.U64) (i4 : Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v3 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (w2 : moulin_mpc.program.Wires)
  (wide : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires) × moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (program, level))
  | some b =>
    let i5 ← 2#usize <<< wide
    let (v5, program1, level1) ←
      gates.Gates.leaves_loop0_loop0 { start := 0#usize, «end» := i5 } i i1 i2
        a a1 l i3 i4 v v1 v2 o w v3 w1 v4 w2 program wide level b
    ok (cont (iter1, v5, program1, level1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::leaves]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.leaves_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout) (i3 : Std.U64)
  (i4 : Std.Usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v3 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v4 : alloc.vec.Vec moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (program : moulin_mpc.program.Program)
  (wide : Std.Usize) (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, v5, program1, level1) => gates.Gates.leaves_loop0.body i i1 i2
      a a1 l i3 i4 v v1 v2 o w v3 w1 w2 wide iter1 v5 program1 level1)
    (iter, v4, program, level)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::leaves]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.leaves
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let wide ← self.place.index - 6#usize
  let i ← 4#usize <<< wide
  let level := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires i
  let (program1, level1) ←
    gates.Gates.leaves_loop0 { start := 0#usize, «end» := 2#usize }
      self.place.coins self.place.chain self.place.index self.place.shape
      self.place.first self.place.layout self.far self.stage self.coefficients
      self.inverses self.stored self.next_bit self.chain self.pairs self.triple
      self.level self.e program wide level
  ok ({ self with level := level1 }, program1)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::chain_step]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.chain_step
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  match self.next_bit with
  | none => ok (self, program)
  | some i =>
    let ones ← moulin_mpc.program.Program.ones program self.place.coins
    let (y, program1) ←
      moulin_mpc.program.Program.combine program self.chain
        moulin_core.field.Fp.ONE ones moulin_core.field.Fp.ONE
    let (w, program2) ←
      gates.Gates.by_sign self program1 (place.Sign.Chain i) 0#usize y
    let f ← moulin_mpc.program.HALF
    let f1 ← moulin_mpc.program.HALF
    let (w1, program3) ← moulin_mpc.program.Program.combine program2 y f w f1
    let o ← lift (Usize.checked_sub i 1#usize)
    ok ({ self with next_bit := o, chain := w1 }, program3)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::roots]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.roots_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (program : moulin_mpc.program.Program)
  (s : place.Sign) (iter : core.ops.range.Range Std.Usize)
  (squares1 : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, squares1))
  | some k =>
    let i3 ←
      place.Placement.sign
        {
          coins := i,
          chain := i1,
          index := i2,
          shape := a,
          first := a1,
          layout := l
        } s k
    let i4 ← moulin_mpc.layout.Layout.square program.layout i3
    let f ← moulin_mpc.program.Program.opened_product program i4
    let squares2 ← alloc.vec.Vec.push squares1 f
    ok (cont (iter1, squares2))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::roots]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.roots_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout)
  (program : moulin_mpc.program.Program) (s : place.Sign)
  (squares1 : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, squares2) => gates.Gates.roots_loop0.body i i1 i2 a a1 l
      program s iter1 squares2)
    (iter, squares1)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::roots]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.roots_loop1.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some k =>
    if sound
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) inverses k
      let sound1 ←
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      ok (cont (iter1, sound1))
    else ok (cont (iter1, false))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::roots]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.roots_loop1
  (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (sound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => gates.Gates.roots_loop1.body inverses iter1 sound1)
    (iter, sound)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::roots]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.roots
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  :
  Result (Bool × gates.Gates × moulin_mpc.program.Program)
  := do
  let squares1 :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp self.place.coins
  let (program1, squares2) ←
    gates.Gates.roots_loop0 { start := 0#usize, «end» := self.place.coins }
      self.place.coins self.place.chain self.place.index self.place.shape
      self.place.first self.place.layout program s squares1
  let s1 := alloc.vec.Vec.deref squares2
  let inverses ← moulin_core.field.Fp.inverse_roots s1
  let i := alloc.vec.Vec.len inverses
  let sound ←
    gates.Gates.roots_loop1 { start := 0#usize, «end» := i } inverses true
  let s2 := alloc.vec.Vec.deref inverses
  let (s3, program2) ← moulin_mpc.program.Program.store program1 s2
  let v ← alloc.vec.Vec.push self.stored s3
  let v1 ← alloc.vec.Vec.push self.inverses inverses
  ok (sound, { self with inverses := v1, stored := v }, program2)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::start]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.start_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Gates ×
    moulin_mpc.program.Program × Bool) (gates.Gates ×
    moulin_mpc.program.Program × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program, sound))
  | some i =>
    let (b, self1, program1) ←
      gates.Gates.roots self program (place.Sign.Chain i)
    ok (cont (iter1, self1, program1, sound && b))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::start]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.start_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (gates.Gates × moulin_mpc.program.Program × Bool)
  := do
  loop
    (fun (iter1, self1, program1, sound1) => gates.Gates.start_loop0.body iter1
      self1 program1 sound1)
    (iter, self, program, sound)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::start]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.start_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Gates ×
    moulin_mpc.program.Program × Bool) (gates.Gates ×
    moulin_mpc.program.Program × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program, sound))
  | some i =>
    let (b, self1, program1) ←
      gates.Gates.roots self program (place.Sign.Index i)
    ok (cont (iter1, self1, program1, sound && b))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::start]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (gates.Gates × moulin_mpc.program.Program × Bool)
  := do
  loop
    (fun (iter1, self1, program1, sound1) => gates.Gates.start_loop1.body iter1
      self1 program1 sound1)
    (iter, self, program, sound)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::start]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.start
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × gates.Gates ×
    moulin_mpc.program.Program)
  := do
  let (self1, program1, sound) ←
    gates.Gates.start_loop0 { start := 0#usize, «end» := self.place.chain }
      self program true
  let (self2, program2, sound1) ←
    gates.Gates.start_loop1 { start := 0#usize, «end» := self1.place.index }
      self1 program1 sound
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.OpenedValue sound1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let f ← gates.top self.place.chain self2.far
    let f1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add
        moulin_core.field.Fp.ONE f
    let f2 ← moulin_mpc.program.HALF
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_mpc.program.HALF
    let q ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let i ← self.place.chain - 2#usize
    let i1 ← self.place.chain - 1#usize
    let ((both, inverses), program3) ←
      gates.Gates.product self2 program2 (place.Sign.Chain i) (place.Sign.Chain
        i1)
    let ones ← moulin_mpc.program.Program.ones program3 self2.place.coins
    let f5 ← moulin_mpc.program.HALF
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 q
    let f7 ← moulin_mpc.program.Factor.number f6
    let f8 ← moulin_mpc.program.HALF
    let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 q
    let (i2, program4) ←
      gates.Gates.signed self2 program3 (place.Sign.Chain i) f9
    let (i3, program5) ←
      gates.Gates.signed self2 program4 (place.Sign.Chain i1) q
    let f10 ← moulin_mpc.program.Factor.stored q inverses
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [
          ({ wires := ones, factor := f7 } : moulin_mpc.program.Input), i2, i3,
          ({ wires := both, factor := f10 } : moulin_mpc.program.Input)
          ]))
    let (w, program6) ← moulin_mpc.program.Program.lanes program5 s
    let i4 ← self.place.chain - 3#usize
    let (self3, program7) ←
      gates.Gates.chain_step { self2 with next_bit := (some i4), chain := w }
        program6
    let s1 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 0#usize
    let s2 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 1#usize
    let (p, program8) ← gates.Gates.product self3 program7 s1 s2
    let s3 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 0#usize
    let s4 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (p1, program9) ← gates.Gates.product self3 program8 s3 s4
    let s5 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 1#usize
    let s6 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (p2, program10) ← gates.Gates.product self3 program9 s5 s6
    let y ←
      lift (Std.Array.to_slice (Array.make 3#usize [ p, p1, p2 ] : Array
        (moulin_mpc.program.Wires × moulin_mpc.program.Stored) 3#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (w01, i01) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_mpc.program.Wires × moulin_mpc.program.Stored)) ret 0#usize
    let f11 ← moulin_mpc.program.Factor.stored moulin_core.field.Fp.ONE i01
    let s7 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          ({ wires := w01, factor := f11 } : moulin_mpc.program.Input)
          ]))
    let (s01, program11) ← moulin_mpc.program.Program.lanes program10 s7
    let s8 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (w1, program12) ←
      gates.Gates.by_sign { self3 with pairs := ret } program11 s8 0#usize s01
    ok (core.result.Result.Ok (),
      {
        self3
          with
          inverses := (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp)),
          pairs := ret,
          triple := w1
      }, program12)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self2, program2)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::stage]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.impl.stage
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) × gates.Gates ×
    moulin_mpc.program.Program)
  := do
  let wide ← self.place.index - 6#usize
  let i ← gates.Gates.rounds self
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn (self.stage <= i)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← self.stage + 1#usize
    if self.stage = 0#usize
    then
      let (r1, self1, program1) ←
        gates.Gates.start { self with stage := i1 } program
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 ← gates.Gates.rounds self1
        ok (core.result.Result.Ok (self.stage < i2), self1, program1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r2, self1, program1)
    else
      let i2 ← gates.Gates.rounds { self with stage := i1 }
      let (self1, program1) ←
        if self.stage = i2
        then
          do
          let i3 ← glaze.params.UNITS_PER_LN2
          let i4 ← lift (UScalar.hcast .I64 i3)
          let unit ← moulin_core.field.Fp.from_i64 i4
          let w ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_mpc.program.Wires) self.level 0#usize
          let (w1, program2) ←
            moulin_mpc.program.Program.combine program self.chain unit w
              moulin_core.field.Fp.ONE
          ok ({ self with stage := i1, e := w1 }, program2)
        else
          do
          let (self2, program2) ←
            gates.Gates.chain_step { self with stage := i1 } program
          if self.stage = 1#usize
          then gates.Gates.leaves self2 program2
          else
            let i3 ← 2#usize + wide
            if self.stage = i3
            then gates.Gates.second self2 program2
            else
              let i4 ← 3#usize + wide
              if self.stage = i4
              then
                let (w, program3) ←
                  gates.Gates.merge self2 program2 0#usize (place.Sign.Index
                    3#usize) 0#usize
                let y ←
                  lift (Std.Array.to_slice (Array.make 1#usize [ w ] : Array
                    moulin_mpc.program.Wires 1#usize))
                let ret := alloc.slice.Slice.into_vec y
                ok ({ self2 with level := ret }, program3)
              else
                if self.stage = 2#usize
                then gates.Gates.third self2 program2
                else ok (self2, program2)
      let i3 ← gates.Gates.rounds self1
      ok (core.result.Result.Ok (self.stage < i3), self1, program1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, program)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::masks]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.Gates.masks_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array (Array Std.Usize 3#usize) 5#usize) (a1 : Array Std.Usize 5#usize)
  (l : moulin_mpc.layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i3 ← k / 4#usize
    let i4 ← k % 4#usize
    let i5 ←
      place.Placement.mask
        {
          coins := i,
          chain := i1,
          index := i2,
          shape := a,
          first := a1,
          layout := l
        } i3 i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::masks]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.Gates.masks_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array (Array Std.Usize 3#usize) 5#usize)
  (a1 : Array Std.Usize 5#usize) (l : moulin_mpc.layout.Layout)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => gates.Gates.masks_loop.body i i1 i2 a a1 l iter1
      out1)
    (iter, out)

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::masks]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.masks
  (self : gates.Gates) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.place.coins
  gates.Gates.masks_loop { start := 0#usize, «end» := self.place.coins }
    self.place.coins self.place.chain self.place.index self.place.shape
    self.place.first self.place.layout out

/-- [glaze_joined::gates::kept]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.kept_loop0.body
  (program : moulin_mpc.program.Program) (e : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let w ← moulin_mpc.program.Program.at program e k
    let f ← moulin_mpc.program.Program.share program w
    let i ← moulin_core.field.Fp.value f
    let f1 ← glaze_proof.field.Fp.new i
    let v1 ← alloc.vec.Vec.push v f1
    ok (cont (iter1, v1))

/-- [glaze_joined::gates::kept]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.kept_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (e : moulin_mpc.program.Wires)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => gates.kept_loop0.body program e iter1 v1)
    (iter, v)

/-- [glaze_joined::gates::kept]: loop body 2:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.kept_loop1_loop0.body
  (program : moulin_mpc.program.Program) (masks : Slice Std.Usize)
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (mu : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mu)
  | some j =>
    let i ← 4#usize * g
    let i1 ← i + j
    let i2 ← Slice.index_usize masks i1
    let w ← moulin_mpc.program.Wire.slot i2
    let f ← moulin_mpc.program.Program.share program w
    let i3 ← moulin_core.field.Fp.value f
    let f1 ← glaze_proof.field.Fp.new i3
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let a ← Array.update mu j f2
    ok (cont (iter1, a))

/-- [glaze_joined::gates::kept]: loop 2:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.kept_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (masks : Slice Std.Usize)
  (g : Std.Usize) (mu : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, mu1) => gates.kept_loop1_loop0.body program masks g iter1 mu1)
    (iter, mu)

/-- [glaze_joined::gates::kept]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.kept_loop1.body
  (program : moulin_mpc.program.Program) (masks : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some g =>
    let mu := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
    let mu1 ←
      gates.kept_loop1_loop0 { start := 0#usize, «end» := 4#usize } program
        masks g mu
    let v1 ← alloc.vec.Vec.push v mu1
    ok (cont (iter1, v1))

/-- [glaze_joined::gates::kept]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.kept_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (masks : Slice Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, v1) => gates.kept_loop1.body program masks iter1 v1)
    (iter, v)

/-- [glaze_joined::gates::kept]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.kept
  (program : moulin_mpc.program.Program) (e : moulin_mpc.program.Wires)
  (masks : Slice Std.Usize) :
  Result listing.Shares
  := do
  let coins := Slice.len masks
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp coins
  let i ← coins / 4#usize
  let v1 := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) i
  let v2 ← gates.kept_loop0 { start := 0#usize, «end» := coins } program e v
  let i1 ← coins / 4#usize
  let v3 ← gates.kept_loop1 { start := 0#usize, «end» := i1 } program masks v1
  ok { e := v2, mu := v3 }

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::keep]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.keep
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result listing.Shares
  := do
  let v ← gates.Gates.masks self
  let s := alloc.vec.Vec.deref v
  gates.kept program self.e s

/-- [glaze_joined::gates::linked]: loop body 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.linked_loop0.body
  (e : moulin_mpc.program.Wires) (quartets : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (by_place : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, by_place))
  | some p =>
    let (w, program1) ←
      moulin_mpc.program.Program.stride program e p 4#usize quartets
    let by_place1 ← alloc.vec.Vec.push by_place w
    ok (cont (iter1, program1, by_place1))

/-- [glaze_joined::gates::linked]: loop 0:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.linked_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (e : moulin_mpc.program.Wires)
  (quartets : Std.Usize) (by_place : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, by_place1) => gates.linked_loop0.body e quartets
      iter1 program1 by_place1)
    (iter, program, by_place)

/-- [glaze_joined::gates::linked]: loop body 2:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.linked_loop1_loop0.body
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (by_place : alloc.vec.Vec moulin_mpc.program.Wires) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some p =>
    let a ← Array.index_usize lambda p
    let f ← Array.index_usize a j
    let i ← glaze_proof.field.Fp.to_u64 f
    let i1 ← lift (UScalar.hcast .I64 i)
    let f1 ← moulin_core.field.Fp.from_i64 i1
    let factor ← moulin_mpc.program.Factor.number f1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) by_place p
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := w, factor } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [glaze_joined::gates::linked]: loop 2:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.linked_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (by_place : alloc.vec.Vec moulin_mpc.program.Wires) (j : Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => gates.linked_loop1_loop0.body lambda by_place j
      iter1 inputs1)
    (iter, inputs)

/-- [glaze_joined::gates::linked]: loop body 3:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.linked_loop1_loop1.body
  (places : Slice Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some g =>
    let i ← 4#usize * g
    let i1 ← i + j
    let i2 ← Slice.index_usize places i1
    let w ← moulin_mpc.program.Wire.slot i2
    let masks1 ← alloc.vec.Vec.push masks w
    ok (cont (iter1, masks1))

/-- [glaze_joined::gates::linked]: loop 3:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.linked_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (places : Slice Std.Usize)
  (j : Std.Usize) (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, masks1) => gates.linked_loop1_loop1.body places j iter1
      masks1)
    (iter, masks)

/-- [glaze_joined::gates::linked]: loop body 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.gates.linked_loop1.body
  (places : Slice Std.Usize)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (quartets : Std.Usize) (by_place : alloc.vec.Vec moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (masked : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, masked))
  | some j =>
    let inputs := alloc.vec.Vec.with_capacity moulin_mpc.program.Input 4#usize
    let masks := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire quartets
    let inputs1 ←
      gates.linked_loop1_loop0 { start := 0#usize, «end» := 4#usize } lambda
        by_place j inputs
    let masks1 ←
      gates.linked_loop1_loop1 { start := 0#usize, «end» := quartets } places j
        masks
    let s := alloc.vec.Vec.deref inputs1
    let (sum, program1) ← moulin_mpc.program.Program.lanes program s
    let s1 := alloc.vec.Vec.deref masks1
    let (masks2, program2) ← moulin_mpc.program.Program.list program1 s1
    let (w, program3) ←
      moulin_mpc.program.Program.less_masks program2 sum masks2
    let masked1 ← alloc.vec.Vec.push masked w
    ok (cont (iter1, program3, masked1))

/-- [glaze_joined::gates::linked]: loop 1:
    Source: 'glaze/joined/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_joined.gates.linked_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (places : Slice Std.Usize)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (quartets : Std.Usize) (by_place : alloc.vec.Vec moulin_mpc.program.Wires)
  (masked : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, masked1) => gates.linked_loop1.body places lambda
      quartets by_place iter1 program1 masked1)
    (iter, program, masked)

/-- [glaze_joined::gates::linked]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.linked
  (program : moulin_mpc.program.Program) (e : moulin_mpc.program.Wires)
  (places : Slice Std.Usize)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result moulin_mpc.program.Program
  := do
  let i := Slice.len places
  let quartets ← i / 4#usize
  let by_place := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires 4#usize
  let masked := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires 4#usize
  let (program1, by_place1) ←
    gates.linked_loop0 { start := 0#usize, «end» := 4#usize } program e
      quartets by_place
  let (program2, masked1) ←
    gates.linked_loop1 { start := 0#usize, «end» := 4#usize } program1 places
      lambda quartets by_place1 masked
  let s := alloc.vec.Vec.deref masked1
  let (_, program3) ← moulin_mpc.program.Program.open_zipped program2 s
  ok program3

/-- [glaze_joined::gates::{glaze_joined::gates::Gates}::links]:
    Source: 'glaze/joined/src/gates.rs' -/
def _root_.glaze_joined.gates.Gates.links
  (self : gates.Gates) (program : moulin_mpc.program.Program)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result moulin_mpc.program.Program
  := do
  let v ← gates.Gates.masks self
  let s := alloc.vec.Vec.deref v
  gates.linked program self.e s lambda

end glaze_joined
