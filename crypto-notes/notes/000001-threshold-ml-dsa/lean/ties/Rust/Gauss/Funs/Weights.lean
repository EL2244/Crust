-- Written by code/translate.sh from the crate gauss. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gauss.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gauss

variable [X : Ext]

/-- [gauss::weights::total]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.total_loop.body
  (p : Slice ext.Big) (iter : core.ops.range.Range Std.Usize) (sum : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ext.Big) ext.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some g =>
    let b ← Slice.index_usize p g
    let sum1 ← ext.add sum b
    ok (cont (iter1, sum1))

/-- [gauss::weights::total]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.total_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice ext.Big) (sum : ext.Big) :
  Result ext.Big
  := do
  loop
    (fun (iter1, sum1) => weights.total_loop.body p iter1 sum1)
    (iter, sum)

/-- [gauss::weights::total]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.total (p : Slice ext.Big) : Result ext.Big := do
  let sum ← ext.big 0#u64
  let i := Slice.len p
  weights.total_loop { start := 0#usize, «end» := i } p sum

/-- [gauss::weights::inside]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.inside
  (num : Std.U64) (den : Std.U64) (j : Std.Usize) (g : Std.U64) :
  Result Bool
  := do
  let i ← lift (core.convert.num.FromU128U64.from g)
  let i1 ← lift (core.convert.num.FromU128U64.from g)
  let i2 ← i * i1
  let i3 ← 2#usize * j
  let i4 ← 1#u128 <<< i3
  let i5 ← i2 * i4
  let i6 ← lift (core.convert.num.FromU128U64.from den)
  let i7 ← i5 * i6
  let i8 ← lift (core.convert.num.FromU128U64.from num)
  let i9 ← 144#u128 * i8
  ok (i7 <= i9)

/-- [gauss::weights::F]
    Source: 'common/gauss/src/weights.rs' -/
@[global_simps, irreducible] def _root_.gauss.weights.F : Std.Usize := 256#usize

/-- [gauss::weights::product]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.product (a : ext.Big) (b : ext.Big) : Result ext.Big := do
  let b1 ← ext.mul a b
  ext.shr b1 weights.F

/-- [gauss::weights::term]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.term
  (s : ext.Big) (d : Slice ext.Big) (n : Std.U64) (h : ext.Big) :
  Result ext.Big
  := do
  let i ← n / 2#u64
  let i1 ← i + 1#u64
  let k ← lift (UScalar.cast .Usize i1)
  let i2 ← n % 4#u64
  if i2 = 1#u64
  then let b ← Slice.index_usize d k
       let b1 ← weights.product b h
       ext.sub s b1
  else
    let i3 ← n % 4#u64
    if i3 = 3#u64
    then
      let b ← Slice.index_usize d k
      let b1 ← weights.product b h
      ext.add s b1
    else ok s

/-- [gauss::weights::unit]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.unit : Result ext.Big := do
  let b ← ext.big 1#u64
  ext.shl b weights.F

/-- [gauss::weights::hermite]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.hermite_loop.body
  (w : ext.Big) (d : Slice ext.Big) (g : Std.U64)
  (iter : core.ops.range.Range Std.U64) (h0 : ext.Big) (h1 : ext.Big)
  (s : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × ext.Big × ext.Big ×
    ext.Big) ext.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done s)
  | some n =>
    let b ← ext.big g
    let b1 ← ext.mul b h1
    let b2 ← ext.big n
    let b3 ← ext.mul b2 h0
    let b4 ← ext.sub b1 b3
    let h2 ← weights.product b4 w
    let s1 ← weights.term s d n h2
    ok (cont (iter1, h1, h2, s1))

/-- [gauss::weights::hermite]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.hermite_loop
  (iter : core.ops.range.Range Std.U64) (w : ext.Big) (d : Slice ext.Big)
  (g : Std.U64) (h0 : ext.Big) (h1 : ext.Big) (s : ext.Big) :
  Result ext.Big
  := do
  loop
    (fun (iter1, h01, h11, s1) => weights.hermite_loop.body w d g iter1 h01 h11
      s1)
    (iter, h0, h1, s)

/-- [gauss::weights::hermite]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.hermite
  (w : ext.Big) (d : Slice ext.Big) (g : Std.U64) : Result ext.Big := do
  let h0 ← weights.unit
  let b ← ext.big g
  let h1 ← ext.mul b w
  let s ← weights.unit
  weights.hermite_loop { start := 1#u64, «end» := 20#u64 } w d g h0 h1 s

/-- [gauss::weights::div_floor]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.div_floor (a : ext.Big) (b : ext.Big) : Result ext.Big := do
  let b1 ← ext.remainder a b
  let i ← ext.sign b1
  let i1 ← ext.sign b
  let i2 ← -. i1
  let b2 ← ext.quotient a b
  let i3 ← lift (core.convert.num.FromU64Bool.from (i = i2))
  let b3 ← ext.big i3
  ext.sub b2 b3

/-- [gauss::weights::decay]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.decay_loop.body
  (w : ext.Big) (iter : core.ops.range.Range Std.U64) (q : ext.Big)
  (t : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × ext.Big × ext.Big)
    ext.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done q)
  | some i =>
    let b ← ext.big 0#u64
    let b1 ← weights.product t w
    let b2 ← ext.sub b b1
    let i1 ← 2#u64 * i
    let b3 ← ext.big i1
    let t1 ← weights.div_floor b2 b3
    let q1 ← ext.add q t1
    ok (cont (iter1, q1, t1))

/-- [gauss::weights::decay]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.decay_loop
  (iter : core.ops.range.Range Std.U64) (w : ext.Big) (q : ext.Big)
  (t : ext.Big) :
  Result ext.Big
  := do
  loop
    (fun (iter1, q1, t1) => weights.decay_loop.body w iter1 q1 t1)
    (iter, q, t)

/-- [gauss::weights::decay]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.decay (w : ext.Big) : Result ext.Big := do
  let q ← weights.unit
  let t ← weights.unit
  weights.decay_loop { start := 1#u64, «end» := 81#u64 } w q t

/-- [gauss::weights::masses]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.masses_loop.body
  (num : Std.U64) (den : Std.U64) (j : Std.Usize) (w : ext.Big)
  (d : Slice ext.Big) (b : ext.Big) (iter : core.ops.range.Range Std.U64)
  (e : ext.Big) (a : ext.Big) (p : alloc.vec.Vec ext.Big) (live : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × ext.Big × ext.Big ×
    (alloc.vec.Vec ext.Big) × Bool) (alloc.vec.Vec ext.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done p)
  | some g =>
    let live1 ← if live
                then weights.inside num den j g
                else ok false
    if live1
    then
      let b1 ← weights.hermite w d g
      let b2 ← weights.product e b1
      let i ← lift (core.convert.num.FromU64Bool.from (g = 0#u64))
      let i1 ← 2#u64 - i
      let b3 ← ext.big i1
      let b4 ← ext.mul b2 b3
      let p1 ← alloc.vec.Vec.push p b4
      let e1 ← weights.product e a
      let a1 ← weights.product a b
      ok (cont (iter1, e1, a1, p1, true))
    else
      let b1 ← ext.big 0#u64
      let p1 ← alloc.vec.Vec.push p b1
      ok (cont (iter1, e, a, p1, false))

/-- [gauss::weights::masses]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.masses_loop
  (iter : core.ops.range.Range Std.U64) (num : Std.U64) (den : Std.U64)
  (j : Std.Usize) (w : ext.Big) (d : Slice ext.Big) (e : ext.Big) (a : ext.Big)
  (b : ext.Big) (p : alloc.vec.Vec ext.Big) (live : Bool) :
  Result (alloc.vec.Vec ext.Big)
  := do
  loop
    (fun (iter1, e1, a1, p1, live1) => weights.masses_loop.body num den j w d b
      iter1 e1 a1 p1 live1)
    (iter, e, a, p, live)

/-- [gauss::weights::masses]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.masses
  (num : Std.U64) (den : Std.U64) (j : Std.Usize) (w : ext.Big)
  (d : Slice ext.Big) :
  Result (alloc.vec.Vec ext.Big)
  := do
  let q ← weights.decay w
  let e ← weights.unit
  let a ← ext.copy q
  let b ← weights.product q q
  weights.masses_loop { start := 0#u64, «end» := 256#u64 } num den j w d e a b
    (alloc.vec.Vec.new ext.Big) true

/-- [gauss::weights::convolve]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.convolve_loop.body
  (c : Slice ext.Big) (d : Slice ext.Big) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ext.Big) ext.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← lift (UScalar.cast .U64 r)
    let b ← ext.big i
    let b1 ← Slice.index_usize c r
    let i1 ← n - r
    let b2 ← Slice.index_usize d i1
    let b3 ← weights.product b1 b2
    let b4 ← ext.mul b b3
    let sum1 ← ext.add sum b4
    ok (cont (iter1, sum1))

/-- [gauss::weights::convolve]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.convolve_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice ext.Big)
  (d : Slice ext.Big) (n : Std.Usize) (sum : ext.Big) :
  Result ext.Big
  := do
  loop
    (fun (iter1, sum1) => weights.convolve_loop.body c d n iter1 sum1)
    (iter, sum)

/-- [gauss::weights::convolve]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.convolve
  (c : Slice ext.Big) (d : Slice ext.Big) (n : Std.Usize) :
  Result ext.Big
  := do
  let sum ← ext.big 0#u64
  let i ← n + 1#usize
  weights.convolve_loop { start := 2#usize, «end» := i } c d n sum

/-- [gauss::weights::series]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.series_loop.body
  (c : Slice ext.Big) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.vec.Vec ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ext.Big)) (alloc.vec.Vec ext.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some n =>
    let s := alloc.vec.Vec.deref d
    let b ← weights.convolve c s n
    let i ← lift (UScalar.cast .U64 n)
    let b1 ← ext.big i
    let next ← weights.div_floor b b1
    let d1 ← alloc.vec.Vec.push d next
    ok (cont (iter1, d1))

/-- [gauss::weights::series]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.series_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice ext.Big)
  (d : alloc.vec.Vec ext.Big) :
  Result (alloc.vec.Vec ext.Big)
  := do
  loop
    (fun (iter1, d1) => weights.series_loop.body c iter1 d1)
    (iter, d)

/-- [gauss::weights::series]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.series (c : Slice ext.Big) : Result (alloc.vec.Vec ext.Big) := do
  let b ← weights.unit
  let d ← alloc.vec.Vec.push (alloc.vec.Vec.new ext.Big) b
  let b1 ← ext.big 0#u64
  let d1 ← alloc.vec.Vec.push d b1
  weights.series_loop { start := 2#usize, «end» := 11#usize } c d1

/-- [gauss::weights::pow4]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.pow4 (e : Std.Usize) : Result ext.Big := do
  let b ← ext.big 1#u64
  let i ← 2#usize * e
  ext.shl b i

/-- [gauss::weights::moment]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.moment_loop.body
  (m : Slice Std.U8) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ext.Big) ext.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize m l
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let b ← ext.big i1
    let i2 ← r * l
    let b1 ← weights.pow4 i2
    let b2 ← ext.mul b b1
    let sum1 ← ext.add sum b2
    ok (cont (iter1, sum1))

/-- [gauss::weights::moment]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.moment_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U8) (r : Std.Usize)
  (sum : ext.Big) :
  Result ext.Big
  := do
  loop
    (fun (iter1, sum1) => weights.moment_loop.body m r iter1 sum1)
    (iter, sum)

/-- [gauss::weights::moment]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.moment (m : Slice Std.U8) (r : Std.Usize) : Result ext.Big := do
  let sum ← ext.big 0#u64
  let i := Slice.len m
  weights.moment_loop { start := 0#usize, «end» := i } m r sum

/-- [gauss::weights::TAN]
    Source: 'common/gauss/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.gauss.weights.TAN : Array Std.U64 10#usize :=
  Array.make 10#usize [
    1#u64, 2#u64, 16#u64, 272#u64, 7936#u64, 353792#u64, 22368256#u64,
    1903757312#u64, 209865342976#u64, 29088885112832#u64
    ]

/-- [gauss::weights::cumulants]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.cumulants_loop.body
  (m : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec ext.Big) (fact : ext.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ext.Big) × ext.Big) (alloc.vec.Vec ext.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some r =>
    let i ← 2#usize * r
    let i1 ← i - 1#usize
    let i2 ← lift (UScalar.cast .U64 i1)
    let b ← ext.big i2
    let i3 ← 2#usize * r
    let i4 ← lift (UScalar.cast .U64 i3)
    let b1 ← ext.big i4
    let b2 ← ext.mul b b1
    let fact1 ← ext.mul fact b2
    let b3 ← weights.unit
    let i5 ← r - 1#usize
    let i6 ← Array.index_usize weights.TAN i5
    let b4 ← ext.big i6
    let b5 ← ext.mul b3 b4
    let b6 ← weights.moment m r
    let above ← ext.mul b5 b6
    let i7 := Slice.len m
    let i8 ← i7 + 1#usize
    let i9 ← r * i8
    let b7 ← weights.pow4 i9
    let b8 ← ext.mul fact1 b7
    let b9 ← weights.div_floor above b8
    let c1 ← alloc.vec.Vec.push c b9
    ok (cont (iter1, c1, fact1))

/-- [gauss::weights::cumulants]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.cumulants_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U8)
  (c : alloc.vec.Vec ext.Big) (fact : ext.Big) :
  Result (alloc.vec.Vec ext.Big)
  := do
  loop
    (fun (iter1, c1, fact1) => weights.cumulants_loop.body m iter1 c1 fact1)
    (iter, c, fact)

/-- [gauss::weights::cumulants]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.cumulants (m : Slice Std.U8) : Result (alloc.vec.Vec ext.Big) := do
  let fact ← ext.big 1#u64
  let b ← ext.big 0#u64
  let c ← alloc.vec.Vec.push (alloc.vec.Vec.new ext.Big) b
  weights.cumulants_loop { start := 1#usize, «end» := 11#usize } m c fact

/-- [gauss::weights::inverse]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.inverse
  (num : Std.U64) (den : Std.U64) (m : Slice Std.U8) : Result ext.Big := do
  let b ← weights.unit
  let b1 ← ext.big den
  let b2 ← ext.mul b b1
  let i := Slice.len m
  let i1 ← i + 1#usize
  let b3 ← weights.pow4 i1
  let above ← ext.mul b2 b3
  let b4 ← ext.big 4#u64
  let b5 ← ext.big num
  let b6 ← ext.mul b4 b5
  let b7 ← ext.big den
  let b8 ← weights.moment m 1#usize
  let b9 ← ext.mul b7 b8
  let b10 ← ext.sub b6 b9
  weights.div_floor above b10

/-- [gauss::weights::WB]
    Source: 'common/gauss/src/weights.rs' -/
@[global_simps, irreducible] def _root_.gauss.weights.WB : Std.Usize := 104#usize

/-- [gauss::weights::weights]: loop body 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop_body]
def _root_.gauss.weights.weights_loop.body
  (p : alloc.vec.Vec ext.Big) (sum : ext.Big)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U128 256#usize)
  (rest : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    256#usize) × Std.U128) ((Array Std.U128 256#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rest))
  | some g =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ext.Big) p g
    let b1 ← ext.shl b weights.WB
    let b2 ← weights.div_floor b1 sum
    let i ← ext.word b2
    let out1 ← Array.update out g i
    let i1 ← Array.index_usize out1 g
    let rest1 ← rest + i1
    ok (cont (iter1, out1, rest1))

/-- [gauss::weights::weights]: loop 0:
    Source: 'common/gauss/src/weights.rs' -/
@[rust_loop]
def _root_.gauss.weights.weights_loop
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec ext.Big)
  (sum : ext.Big) (out : Array Std.U128 256#usize) (rest : Std.U128) :
  Result ((Array Std.U128 256#usize) × Std.U128)
  := do
  loop
    (fun (iter1, out1, rest1) => weights.weights_loop.body p sum iter1 out1
      rest1)
    (iter, out, rest)

/-- [gauss::weights::weights]:
    Source: 'common/gauss/src/weights.rs' -/
def _root_.gauss.weights.weights
  (num : Std.U64) (den : Std.U64) (m : Slice Std.U8) :
  Result (Array Std.U128 256#usize)
  := do
  let i := Slice.len m
  let b ← weights.inverse num den m
  let v ← weights.cumulants m
  let s := alloc.vec.Vec.deref v
  let v1 ← weights.series s
  let s1 := alloc.vec.Vec.deref v1
  let p ← weights.masses num den i b s1
  let s2 := alloc.vec.Vec.deref p
  let sum ← weights.total s2
  let out := Array.repeat 256#usize 0#u128
  let (out1, rest) ←
    weights.weights_loop { start := 1#usize, «end» := 256#usize } p sum out
      0#u128
  let i1 ← 1#u128 <<< weights.WB
  let i2 ← i1 - rest
  Array.update out1 0#usize i2

end gauss
