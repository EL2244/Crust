-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::decode::trim]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.trim_loop.body
  (p : alloc.vec.Vec Std.U32) :
  Result (ControlFlow (alloc.vec.Vec Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let b ← alloc.vec.Vec.is_empty Global p
  if b
  then ok (done p)
  else
    let i := alloc.vec.Vec.len p
    let i1 ← i - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p i1
    if i2 = 0#u32
    then let (_, p1) ← alloc.vec.Vec.pop Global p
         ok (cont p1)
    else ok (done p)

/-- [freshet::decode::trim]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.trim_loop
  (p : alloc.vec.Vec Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  loop
    (fun p1 => decode.trim_loop.body p1)
    p

/-- [freshet::decode::trim]:
    Source: 'freshet/src/decode.rs' -/
@[reducible]
def _root_.freshet.decode.trim
  (p : alloc.vec.Vec Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  decode.trim_loop p

/-- [freshet::decode::evaluate]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.evaluate_loop.body
  (p : Slice Std.U32) (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (y : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let i ← mldsa.ring.mul y x
    let i1 := Slice.len p
    let i2 ← i1 - 1#usize
    let i3 ← i2 - k
    let i4 ← Slice.index_usize p i3
    let y1 ← mldsa.ring.add i i4
    ok (cont (iter1, y1))

/-- [freshet::decode::evaluate]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U32) (x : Std.U32)
  (y : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, y1) => decode.evaluate_loop.body p x iter1 y1)
    (iter, y)

/-- [freshet::decode::evaluate]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.evaluate (p : Slice Std.U32) (x : Std.U32) : Result Std.U32 := do
  let i := Slice.len p
  decode.evaluate_loop { start := 0#usize, «end» := i } p x 0#u32

/-- [freshet::decode::step]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.step_loop.body
  (x : Std.U32) (p : alloc.vec.Vec Std.U32) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.Usize) (alloc.vec.Vec
    Std.U32))
  := do
  if k > 0#usize
  then
    let i ← k - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p k
    let i3 ← mldsa.ring.mul x i2
    let i4 ← mldsa.ring.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p
        k
    let k1 ← k - 1#usize
    let p1 := index_mut_back i4
    ok (cont (p1, k1))
  else ok (done p)

/-- [freshet::decode::step]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.step_loop
  (p : alloc.vec.Vec Std.U32) (x : Std.U32) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (p1, k1) => decode.step_loop.body x p1 k1)
    (p, k)

/-- [freshet::decode::step]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.step
  (p : alloc.vec.Vec Std.U32) (x : Std.U32) (c : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let p1 ← alloc.vec.Vec.push p 0#u32
  let i := alloc.vec.Vec.len p1
  let k ← i - 1#usize
  let p2 ← decode.step_loop p1 x k
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p2
      0#usize
  let i2 ← mldsa.ring.mul x i1
  let i3 ← mldsa.ring.sub c i2
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p2
      0#usize
  ok (index_mut_back i3)

/-- [freshet::decode::differences]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.differences_loop.body
  (setting1 : setting.Setting) (x : Slice Std.U32) (level : Std.Usize)
  (d : Slice Std.U32) (k : Std.Usize) :
  Result (ControlFlow ((Slice Std.U32) × Std.Usize) (Slice Std.U32))
  := do
  if k >= level
  then
    let i ← Slice.index_usize d k
    let i1 ← k - 1#usize
    let i2 ← Slice.index_usize d i1
    let i3 ← mldsa.ring.sub i i2
    let i4 ← Slice.index_usize x k
    let i5 ← k - level
    let i6 ← Slice.index_usize x i5
    let i7 ← setting.Setting.inverse_gap setting1 i4 i6
    let i8 ← mldsa.ring.mul i3 i7
    let s ← Slice.update d k i8
    let k1 ← k - 1#usize
    ok (cont (s, k1))
  else ok (done d)

/-- [freshet::decode::differences]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.differences_loop
  (setting1 : setting.Setting) (x : Slice Std.U32) (d : Slice Std.U32)
  (level : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (d1, k1) => decode.differences_loop.body setting1 x level d1 k1)
    (d, k)

/-- [freshet::decode::differences]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.differences
  (setting1 : setting.Setting) (x : Slice Std.U32) (d : Slice Std.U32)
  (level : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  let k ← i - 1#usize
  decode.differences_loop setting1 x d level k

/-- [freshet::decode::interpolate]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.interpolate_loop0.body
  (setting1 : setting.Setting) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (d : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some level =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut d)
    let s1 ← decode.differences setting1 x s level
    let d1 := deref_mut_back s1
    ok (cont (iter1, d1))

/-- [freshet::decode::interpolate]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.interpolate_loop0
  (iter : core.ops.range.Range Std.Usize) (setting1 : setting.Setting)
  (x : Slice Std.U32) (d : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, d1) => decode.interpolate_loop0.body setting1 x iter1 d1)
    (iter, d)

/-- [freshet::decode::interpolate]: loop body 1:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.interpolate_loop1.body
  (x : Slice Std.U32) (d : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let i := Slice.len x
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let i3 ← Slice.index_usize x i2
    let i4 := Slice.len x
    let i5 ← i4 - 1#usize
    let i6 ← i5 - k
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) d i6
    let p1 ← decode.step p i3 i7
    ok (cont (iter1, p1))

/-- [freshet::decode::interpolate]: loop 1:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.interpolate_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (d : alloc.vec.Vec Std.U32) (p : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, p1) => decode.interpolate_loop1.body x d iter1 p1)
    (iter, p)

/-- [freshet::decode::interpolate]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.interpolate
  (setting1 : setting.Setting) (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let d ← alloc.slice.Slice.to_vec core.clone.CloneU32 y
  let i := Slice.len x
  let d1 ←
    decode.interpolate_loop0 { start := 1#usize, «end» := i } setting1 x d
  let i1 := Slice.len x
  let p ←
    decode.interpolate_loop1 { start := 0#usize, «end» := i1 } x d1
      (alloc.vec.Vec.new Std.U32)
  decode.trim p

/-- [freshet::decode::vanishing]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.vanishing_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (p : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let i ← Slice.index_usize x k
    let p1 ← decode.step p i 0#u32
    ok (cont (iter1, p1))

/-- [freshet::decode::vanishing]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.vanishing_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (p : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, p1) => decode.vanishing_loop.body x iter1 p1)
    (iter, p)

/-- [freshet::decode::vanishing]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.vanishing (x : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let p ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 1#u32
  let i := Slice.len x
  decode.vanishing_loop { start := 0#usize, «end» := i } x p

/-- [freshet::decode::take]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.take_loop.body
  (b : Slice Std.U32) (c : Std.U32) (shift : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← k + shift
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b k
    let i3 ← mldsa.ring.mul c i2
    let i4 ← mldsa.ring.sub i1 i3
    let i5 ← k + shift
    let s ← Slice.update a i5 i4
    ok (cont (iter1, s))

/-- [freshet::decode::take]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.take_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (c : Std.U32) (shift : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => decode.take_loop.body b c shift iter1 a1)
    (iter, a)

/-- [freshet::decode::take]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.take
  (a : Slice Std.U32) (b : Slice Std.U32) (c : Std.U32) (shift : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len b
  decode.take_loop { start := 0#usize, «end» := i } a b c shift

/-- [freshet::decode::divide]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.divide_loop.body
  (b : Slice Std.U32) (lead : Std.U32) (a : alloc.vec.Vec Std.U32)
  (quotient : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
    ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let i := alloc.vec.Vec.len a
  let i1 := Slice.len b
  if i >= i1
  then
    let i2 := alloc.vec.Vec.len a
    let i3 := Slice.len b
    let shift ← i2 - i3
    let i4 := alloc.vec.Vec.len a
    let i5 ← i4 - 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) a i5
    let i7 ← mldsa.ring.mul i6 lead
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        quotient shift
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let quotient1 := index_mut_back i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        quotient1 shift
    let s1 ← decode.take s b i8 shift
    let a1 := deref_mut_back s1
    let a2 ← decode.trim a1
    ok (cont (a2, quotient1))
  else ok (done (quotient, a))

/-- [freshet::decode::divide]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.divide_loop
  (a : alloc.vec.Vec Std.U32) (b : Slice Std.U32) (lead : Std.U32)
  (quotient : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (a1, quotient1) => decode.divide_loop.body b lead a1 quotient1)
    (a, quotient)

/-- [freshet::decode::divide]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.divide
  (a : alloc.vec.Vec Std.U32) (b : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len b
  let i1 ← i - 1#usize
  let i2 ← Slice.index_usize b i1
  let lead ← range_keys.share.inverse i2
  let i3 := alloc.vec.Vec.len a
  let i4 ← i3 + 1#usize
  let i5 := Slice.len b
  let i6 ← lift (core.num.Usize.saturating_sub i4 i5)
  let quotient ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i6
  decode.divide_loop a b lead quotient

/-- [freshet::decode::less_product]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.less_product_loop0.body
  (q : Slice Std.U32) (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow (alloc.vec.Vec Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len out
  let i1 := Slice.len q
  let i2 := Slice.len b
  let i3 ← i1 + i2
  if i < i3
  then let out1 ← alloc.vec.Vec.push out 0#u32
       ok (cont out1)
  else ok (done out)

/-- [freshet::decode::less_product]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.less_product_loop0
  (q : Slice Std.U32) (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun out1 => decode.less_product_loop0.body q b out1)
    out

/-- [freshet::decode::less_product]: loop body 1:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.less_product_loop1.body
  (q : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← Slice.index_usize q k
    let s1 ← decode.take s b i k
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [freshet::decode::less_product]: loop 1:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.less_product_loop1
  (iter : core.ops.range.Range Std.Usize) (q : Slice Std.U32)
  (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => decode.less_product_loop1.body q b iter1 out1)
    (iter, out)

/-- [freshet::decode::less_product]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.less_product
  (a : Slice Std.U32) (q : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 a
  let out1 ← decode.less_product_loop0 q b out
  let i := Slice.len q
  let out2 ←
    decode.less_product_loop1 { start := 0#usize, «end» := i } q b out1
  decode.trim out2

/-- [freshet::decode::nearest]: loop body 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop_body]
def _root_.freshet.decode.nearest_loop.body
  (x : Slice Std.U32) (degree : Std.Usize) (high : alloc.vec.Vec Std.U32)
  (low : alloc.vec.Vec Std.U32) (earlier : alloc.vec.Vec Std.U32)
  (factor : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec Std.U32)))
  := do
  let i := alloc.vec.Vec.len low
  let i1 ← 2#usize * i
  let i2 := Slice.len x
  let i3 ← i2 + degree
  let i4 ← i3 + 2#usize
  if i1 > i4
  then
    let s := alloc.vec.Vec.deref low
    let (quotient, high1) ← decode.divide high s
    let s1 := alloc.vec.Vec.deref earlier
    let s2 := alloc.vec.Vec.deref quotient
    let s3 := alloc.vec.Vec.deref factor
    let next ← decode.less_product s1 s2 s3
    ok (cont (low, high1, factor, next))
  else ok (done (low, factor))

/-- [freshet::decode::nearest]: loop 0:
    Source: 'freshet/src/decode.rs' -/
@[rust_loop]
def _root_.freshet.decode.nearest_loop
  (x : Slice Std.U32) (degree : Std.Usize) (high : alloc.vec.Vec Std.U32)
  (low : alloc.vec.Vec Std.U32) (earlier : alloc.vec.Vec Std.U32)
  (factor : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (high1, low1, earlier1, factor1) => decode.nearest_loop.body x degree
      high1 low1 earlier1 factor1)
    (high, low, earlier, factor)

/-- [freshet::decode::nearest]:
    Source: 'freshet/src/decode.rs' -/
def _root_.freshet.decode.nearest
  (setting1 : setting.Setting) (x : Slice Std.U32) (y : Slice Std.U32)
  (degree : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let high ← decode.vanishing x
  let low ← decode.interpolate setting1 x y
  let factor ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 1#u32
  let (low1, factor1) ←
    decode.nearest_loop x degree high low (alloc.vec.Vec.new Std.U32) factor
  let s := alloc.vec.Vec.deref factor1
  let (found, low2) ← decode.divide low1 s
  let b ← alloc.vec.Vec.is_empty Global low2
  if b
  then
    let i := alloc.vec.Vec.len found
    let i1 ← degree + 1#usize
    if i <= i1
    then ok (some found)
    else ok none
  else ok none

end freshet
