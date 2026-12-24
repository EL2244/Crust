-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Std.Extra.VecRemove
import Rust.Yedoma.Funs.Gates
import Rust.Yedoma.Funs.Profile
import Rust.Yedoma.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::lines::GAP]
    Source: 'yedoma/src/lines.rs' -/
@[global_simps, irreducible] def _root_.yedoma.lines.GAP : Std.U32 := 8191#u32

/-- [yedoma::lines::once]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.once (x : Std.U32) (modulus : Std.U32) : Result Std.U32 := do
  let y ← lift (core.num.U32.wrapping_sub x modulus)
  let i ← y >>> 31#i32
  let i1 ← core.num.U32.wrapping_neg i
  let i2 ← lift (modulus &&& i1)
  ok (core.num.U32.wrapping_add y i2)

/-- [yedoma::lines::add_turned]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.add_turned_loop.body
  (x : Slice Std.U32) («by» : Std.Usize) (minus : Bool) (modulus : Std.U32)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some l =>
    let i ← if l < «by»
            then do
                 let i1 ← l + n
                 i1 - «by»
            else l - «by»
    let other ← Slice.index_usize x i
    let term ←
      if minus
      then ok (core.num.U32.wrapping_sub modulus other)
      else ok other
    let i1 ← Slice.index_usize «to» l
    let i2 ← lift (core.num.U32.wrapping_add i1 term)
    let i3 ← lines.once i2 modulus
    let s ← Slice.update «to» l i3
    ok (cont (iter1, s))

/-- [yedoma::lines::add_turned]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.add_turned_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32)
  (x : Slice Std.U32) («by» : Std.Usize) (minus : Bool) (modulus : Std.U32)
  (n : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => lines.add_turned_loop.body x «by» minus modulus n
      iter1 to1)
    (iter, «to»)

/-- [yedoma::lines::add_turned]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.add_turned
  («to» : Slice Std.U32) (x : Slice Std.U32) («by» : Std.Usize) (minus : Bool)
  (modulus : Std.U32) :
  Result (Slice Std.U32)
  := do
  let n := Slice.len «to»
  lines.add_turned_loop { start := 0#usize, «end» := n } «to» x «by» minus
    modulus n

/-- [yedoma::lines::circulated]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.circulated_loop.body
  (a : Array (Std.Usize × Bool) 3#usize) (modulus : Std.U32)
  (groups : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (u : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) u
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let before ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) u
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) before
    let s2 := alloc.vec.Vec.deref v3
    let (i1, _) ← Array.index_usize a i
    let i2 ← i1 * groups
    let (_, b) ← Array.index_usize a i
    let s3 ← lines.add_turned s1 s2 i2 b modulus
    let v4 := deref_mut_back1 s3
    let u1 := deref_mut_back v4
    ok (cont (iter1, u1))

/-- [yedoma::lines::circulated]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.circulated_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Std.Usize × Bool) 3#usize) (modulus : Std.U32)
  (u : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (groups : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, u1) => lines.circulated_loop.body a modulus groups iter1 u1)
    (iter, u)

/-- [yedoma::lines::circulated]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.circulated
  (code : profile.Circulant)
  (words : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (modulus : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let z ← Slice.index_usize words 0#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let z1 ← Slice.index_usize words 1#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let u ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let i := alloc.vec.Vec.len out
  let groups ← i / code.size
  let u1 ←
    match code.third with
    | none => ok u
    | some r =>
      do
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) u
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
      let z2 ← Slice.index_usize words 2#usize
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z2
      let s3 := alloc.vec.Vec.deref v4
      let i1 ← r * groups
      let s4 ← lines.add_turned s2 s3 i1 false modulus
      let v5 := deref_mut_back1 s4
      ok (deref_mut_back v5)
  let u2 ←
    lines.circulated_loop { start := 0#usize, «end» := code.count }
      code.factors modulus u1 groups
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) u2
  let s3 := alloc.vec.Vec.deref v3
  let i1 ← code.shift * groups
  let s4 ← lines.add_turned s2 s3 i1 false modulus
  ok (deref_mut_back s4)

/-- [yedoma::lines::summed]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.summed_loop.body
  (words : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let z ← Slice.index_usize words i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lines.add_turned s s1 0#usize false modulus
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::lines::summed]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.summed_loop
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (modulus : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => lines.summed_loop.body words modulus iter1 out1)
    (iter, out)

/-- [yedoma::lines::summed]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.summed
  (words : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (modulus : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let z ← Slice.index_usize words 0#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let i := Slice.len words
  lines.summed_loop { start := 1#usize, «end» := i } words modulus out

/-- [yedoma::lines::mix]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.mix
  (code : profile.Code)
  (words : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (modulus : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  match code with
  | profile.Code.Leaders _ => lines.summed words modulus
  | profile.Code.Circulant code1 => lines.circulated code1 words modulus

/-- [yedoma::lines::length]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.length (top : Std.U64) : Result Std.Usize := do
  let i ← lift (core.num.U64.leading_zeros top)
  let i1 ← lift (UScalar.cast .Usize i)
  64#usize - i1

/-- [yedoma::lines::offset]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.offset_loop.body
  (a : Array (Std.Usize × Bool) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (top : Std.U64) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some i =>
    let i1 ← lines.length top
    let i2 ← 1#u64 <<< i1
    let full ← i2 - 1#u64
    let (_, b) ← Array.index_usize a i
    if b
    then let top1 ← top + full
         ok (cont (iter1, top1, full))
    else
      let top1 ← 2#u64 * top
      let full1 ← 2#u64 * off
      ok (cont (iter1, top1, full1))

/-- [yedoma::lines::offset]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.offset_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Std.Usize × Bool) 3#usize) (top : Std.U64) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, top1, off1) => lines.offset_loop.body a iter1 top1 off1)
    (iter, top, off)

/-- [yedoma::lines::offset]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.offset
  (code : profile.Code) (width : Std.Usize) : Result Std.U64 := do
  match code with
  | profile.Code.Leaders _ => ok 0#u64
  | profile.Code.Circulant code1 =>
    let i ← 1#u64 <<< width
    let i1 ← i - 1#u64
    let b := core.option.Option.is_some code1.third
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let top ← i1 <<< i2
    lines.offset_loop { start := 0#usize, «end» := code1.count } code1.factors
      top 0#u64

/-- [yedoma::lines::word]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.word_loop.body
  {W : Type} (digits : Slice W) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W))) (alloc.vec.Vec (gates.Bit W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize digits i
    let out1 ← alloc.vec.Vec.push out (gates.Bit.Is t)
    ok (cont (iter1, out1))

/-- [yedoma::lines::word]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.word_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (digits : Slice W)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  loop
    (fun (iter1, out1) => lines.word_loop.body digits iter1 out1)
    (iter, out)

/-- [yedoma::lines::word]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.word
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (digits : Slice W)
  (top : Std.U64) :
  Result (lines.Word W)
  := do
  let i := Slice.len digits
  let out := alloc.vec.Vec.with_capacity (gates.Bit W) i
  let i1 := Slice.len digits
  let out1 ← lines.word_loop { start := 0#usize, «end» := i1 } digits out
  ok { digits := out1, top }

/-- [yedoma::lines::moved]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.moved
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (digit : gates.Bit Clause0_Wire) (size : Std.Usize) («by» : Std.Usize) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  match digit with
  | gates.Bit.Zero => ok (gates.Bit.Zero, c)
  | gates.Bit.One => ok (gates.Bit.One, c)
  | gates.Bit.Is w =>
    let b ← core.num.Usize.is_multiple_of «by» size
    if b
    then ok (digit, c)
    else
      let count1 ← gatesGatesInst.count c w
      let i ← count1 / size
      let i1 ← «by» % size
      let moved ← i * i1
      let i2 ← count1 - moved
      let i3 ← count1 - moved
      let s ←
        lift (Array.to_slice
          (Array.make 2#usize [ (w, i2, moved), (w, 0#usize, i3) ]))
      let (t, c1) ← gatesGatesInst.concat c s
      ok (gates.Bit.Is t, c1)

/-- [yedoma::lines::signed]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.signed
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (digit : gates.Bit Clause0_Wire) (minus : Bool) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  if minus
  then gates.no gatesGatesInst c digit
  else ok (digit, c)

/-- [yedoma::lines::turned]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.turned_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (size : Std.Usize)
  («by» : Std.Usize) (minus : Bool) (iter : core.ops.range.Range Std.Usize)
  (c : C) (digits : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, digits))
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) v i
    let (digit, c1) ← lines.moved gatesGatesInst c b size «by»
    let (b1, c2) ← lines.signed gatesGatesInst c1 digit minus
    let digits1 ← alloc.vec.Vec.push digits b1
    ok (cont (iter1, c2, digits1))

/-- [yedoma::lines::turned]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.turned_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (size : Std.Usize)
  («by» : Std.Usize) (minus : Bool)
  (digits : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, digits1) => lines.turned_loop.body gatesGatesInst v size
      «by» minus iter1 c1 digits1)
    (iter, c, digits)

/-- [yedoma::lines::turned]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.turned
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (x : lines.Word Clause0_Wire) (size : Std.Usize) («by» : Std.Usize)
  (minus : Bool) :
  Result ((lines.Word Clause0_Wire) × C)
  := do
  let i := alloc.vec.Vec.len x.digits
  let digits := alloc.vec.Vec.with_capacity (gates.Bit Clause0_Wire) i
  let i1 := alloc.vec.Vec.len x.digits
  let (c1, digits1) ←
    lines.turned_loop gatesGatesInst { start := 0#usize, «end» := i1 } c
      x.digits size «by» minus digits
  if minus
  then
    let i2 := alloc.vec.Vec.len digits1
    let i3 ← 1#u64 <<< i2
    let top ← i3 - 1#u64
    ok ({ digits := digits1, top }, c1)
  else ok ({ x with digits := digits1 }, c1)

/-- [yedoma::lines::column]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.column_loop.body
  {W : Type} (words : Slice (lines.Word W)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (gates.Bit W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W))) (alloc.vec.Vec (gates.Bit W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let w ← Slice.index_usize words k
    let i1 := alloc.vec.Vec.len w.digits
    if i < i1
    then
      let w1 ← Slice.index_usize words k
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
          W)) w1.digits i
      let out1 ← alloc.vec.Vec.push out b
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::lines::column]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.column_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  (words : Slice (lines.Word W)) (i : Std.Usize)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  loop
    (fun (iter1, out1) => lines.column_loop.body words i iter1 out1)
    (iter, out)

/-- [yedoma::lines::column]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.column
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Slice (lines.Word W)) (i : Std.Usize) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  let i1 := Slice.len words
  lines.column_loop { start := 0#usize, «end» := i1 } words i
    (alloc.vec.Vec.new (gates.Bit W))

/-- [yedoma::lines::columns]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.columns_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Slice (lines.Word W)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit W)))) (alloc.vec.Vec (alloc.vec.Vec (gates.Bit
    W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← lines.column coremarkerCopyInst words i
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [yedoma::lines::columns]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.columns_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (words : Slice (lines.Word W))
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  loop
    (fun (iter1, out1) => lines.columns_loop.body coremarkerCopyInst words
      iter1 out1)
    (iter, out)

/-- [yedoma::lines::columns]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.columns
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Slice (lines.Word W)) («from» : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  let i ← «end» - «from»
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec (gates.Bit W)) i
  lines.columns_loop coremarkerCopyInst { start := «from», «end» } words out

/-- [yedoma::lines::total]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.total_loop.body
  {Clause0_Wire : Type} (words : Slice (lines.Word Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (top : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some k =>
    let w ← Slice.index_usize words k
    let top1 ← top + w.top
    ok (cont (iter1, top1))

/-- [yedoma::lines::total]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.total_loop
  {Clause0_Wire : Type} (iter : core.ops.range.Range Std.Usize)
  (words : Slice (lines.Word Clause0_Wire)) (top : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, top1) => lines.total_loop.body words iter1 top1)
    (iter, top)

/-- [yedoma::lines::total]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.total
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (words : Slice (lines.Word Clause0_Wire)) :
  Result ((lines.Word Clause0_Wire) × C)
  := do
  let i := Slice.len words
  let top ← lines.total_loop { start := 0#usize, «end» := i } words 0#u64
  let i1 ← lines.length top
  let v ← lines.columns gatesGatesInst.coremarkerCopyInst words 0#usize i1
  let s := alloc.vec.Vec.deref v
  let i2 ← lines.length top
  let ((v1, _), c1) ← gates.add gatesGatesInst c s i2 gates.Top.Joined
  ok ({ digits := v1, top }, c1)

/-- [yedoma::lines::numbers]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.numbers_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Slice (alloc.vec.Vec W)) (top : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (lines.Word W))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (lines.Word W))) (alloc.vec.Vec (lines.Word W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize words i
    let s := alloc.vec.Vec.deref v
    let w ← lines.word coremarkerCopyInst s top
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [yedoma::lines::numbers]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.numbers_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (words : Slice (alloc.vec.Vec W))
  (top : Std.U64) (out : alloc.vec.Vec (lines.Word W)) :
  Result (alloc.vec.Vec (lines.Word W))
  := do
  loop
    (fun (iter1, out1) => lines.numbers_loop.body coremarkerCopyInst words top
      iter1 out1)
    (iter, out)

/-- [yedoma::lines::numbers]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.numbers
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (words : Slice (alloc.vec.Vec W)) :
  Result (alloc.vec.Vec (lines.Word W))
  := do
  let v ← Slice.index_usize words 0#usize
  let i := alloc.vec.Vec.len v
  let i1 ← 1#u64 <<< i
  let top ← i1 - 1#u64
  let i2 := Slice.len words
  lines.numbers_loop coremarkerCopyInst { start := 0#usize, «end» := i2 } words
    top (alloc.vec.Vec.new (lines.Word W))

/-- [yedoma::lines::chain]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.chain_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize)
  (a : Array (Std.Usize × Bool) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (c : C) (u : lines.Word Clause0_Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (lines.Word
    Clause0_Wire)) (C × (lines.Word Clause0_Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, u))
  | some i1 =>
    let (i2, _) ← Array.index_usize a i1
    let (_, b) ← Array.index_usize a i1
    let (other, c1) ← lines.turned gatesGatesInst c u i i2 b
    let s ← lift (Array.to_slice (Array.make 2#usize [ u, other ]))
    let (u1, c2) ← lines.total gatesGatesInst c1 s
    ok (cont (iter1, c2, u1))

/-- [yedoma::lines::chain]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.chain_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (a : Array (Std.Usize × Bool) 3#usize) (u : lines.Word Clause0_Wire) :
  Result (C × (lines.Word Clause0_Wire))
  := do
  loop
    (fun (iter1, c1, u1) => lines.chain_loop.body gatesGatesInst i a iter1 c1
      u1)
    (iter, c, u)

/-- [yedoma::lines::chain]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.chain
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Circulant)
  (all : alloc.vec.Vec (lines.Word Clause0_Wire)) :
  Result ((alloc.vec.Vec (lines.Word Clause0_Wire)) × C)
  := do
  let (u, all1) ← alloc.vec.Vec.remove Global all 1#usize
  let (c1, all2, u1) ←
    match code.third with
    | none => ok (c, all1, u)
    | some r =>
      do
      let (w, all3) ← alloc.vec.Vec.remove Global all1 1#usize
      let (third, c2) ← lines.turned gatesGatesInst c w code.size r false
      let s ← lift (Array.to_slice (Array.make 2#usize [ u, third ]))
      let (u2, c3) ← lines.total gatesGatesInst c2 s
      ok (c3, all3, u2)
  let last ← code.count - 1#usize
  let (c2, u2) ←
    lines.chain_loop gatesGatesInst { start := 0#usize, «end» := last } c1
      code.size code.factors u1
  let (w, c3) ← lines.turned gatesGatesInst c2 u2 code.size code.shift false
  let all3 ← alloc.vec.Vec.push all2 w
  let (i, _) ← Array.index_usize code.factors last
  let i1 ← code.shift + i
  let (_, b) ← Array.index_usize code.factors last
  let (w1, c4) ← lines.turned gatesGatesInst c3 u2 code.size i1 b
  let all4 ← alloc.vec.Vec.push all3 w1
  ok (all4, c4)

/-- [yedoma::lines::operands]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.operands
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) :
  Result ((alloc.vec.Vec (lines.Word Clause0_Wire)) × C)
  := do
  let i := Slice.len words
  let i1 ← profile.Code.words code
  massert (i = i1)
  let all ← lines.numbers gatesGatesInst.coremarkerCopyInst words
  match code with
  | profile.Code.Leaders _ => ok (all, c)
  | profile.Code.Circulant code1 => lines.chain gatesGatesInst c code1 all

/-- [yedoma::lines::extend]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.extend_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (further : Slice ((alloc.vec.Vec W) × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec (lines.Word W))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (lines.Word W))) (alloc.vec.Vec (lines.Word W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (v, _) ← Slice.index_usize further i
    let s := alloc.vec.Vec.deref v
    let (_, i1) ← Slice.index_usize further i
    let i2 ← lift (UScalar.cast .U64 i1)
    let w ← lines.word coremarkerCopyInst s i2
    let all1 ← alloc.vec.Vec.push all w
    ok (cont (iter1, all1))

/-- [yedoma::lines::extend]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.extend_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec (lines.Word W))
  (further : Slice ((alloc.vec.Vec W) × Std.U32)) :
  Result (alloc.vec.Vec (lines.Word W))
  := do
  loop
    (fun (iter1, all1) => lines.extend_loop.body coremarkerCopyInst further
      iter1 all1)
    (iter, all)

/-- [yedoma::lines::extend]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.extend
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (all : alloc.vec.Vec (lines.Word W))
  (further : Slice ((alloc.vec.Vec W) × Std.U32)) :
  Result (alloc.vec.Vec (lines.Word W))
  := do
  let i := Slice.len further
  lines.extend_loop coremarkerCopyInst { start := 0#usize, «end» := i } all
    further

/-- [yedoma::lines::line]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.line
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire))
  (further : Slice ((alloc.vec.Vec Clause0_Wire) × Std.U32)) :
  Result ((lines.Word Clause0_Wire) × C)
  := do
  let (all, c1) ← lines.operands gatesGatesInst c code words
  let all1 ← lines.extend gatesGatesInst.coremarkerCopyInst all further
  let s := alloc.vec.Vec.deref all1
  lines.total gatesGatesInst c1 s

/-- [yedoma::lines::complement]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.complement
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (above : Slice (gates.Bit Clause0_Wire)) (i : Std.Usize) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let i1 := Slice.len above
  if i < i1
  then let b ← Slice.index_usize above i
       gates.no gatesGatesInst c b
  else ok (gates.Bit.One, c)

/-- [yedoma::lines::digit_or_zero]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.digit_or_zero
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (digits : Slice (gates.Bit W)) (i : Std.Usize) :
  Result (gates.Bit W)
  := do
  let i1 := Slice.len digits
  if i < i1
  then Slice.index_usize digits i
  else ok gates.Bit.Zero

/-- [yedoma::lines::fold_long]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.fold_long_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (above : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (all : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))) (C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, all))
  | some i =>
    let (c1, other) ←
      if i < 13#usize
      then
        do
        let (other1, c2) ← lines.complement gatesGatesInst c above i
        ok (c2, other1)
      else
        do
        let i1 ← i - 13#usize
        let other1 ←
          lines.digit_or_zero gatesGatesInst.coremarkerCopyInst above i1
        ok (c, other1)
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) v i
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ b, other ] : Array
        (gates.Bit Clause0_Wire) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let all1 ← alloc.vec.Vec.push all ret
    ok (cont (iter1, c1, all1))

/-- [yedoma::lines::fold_long]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.fold_long_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (above : Slice (gates.Bit Clause0_Wire))
  (all : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, all1) => lines.fold_long_loop.body gatesGatesInst v above
      iter1 c1 all1)
    (iter, c, all)

/-- [yedoma::lines::fold_long]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.fold_long
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (t : lines.Word Clause0_Wire) (keep : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let above ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (gates.Bit Clause0_Wire)) t.digits { start := 23#usize }
  let i ← t.top >>> 23#i32
  massert (i <= 126#u64)
  let (c1, all) ←
    lines.fold_long_loop gatesGatesInst { start := 0#usize, «end» := keep } c
      t.digits above (alloc.vec.Vec.new (alloc.vec.Vec (gates.Bit
      Clause0_Wire)))
  let s := alloc.vec.Vec.deref all
  let ((v, _), c2) ← gates.add gatesGatesInst c1 s keep gates.Top.Joined
  ok (v, c2)

/-- [yedoma::lines::short_column]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.short_column
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (digits : Slice (gates.Bit W)) (i : Std.Usize) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  let above ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit W)) digits
      { start := 10#usize }
  let b ← Slice.index_usize digits i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ b ] : Array (gates.Bit W)
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let b1 ← lines.digit_or_zero coremarkerCopyInst above i
  let ret1 ← alloc.vec.Vec.push ret b1
  let out ←
    if i > 0#usize
    then
      do
      let i1 ← i - 1#usize
      let b2 ← lines.digit_or_zero coremarkerCopyInst above i1
      alloc.vec.Vec.push ret1 b2
    else ok ret1
  if i < 2#usize
  then alloc.vec.Vec.push out gates.Bit.One
  else ok out

/-- [yedoma::lines::short_columns]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.short_columns_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (digits : Slice (gates.Bit W)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit W)))) (alloc.vec.Vec (alloc.vec.Vec (gates.Bit
    W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← lines.short_column coremarkerCopyInst digits i
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [yedoma::lines::short_columns]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.short_columns_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (digits : Slice (gates.Bit W))
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  loop
    (fun (iter1, out1) => lines.short_columns_loop.body coremarkerCopyInst
      digits iter1 out1)
    (iter, out)

/-- [yedoma::lines::short_columns]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.short_columns
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (digits : Slice (gates.Bit W)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec (gates.Bit W)) 10#usize
  lines.short_columns_loop coremarkerCopyInst
    { start := 0#usize, «end» := 10#usize } digits out

/-- [yedoma::lines::fold_short]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.fold_short
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (t : lines.Word Clause0_Wire) (keep : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let i ← t.top >>> 10#i32
  massert (i <= 19#u64)
  let s := alloc.vec.Vec.deref t.digits
  let v ← lines.short_columns gatesGatesInst.coremarkerCopyInst s
  let s1 := alloc.vec.Vec.deref v
  let ((v1, _), c1) ← gates.add gatesGatesInst c s1 keep gates.Top.Joined
  ok (v1, c1)

/-- [yedoma::lines::nonce_constant]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.nonce_constant (code : profile.Code) : Result Std.U32 := do
  match code with
  | profile.Code.Leaders f =>
    let i ← lines.GAP + 1#u32
    let i1 ← lift (UScalar.cast .U32 f)
    i + i1
  | profile.Code.Circulant _ =>
    let i ← lines.offset code 23#usize
    let i1 ← lift (UScalar.cast .U64 lines.GAP)
    let i2 ← i + i1
    let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i4 ← i2 % i3
    ok (UScalar.cast .U32 i4)

/-- [yedoma::lines::ripple]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.ripple_loop0.body
  {Clause0_Wire : Type} (cut : Std.Usize)
  (upper : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))) (alloc.vec.Vec (alloc.vec.Vec
    (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some i =>
    let i1 ← i - cut
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) upper i1
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ b ] : Array (gates.Bit
        Clause0_Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let rest1 ← alloc.vec.Vec.push rest ret
    ok (cont (iter1, rest1))

/-- [yedoma::lines::ripple]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.ripple_loop0
  {Clause0_Wire : Type} (iter : core.ops.range.Range Std.Usize)
  (cut : Std.Usize) (upper : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (rest : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, rest1) => lines.ripple_loop0.body cut upper iter1 rest1)
    (iter, rest)

/-- [yedoma::lines::ripple]: loop body 1:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.ripple_loop1.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  («over» : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (rest : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))) (C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, rest))
  | some k =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) «over» k
    let (other, c1) ← gates.no gatesGatesInst c b
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (gates.Bit Clause0_Wire))) rest 0#usize
    let v1 ← alloc.vec.Vec.push v other
    let rest1 := index_mut_back v1
    let (v2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (gates.Bit Clause0_Wire))) rest1 13#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) «over» k
    let v3 ← alloc.vec.Vec.push v2 b1
    let rest2 := index_mut_back1 v3
    ok (cont (iter1, c1, rest2))

/-- [yedoma::lines::ripple]: loop 1:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.ripple_loop1
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  («over» : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (rest : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, rest1) => lines.ripple_loop1.body gatesGatesInst «over»
      iter1 c1 rest1)
    (iter, c, rest)

/-- [yedoma::lines::ripple]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.ripple
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (f : Std.Usize)
  (all : Slice (lines.Word Clause0_Wire)) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))) × C)
  := do
  let cut ← if f < 3#usize
            then ok 18#usize
            else ok 17#usize
  let v ← lines.columns gatesGatesInst.coremarkerCopyInst all cut 23#usize
  let s := alloc.vec.Vec.deref v
  let i ← 23#usize - cut
  let ((upper, «over»), c1) ← gates.add gatesGatesInst c s i gates.Top.Spilled
  let i1 := alloc.vec.Vec.len «over»
  massert (i1 = f)
  let i2 ← f + 1#usize
  let i3 ← 1#usize <<< cut
  let i4 ← i3 + 8191#usize
  let i5 ← i2 * i4
  let i6 ← i5 + 8192#usize
  let i7 ← i6 + f
  let i8 ← 1#usize <<< 20#i32
  massert (i7 <= i8)
  let rest ← lines.columns gatesGatesInst.coremarkerCopyInst all 0#usize cut
  let rest1 ←
    lines.ripple_loop0 { start := cut, «end» := 21#usize } cut upper rest
  let (c2, rest2) ←
    lines.ripple_loop1 gatesGatesInst { start := 0#usize, «end» := f } c1 «over»
      rest1
  let (v1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (gates.Bit Clause0_Wire))) rest2 13#usize
  let v2 ← alloc.vec.Vec.push v1 gates.Bit.One
  let rest3 := index_mut_back v2
  let s1 := alloc.vec.Vec.deref rest3
  let ((v3, _), c3) ← gates.add gatesGatesInst c2 s1 21#usize gates.Top.Whole
  let i9 ← 20#usize - cut
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (gates.Bit Clause0_Wire)) upper { start := i9 }
  let v4 ←
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) s2
  ok ((v3, v4), c3)

/-- [yedoma::lines::folded]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.folded
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))) × C)
  := do
  match code with
  | profile.Code.Leaders f =>
    let (all, c1) ← lines.operands gatesGatesInst c code words
    let s := alloc.vec.Vec.deref all
    lines.ripple gatesGatesInst c1 f s
  | profile.Code.Circulant _ =>
    let s ←
      lift (Array.to_slice
        (Std.Array.empty ((alloc.vec.Vec Clause0_Wire) × Std.U32)))
    let (t, c1) ← lines.line gatesGatesInst c code words s
    let (v, c2) ← lines.fold_long gatesGatesInst c1 t 21#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        (gates.Bit Clause0_Wire)) t.digits
        { start := 20#usize, «end» := 23#usize }
    let v1 ←
      alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
        gatesGatesInst.coremarkerCopyInst.cloneInst) s1
    ok ((v, v1), c2)

/-- [yedoma::lines::above]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.above
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (low : Clause0_Wire)
  (opened : Clause0_Shown) (high : Clause0_Wire) :
  Result (Clause0_Shown × C)
  := do
  let (both, c1) ← gatesGatesInst.and c low opened
  let (carry, c2) ← gatesGatesInst.xor c1 low both
  let (digit, c3) ← gatesGatesInst.xor c2 high carry
  gatesGatesInst.«open» c3 digit 0#usize

/-- [yedoma::lines::nonce]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.nonce
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (coremarkerCopyInst :
  core.marker.Copy Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) :
  Result ((lines.Nonce C Clause0_Wire Clause0_Shown) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire) v
      0#usize
  let count1 ← gatesGatesInst.count c t
  let ((sum, upper), c1) ← lines.folded gatesGatesInst c code words
  let s := alloc.vec.Vec.deref sum
  let (digits, c2) ← gates.wires gatesGatesInst c1 s count1
  let s1 := alloc.vec.Vec.deref upper
  let (upper1, c3) ← gates.wires gatesGatesInst c2 s1 count1
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      digits 20#usize
  let (first, c4) ← gatesGatesInst.«open» c3 t1 0#usize
  let t2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      upper1 0#usize
  let t3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      upper1 1#usize
  let (second, c5) ← lines.above gatesGatesInst c4 t2 first t3
  let t4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      upper1 1#usize
  let t5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      upper1 2#usize
  let (third, c6) ← lines.above gatesGatesInst c5 t4 second t5
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Wire) digits { «end» := 20#usize }
  let v1 ←
    alloc.slice.Slice.to_vec gatesGatesInst.coremarkerCopyInst.cloneInst s2
  ok ({ digits := v1, top := (Array.make 3#usize [ first, second, third ]) },
    c6)

/-- [yedoma::lines::flag]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.flag
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (digits : Slice Clause0_Wire) :
  Result ((Clause0_Wire × (alloc.vec.Vec Clause0_Wire)) × C)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Clause0_Wire) digits { start := 9#usize, «end» := 20#usize }
  let w ← lines.word gatesGatesInst.coremarkerCopyInst s 0#u64
  let s1 := alloc.vec.Vec.deref w.digits
  let (same, c1) ← gates.equal gatesGatesInst c s1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Wire) digits { «end» := 9#usize }
  let payload ←
    alloc.slice.Slice.to_vec gatesGatesInst.coremarkerCopyInst.cloneInst s2
  let t ← Slice.index_usize digits 19#usize
  let payload1 ← alloc.vec.Vec.push payload t
  let t1 ← Slice.index_usize digits 0#usize
  let i ← gatesGatesInst.count c1 t1
  let (t2, c2) ← gates.wire gatesGatesInst c1 same i
  ok ((t2, payload1), c2)

/-- [yedoma::lines::rounding_constant]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.rounding_constant (code : profile.Code) : Result Std.U32 := do
  let i ← lines.offset code 23#usize
  let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i2 ← i % i1
  ok (UScalar.cast .U32 i2)

/-- [yedoma::lines::last_word]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.last_word
  (code : profile.Code) (residue : Std.U32) : Result Std.U32 := do
  let b ←
    profile.Code.Insts.CoreCmpPartialEqCode.eq code (profile.Code.Leaders
      1#usize)
  if b
  then ok (core.num.U32.wrapping_add residue lines.GAP)
  else ok residue

/-- [yedoma::lines::upper_columns]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.upper_columns_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (l : Slice (gates.Bit W)) (above : Slice (gates.Bit W))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit W)))) (alloc.vec.Vec (alloc.vec.Vec (gates.Bit
    W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 13#usize + i
    let b ← Slice.index_usize l i1
    let b1 ← lines.digit_or_zero coremarkerCopyInst above i
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ b, b1 ] : Array (gates.Bit
        W) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let out1 ← alloc.vec.Vec.push out ret
    ok (cont (iter1, out1))

/-- [yedoma::lines::upper_columns]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.upper_columns_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (l : Slice (gates.Bit W))
  (above : Slice (gates.Bit W))
  (out : alloc.vec.Vec (alloc.vec.Vec (gates.Bit W))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  loop
    (fun (iter1, out1) => lines.upper_columns_loop.body coremarkerCopyInst l
      above iter1 out1)
    (iter, out)

/-- [yedoma::lines::upper_columns]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.upper_columns
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (l : Slice (gates.Bit W)) (above : Slice (gates.Bit W)) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (gates.Bit W)))
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec (gates.Bit W)) k
  lines.upper_columns_loop coremarkerCopyInst { start := 0#usize, «end» := k }
    l above out

/-- [yedoma::lines::upper]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.upper
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (t : lines.Word Clause0_Wire) :
  Result ((Array (gates.Bit Clause0_Wire) 4#usize) × C)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (gates.Bit Clause0_Wire)) t.digits { «end» := 23#usize }
  let above ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (gates.Bit Clause0_Wire)) t.digits { start := 23#usize }
  let i := Slice.len above
  let k ← if i < 2#usize
          then ok 2#usize
          else ok (Slice.len above)
  massert (k <= 6#usize)
  let all ← lines.upper_columns gatesGatesInst.coremarkerCopyInst l above k
  let s := alloc.vec.Vec.deref all
  let i1 ← k + 1#usize
  let ((low, _), c1) ← gates.add gatesGatesInst c s i1 gates.Top.Joined
  let i2 ← 13#usize + k
  let u ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit Clause0_Wire))
      l { start := i2 }
  let carry ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) low k
  let first ← Slice.index_usize u 0#usize
  let i3 := Slice.len u
  let i4 ← i3 - 1#usize
  let last ← Slice.index_usize u i4
  let i5 ← k - 1#usize
  let sigma ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) low i5
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit Clause0_Wire))
      u { start := 1#usize }
  let (same, c2) ← gates.equal gatesGatesInst c1 s1
  let (ends, c3) ← gates.mul gatesGatesInst c2 last first
  let (full, c4) ← gates.mul gatesGatesInst c3 same ends
  let (t0, c5) ← gates.mul gatesGatesInst c4 full carry
  let i6 ← t.top >>> 23#i32
  let i7 ← i6 + 1#u64
  let i8 ← 1#u64 <<< k
  let both ← if i7 < i8
             then ok gates.Bit.Zero
             else ok first
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ (both, carry) ]))
  let s3 ←
    lift (Array.to_slice
      (Array.make 4#usize [ gates.Bit.One, carry, last, first ]))
  let (d, c6) ← gates.place gatesGatesInst c5 s2 s3
  let s4 ←
    lift (Array.to_slice (Array.make 3#usize [ gates.Bit.One, last, first ]))
  let (left, c7) ← gates.xor gatesGatesInst c6 s4
  let s5 ←
    lift (Array.to_slice (Array.make 3#usize [ gates.Bit.One, first, carry ]))
  let (right, c8) ← gates.xor gatesGatesInst c7 s5
  let s6 ←
    lift (Array.to_slice (Array.make 2#usize [ (left, right), (sigma, d) ]))
  let s7 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
  let (fits, c9) ← gates.place gatesGatesInst c8 s6 s7
  let s8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (gates.Bit
      Clause0_Wire)) low { start := 1#usize, «end» := k }
  let (below, c10) ← gates.equal gatesGatesInst c9 s8
  let (both1, c11) ← gates.mul gatesGatesInst c10 same below
  let (b, c12) ← gates.mul gatesGatesInst c11 both1 fits
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) low 0#usize
  ok (Array.make 4#usize [ b, sigma, b1, t0 ], c12)

/-- [yedoma::lines::lower]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.lower_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (plus : Bool)
  (above : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (all : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))) (C × (alloc.vec.Vec
    (alloc.vec.Vec (gates.Bit Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, all))
  | some i =>
    let (c1, other) ←
      if plus
      then ok (c, gates.Bit.Zero)
      else
        do
        let (other1, c2) ← lines.complement gatesGatesInst c above i
        ok (c2, other1)
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) v i
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ b, other ] : Array
        (gates.Bit Clause0_Wire) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let all1 ← alloc.vec.Vec.push all ret
    ok (cont (iter1, c1, all1))

/-- [yedoma::lines::lower]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.lower_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (plus : Bool)
  (above : Slice (gates.Bit Clause0_Wire))
  (all : alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, all1) => lines.lower_loop.body gatesGatesInst v plus above
      iter1 c1 all1)
    (iter, c, all)

/-- [yedoma::lines::lower]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.lower
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (t : lines.Word Clause0_Wire) (plus : Bool) (t0 : gates.Bit Clause0_Wire) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × (gates.Bit Clause0_Wire))
    × C)
  := do
  let above ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (gates.Bit Clause0_Wire)) t.digits { start := 23#usize }
  let (c1, all) ←
    lines.lower_loop gatesGatesInst { start := 0#usize, «end» := 13#usize } c
      t.digits plus above (alloc.vec.Vec.new (alloc.vec.Vec (gates.Bit
      Clause0_Wire)))
  let borrow ← if plus
               then Slice.index_usize above 0#usize
               else ok t0
  let (carry, c2) ← gates.no gatesGatesInst c1 borrow
  let (v, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (gates.Bit Clause0_Wire))) all 0#usize
  let v1 ← alloc.vec.Vec.push v carry
  let all1 := index_mut_back v1
  let s := alloc.vec.Vec.deref all1
  let ((low, _), c3) ← gates.add gatesGatesInst c2 s 14#usize gates.Top.Joined
  let last ← if plus
             then ok carry
             else ok gates.Bit.One
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) low 13#usize
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ b, last ]))
  let (beta, c4) ← gates.xor gatesGatesInst c3 s1
  ok ((low, beta), c4)

/-- [yedoma::lines::borrows]: loop body 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop_body]
def _root_.yedoma.lines.borrows_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (low : Slice Clause0_Wire)
  (iter : core.ops.range.Range Std.Usize) (c : C) (t : Clause0_Wire)
  (t1 : Clause0_Wire) (w1 : alloc.vec.Vec Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × Clause0_Wire ×
    Clause0_Wire × (alloc.vec.Vec Clause0_Wire)) (C × Clause0_Wire ×
    Clause0_Wire × (alloc.vec.Vec Clause0_Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, t, t1, w1))
  | some i =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t, t1) ] : Array
        (Clause0_Wire × Clause0_Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let t2 ← Slice.index_usize low i
    let (digit, c1) ← gatesGatesInst.keep_top c ret (some t2)
    let w11 ← alloc.vec.Vec.push w1 digit
    let t3 ← Slice.index_usize low i
    let (t4, c2) ← gatesGatesInst.xor c1 digit t3
    let t5 ← Slice.index_usize low i
    let (t6, c3) ← gatesGatesInst.not c2 t5
    ok (cont (iter1, c3, t4, t6, w11))

/-- [yedoma::lines::borrows]: loop 0:
    Source: 'yedoma/src/lines.rs' -/
@[rust_loop]
def _root_.yedoma.lines.borrows_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (low : Slice Clause0_Wire)
  (t : Clause0_Wire) (t1 : Clause0_Wire) (w1 : alloc.vec.Vec Clause0_Wire) :
  Result (C × Clause0_Wire × Clause0_Wire × (alloc.vec.Vec Clause0_Wire))
  := do
  loop
    (fun (iter1, c1, t2, t3, w11) => lines.borrows_loop.body gatesGatesInst low
      iter1 c1 t2 t3 w11)
    (iter, c, t, t1, w1)

/-- [yedoma::lines::borrows]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.borrows
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (low : Slice Clause0_Wire)
  (ends : Slice Clause0_Wire) :
  Result ((lines.Rounded C Clause0_Wire Clause0_Shown) × C)
  := do
  let t ← Slice.index_usize ends 0#usize
  let t1 ← Slice.index_usize ends 1#usize
  let (c1, t2, t3, w1) ←
    lines.borrows_loop gatesGatesInst { start := 0#usize, «end» := 4#usize } c
      low t t1 (alloc.vec.Vec.new Clause0_Wire)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Clause0_Wire) low
      { start := 4#usize }
  let payload ←
    alloc.slice.Slice.to_vec gatesGatesInst.coremarkerCopyInst.cloneInst s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (t2, t3) ] : Array
      (Clause0_Wire × Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (t4, c2) ← gatesGatesInst.keep c1 ret none
  let payload1 ← alloc.vec.Vec.push payload t4
  let t5 ← Slice.index_usize ends 2#usize
  let payload2 ← alloc.vec.Vec.push payload1 t5
  let t6 ← Slice.index_usize ends 0#usize
  ok ({ w1, flag := t6, payload := payload2 }, c2)

/-- [yedoma::lines::rounding]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.rounding
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) :
  Result ((lines.Rounded C Clause0_Wire Clause0_Shown) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire) v
      0#usize
  let count1 ← gatesGatesInst.count c t
  let s ←
    lift (Array.to_slice
      (Std.Array.empty ((alloc.vec.Vec Clause0_Wire) × Std.U32)))
  let (t1, c1) ← lines.line gatesGatesInst c code words s
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (gates.Bit Clause0_Wire)) t1.digits { «end» := 23#usize }
  let plus ←
    profile.Code.Insts.CoreCmpPartialEqCode.eq code (profile.Code.Leaders
      1#usize)
  let (c2, a) ←
    if plus
    then
      do
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit
          Clause0_Wire)) l { start := 14#usize }
      let (b, c3) ← gates.equal gatesGatesInst c1 s1
      let b1 ← Slice.index_usize l 22#usize
      let b2 ← Slice.index_usize l 13#usize
      ok (c3, (Array.make 4#usize [ b, b1, b2, gates.Bit.Zero ] : Array
        (gates.Bit Clause0_Wire) 4#usize))
    else do
         let (a1, c3) ← lines.upper gatesGatesInst c1 t1
         ok (c3, a1)
  let eq ← Array.index_usize a 0#usize
  let sigma ← Array.index_usize a 1#usize
  let h0 ← Array.index_usize a 2#usize
  let t0 ← Array.index_usize a 3#usize
  let ((low, beta), c3) ← lines.lower gatesGatesInst c2 t1 plus t0
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ h0, beta ]))
  let (differ, c4) ← gates.xor gatesGatesInst c3 s1
  let (agree, c5) ← gates.no gatesGatesInst c4 differ
  let s2 ←
    lift (Array.to_slice
      (Array.make 3#usize [ (h0, beta), (sigma, differ), (t0, agree) ]))
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, h0 ]))
  let (g, c6) ← gates.place gatesGatesInst c5 s2 s3
  let (j, c7) ← gates.mul gatesGatesInst c6 sigma differ
  let (near, c8) ← gates.mul gatesGatesInst c7 eq g
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ sigma, j ]))
  let (side, c9) ← gates.xor gatesGatesInst c8 s4
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (gates.Bit Clause0_Wire)) low { «end» := 13#usize }
  let (low1, c10) ← gates.wires gatesGatesInst c9 s5 count1
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ near, j, side ]))
  let (ends, c11) ← gates.wires gatesGatesInst c10 s6 count1
  let s7 := alloc.vec.Vec.deref low1
  let s8 := alloc.vec.Vec.deref ends
  lines.borrows gatesGatesInst c11 s7 s8

/-- [yedoma::lines::short_constant]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.short_constant (code : profile.Code) : Result Std.U32 := do
  let i ← lines.offset code 10#usize
  let i1 ← i + 3#u64
  let i2 ← lift (UScalar.cast .U64 seed_engine.fp.MOD)
  let i3 ← i1 % i2
  ok (UScalar.cast .U32 i3)

/-- [yedoma::lines::digit]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.digit
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire))
  (further : Slice ((alloc.vec.Vec Clause0_Wire) × Std.U32)) :
  Result ((lines.Digit C Clause0_Wire Clause0_Shown) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire) v
      0#usize
  let count1 ← gatesGatesInst.count c t
  let (t1, c1) ← lines.line gatesGatesInst c code words further
  let (sum, c2) ← lines.fold_short gatesGatesInst c1 t1 10#usize
  let s := alloc.vec.Vec.deref sum
  let (all, c3) ← gates.wires gatesGatesInst c2 s count1
  let t2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      all 6#usize
  let (t3, c4) ← gatesGatesInst.«open» c3 t2 0#usize
  let t4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      all 7#usize
  let (t5, c5) ← gatesGatesInst.«open» c4 t4 0#usize
  let t6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      all 8#usize
  let (t7, c6) ← gatesGatesInst.«open» c5 t6 0#usize
  let t8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire)
      all 9#usize
  let (t9, c7) ← gatesGatesInst.«open» c6 t8 0#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Wire) all { «end» := 6#usize }
  let v1 ←
    alloc.slice.Slice.to_vec gatesGatesInst.coremarkerCopyInst.cloneInst s1
  ok ({ digits := v1, top := (Array.make 4#usize [ t3, t5, t7, t9 ]) }, c7)

/-- [yedoma::lines::mask]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.mask
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) (payload : Slice Clause0_Wire) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire) v
      0#usize
  let count1 ← gatesGatesInst.count c t
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Wire) payload { «end» := 9#usize }
  let distance ←
    alloc.slice.Slice.to_vec gatesGatesInst.coremarkerCopyInst.cloneInst s
  let t1 ← Slice.index_usize payload 10#usize
  let (t2, c1) ← gatesGatesInst.not c t1
  let distance1 ← alloc.vec.Vec.push distance t2
  let t3 ← Slice.index_usize payload 9#usize
  let (t4, c2) ← gatesGatesInst.not c1 t3
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t4 ] : Array Clause0_Wire
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s1 ←
    lift (Array.to_slice
      (Array.make 2#usize [ (distance1, 1023#u32), (ret, 1#u32) ]))
  let (t5, c3) ← lines.line gatesGatesInst c2 code words s1
  let (sum, c4) ← lines.fold_short gatesGatesInst c3 t5 11#usize
  let s2 := alloc.vec.Vec.deref sum
  gates.wires gatesGatesInst c4 s2 count1

/-- [yedoma::lines::mask_constant]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.mask_constant (kind : profile.Kind) : Result Std.U32 := do
  let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq kind profile.Kind.Low
  if b
  then ok 513#u32
  else ok 511#u32

/-- [yedoma::lines::key_bits]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.key_bits
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (code : profile.Code)
  (words : Slice (alloc.vec.Vec Clause0_Wire)) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Wire) v
      0#usize
  let count1 ← gatesGatesInst.count c t
  let s ←
    lift (Array.to_slice
      (Std.Array.empty ((alloc.vec.Vec Clause0_Wire) × Std.U32)))
  let (t1, c1) ← lines.line gatesGatesInst c code words s
  let (sum, c2) ← lines.fold_long gatesGatesInst c1 t1 20#usize
  let s1 := alloc.vec.Vec.deref sum
  gates.wires gatesGatesInst c2 s1 count1

/-- [yedoma::lines::key_constant]:
    Source: 'yedoma/src/lines.rs' -/
def _root_.yedoma.lines.key_constant (code : profile.Code) : Result Std.U32 := do
  let i ← lines.offset code 23#usize
  let i1 ← lines.GAP + mldsa.ring.Q
  let i2 ← 1#u32 <<< 20#i32
  let i3 ← i1 - i2
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← i + i4
  let i6 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i7 ← i5 % i6
  ok (UScalar.cast .U32 i7)

end yedoma
