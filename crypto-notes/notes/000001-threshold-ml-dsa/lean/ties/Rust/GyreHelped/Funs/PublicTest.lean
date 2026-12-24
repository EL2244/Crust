-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::public_test::w1_of]: loop body 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.w1_of_loop.body
  (d_low : Slice Std.U32) (e : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize d_low j
    let i1 ← i % 16#u32
    let i2 ← 32#u32 - i1
    let i3 ← Slice.index_usize e j
    let i4 ← i3 % 16#u32
    let i5 ← i2 - i4
    let i6 ← i5 % 16#u32
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [gyre_helped::public_test::w1_of]: loop 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.w1_of_loop
  (iter : core.ops.range.Range Std.Usize) (d_low : Slice Std.U32)
  (e : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => public_test.w1_of_loop.body d_low e iter1 out1)
    (iter, out)

/-- [gyre_helped::public_test::w1_of]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.w1_of
  (d_low : Slice Std.U32) (e : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len d_low
  let i1 := Slice.len e
  let n ← if i < i1
          then ok (Slice.len d_low)
          else ok (Slice.len e)
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  public_test.w1_of_loop { start := 0#usize, «end» := n } d_low e out

/-- [gyre_helped::public_test::GAMMA2]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.GAMMA2 : Std.I64 := 261888#i64

/-- [gyre_helped::public_test::N2]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.N2 : Std.Usize := 1536#usize

/-- [gyre_helped::public_test::N1]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.N1 : Std.Usize := 1280#usize

/-- [gyre_helped::public_test::well_formed]: loop body 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.well_formed_loop0.body
  (d_low : Slice Std.U32) (w1 : Slice Std.U32) (psi2 : Slice Std.U32)
  (ct0 : Slice Std.I32) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Slice.index_usize d_low j
    if i >= 1024#u32
    then ok (cont (iter1, false))
    else
      let i1 ← Slice.index_usize w1 j
      if i1 >= 16#u32
      then ok (cont (iter1, false))
      else
        let i2 ← Slice.index_usize psi2 j
        if i2 >= mldsa.ring.Q
        then ok (cont (iter1, false))
        else
          let i3 ← Slice.index_usize ct0 j
          let i4 ← lift (IScalar.cast .I32 public_test.GAMMA2)
          let i5 ← -. i4
          if i3 <= i5
          then ok (cont (iter1, false))
          else
            let i6 ← Slice.index_usize ct0 j
            let i7 ← lift (IScalar.cast .I32 public_test.GAMMA2)
            if i6 >= i7
            then ok (cont (iter1, false))
            else ok (cont (iter1, good))

/-- [gyre_helped::public_test::well_formed]: loop 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.well_formed_loop0
  (iter : core.ops.range.Range Std.Usize) (d_low : Slice Std.U32)
  (w1 : Slice Std.U32) (psi2 : Slice Std.U32) (ct0 : Slice Std.I32)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => public_test.well_formed_loop0.body d_low w1 psi2 ct0
      iter1 good1)
    (iter, good)

/-- [gyre_helped::public_test::well_formed]: loop body 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.well_formed_loop1.body
  (psi : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ← Slice.index_usize psi i
    if i1 >= mldsa.ring.Q
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [gyre_helped::public_test::well_formed]: loop 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.well_formed_loop1
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => public_test.well_formed_loop1.body psi iter1 good1)
    (iter, good)

/-- [gyre_helped::public_test::well_formed]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.well_formed
  (d_low : Slice Std.U32) (w1 : Slice Std.U32) (psi : Slice Std.U32)
  (psi2 : Slice Std.U32) (ct0 : Slice Std.I32) :
  Result Bool
  := do
  let i := Slice.len d_low
  let good : Bool ←
    if i = public_test.N2
    then
      let i1 := Slice.len w1
      if i1 = public_test.N2
      then
        let i2 := Slice.len psi
        if i2 = public_test.N1
        then
          let i3 := Slice.len psi2
          if i3 = public_test.N2
          then let i4 := Slice.len ct0
               ok (i4 = public_test.N2)
          else ok false
        else ok false
      else ok false
    else ok false
  if good
  then
    let good1 ←
      public_test.well_formed_loop0
        { start := 0#usize, «end» := public_test.N2 } d_low w1 psi2 ct0 true
    public_test.well_formed_loop1 { start := 0#usize, «end» := public_test.N1 }
      psi good1
  else ok false

/-- [gyre_helped::public_test::offset]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.offset (d_low : Std.U32) : Result Std.I64 := do
  if d_low > 513#u32
  then let i ← lift (UScalar.hcast .I64 d_low)
       i - 1025#i64
  else let i ← lift (UScalar.hcast .I64 d_low)
       i - 1#i64

/-- [gyre_helped::public_test::M2_HIGH]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.M2_HIGH : Std.I64 := 8#i64

/-- [gyre_helped::public_test::M2_LOW]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.M2_LOW : Std.I64 := (-9)#i64

/-- [gyre_helped::public_test::BETA]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.BETA : Std.I64 := 196#i64

/-- [gyre_helped::public_test::LOW]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.public_test.LOW : Result Std.I64 := do
  let i ← public_test.GAMMA2 - public_test.BETA
  i - 1#i64

/-- [gyre_helped::public_test::OMEGA]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.OMEGA : Std.U32 := 55#u32

/-- [gyre_helped::public_test::clauses]: loop body 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.clauses_loop0.body
  (d_low : Slice Std.U32) (w1 : Slice Std.U32) (psi2 : Slice Std.U32)
  (ct0 : Slice Std.I32) (q : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (t1 : Bool) (t2 : Bool) (hints : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool ×
    Std.U32) (Bool × Bool × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t2, hints))
  | some j =>
    let i ← Slice.index_usize d_low j
    let o1 ← public_test.offset i
    let i1 ← Slice.index_usize psi2 j
    let p ← lift (UScalar.hcast .I64 i1)
    let i2 ← 16#i64 * public_test.BETA
    let i3 ← o1 + i2
    let (t11, iter2) ←
      if p < i3
      then ok (false, iter1)
      else
        do
        let i4 ← o1 + q
        let i5 ← 16#i64 * public_test.BETA
        let i6 ← i4 - i5
        let b ← if p >= i6
                then ok false
                else ok t1
        ok (b, iter1)
    let i4 ← Slice.index_usize w1 j
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← p + i5
    let i7 ← i6 / 16#i64
    let v ← i7 - public_test.GAMMA2
    let i8 ← v - public_test.M2_HIGH
    let i9 ← public_test.LOW
    let i10 ← -. i9
    let t21 : Bool ←
      if i8 < i10
      then ok false
      else
        do
        let i11 ← v - public_test.M2_LOW
        let i12 ← public_test.LOW
        if i11 > i12
        then ok false
        else ok t2
    let i11 ← Slice.index_usize ct0 j
    let t0 ← lift (IScalar.cast .I64 i11)
    let i12 ← v - public_test.M2_LOW
    let i13 ← i12 + t0
    if i13 > public_test.GAMMA2
    then let hints1 ← hints + 1#u32
         ok (cont (iter2, t11, t21, hints1))
    else
      let i14 ← v - public_test.M2_HIGH
      let i15 ← i14 + t0
      let i16 ← -. public_test.GAMMA2
      if i15 <= i16
      then let hints1 ← hints + 1#u32
           ok (cont (iter2, t11, t21, hints1))
      else ok (cont (iter2, t11, t21, hints))

/-- [gyre_helped::public_test::clauses]: loop 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.clauses_loop0
  (iter : core.ops.range.Range Std.Usize) (d_low : Slice Std.U32)
  (w1 : Slice Std.U32) (psi2 : Slice Std.U32) (ct0 : Slice Std.I32)
  (q : Std.I64) (t1 : Bool) (t2 : Bool) (hints : Std.U32) :
  Result (Bool × Bool × Std.U32)
  := do
  loop
    (fun (iter1, t11, t21, hints1) => public_test.clauses_loop0.body d_low w1
      psi2 ct0 q iter1 t11 t21 hints1)
    (iter, t1, t2, hints)

/-- [gyre_helped::public_test::clauses]: loop body 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.clauses_loop1.body
  (psi : Slice Std.U32) (q : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (t4 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t4)
  | some i =>
    let i1 ← Slice.index_usize psi i
    let p ← lift (UScalar.hcast .I64 i1)
    let i2 ← 8#i64 * public_test.BETA
    if p < i2
    then ok (cont (iter1, false))
    else
      let i3 ← 8#i64 * public_test.BETA
      let i4 ← q - i3
      if p >= i4
      then ok (cont (iter1, false))
      else ok (cont (iter1, t4))

/-- [gyre_helped::public_test::clauses]: loop 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.clauses_loop1
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32) (q : Std.I64)
  (t4 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, t41) => public_test.clauses_loop1.body psi q iter1 t41)
    (iter, t4)

/-- [gyre_helped::public_test::clauses]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.clauses
  (d_low : Slice Std.U32) (w1 : Slice Std.U32) (psi : Slice Std.U32)
  (psi2 : Slice Std.U32) (ct0 : Slice Std.I32) :
  Result (Array Bool 4#usize)
  := do
  let q ← lift (UScalar.hcast .I64 mldsa.ring.Q)
  let (t1, t2, hints) ←
    public_test.clauses_loop0 { start := 0#usize, «end» := public_test.N2 }
      d_low w1 psi2 ct0 q true true 0#u32
  let t4 ←
    public_test.clauses_loop1 { start := 0#usize, «end» := public_test.N1 } psi
      q true
  ok (Array.make 4#usize [ t1, t2, hints <= public_test.OMEGA, t4 ])

/-- [gyre_helped::public_test::test]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.test
  (d_low : Slice Std.U32) (w1 : Slice Std.U32) (psi : Slice Std.U32)
  (psi2 : Slice Std.U32) (ct0 : Slice Std.I32) :
  Result Bool
  := do
  let b ← public_test.well_formed d_low w1 psi psi2 ct0
  if b
  then
    let c ← public_test.clauses d_low w1 psi psi2 ct0
    let b1 ← Array.index_usize c 0#usize
    if b1
    then
      let b2 ← Array.index_usize c 1#usize
      if b2
      then
        let b3 ← Array.index_usize c 2#usize
        if b3
        then Array.index_usize c 3#usize
        else ok false
      else ok false
    else ok false
  else ok false

/-- [gyre_helped::public_test::GAMMA1]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.GAMMA1 : Std.I64 := 524288#i64

/-- [gyre_helped::public_test::signature]: loop body 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop0.body
  (z : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (zp : Array (Array Std.U32 256#usize) 7#usize) (in_range : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize) × Bool) ((Array (Array Std.U32 256#usize) 7#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (zp, in_range))
  | some i =>
    let i1 ← Slice.index_usize z i
    let v ← lift (IScalar.cast .I64 i1)
    let (iter2, in_range1) ←
      if in_range
      then
        do
        let i2 ← public_test.GAMMA1 - public_test.BETA
        let i3 ← -. i2
        let b : Bool ←
          if v > i3
          then do
               let i4 ← public_test.GAMMA1 - public_test.BETA
               ok (v < i4)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    let i2 ← Slice.index_usize z i
    let i3 ← mldsa.ring.from_signed i2
    let i4 ← i / 256#usize
    let i5 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize zp i4
    let a1 ← Array.update a i5 i3
    let a2 := index_mut_back a1
    ok (cont (iter2, a2, in_range1))

/-- [gyre_helped::public_test::signature]: loop 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I32)
  (zp : Array (Array Std.U32 256#usize) 7#usize) (in_range : Bool) :
  Result ((Array (Array Std.U32 256#usize) 7#usize) × Bool)
  := do
  loop
    (fun (iter1, zp1, in_range1) => public_test.signature_loop0.body z iter1
      zp1 in_range1)
    (iter, zp, in_range)

/-- [gyre_helped::public_test::signature]: loop body 2:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop1_loop0.body
  (t1 : Slice (Array Std.U32 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (shifted : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shifted)
  | some j =>
    let a ← Slice.index_usize t1 r
    let i ← Array.index_usize a j
    let i1 ← i % 1024#u32
    let i2 ← i1 <<< 13#i32
    let a1 ← Array.update shifted j i2
    ok (cont (iter1, a1))

/-- [gyre_helped::public_test::signature]: loop 2:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.U32 256#usize)) (r : Std.Usize)
  (shifted : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, shifted1) => public_test.signature_loop1_loop0.body t1 r iter1
      shifted1)
    (iter, shifted)

/-- [gyre_helped::public_test::signature]: loop body 3:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop1_loop1.body
  (w1 : Slice Std.U32) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (target : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done target)
  | some j =>
    let i ← 256#usize * r
    let i1 ← i + j
    let i2 ← Slice.index_usize w1 i1
    let a ← Array.update target j i2
    ok (cont (iter1, a))

/-- [gyre_helped::public_test::signature]: loop 3:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U32) (r : Std.Usize)
  (target : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, target1) => public_test.signature_loop1_loop1.body w1 r iter1
      target1)
    (iter, target)

/-- [gyre_helped::public_test::signature]: loop body 4:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop1_loop2.body
  (target : Array Std.U32 256#usize) (hinted : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (reached : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reached)
  | some j =>
    let i ← Array.index_usize hinted j
    let i1 ← Array.index_usize target j
    if i != i1
    then ok (cont (iter1, false))
    else ok (cont (iter1, reached))

/-- [gyre_helped::public_test::signature]: loop 4:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (reached : Bool)
  (target : Array Std.U32 256#usize) (hinted : Array Std.U32 256#usize) :
  Result Bool
  := do
  loop
    (fun (iter1, reached1) => public_test.signature_loop1_loop2.body target
      hinted iter1 reached1)
    (iter, reached)

/-- [gyre_helped::public_test::signature]: loop body 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop1.body
  (t1 : Slice (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (w1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize) × (Array (Array Bool 256#usize) 8#usize) × Bool)
    ((Array (Array Bool 256#usize) 8#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, reached))
  | some r =>
    let shifted := Array.repeat 256#usize 0#u32
    let shifted1 ←
      public_test.signature_loop1_loop0
        { start := 0#usize, «end» := 256#usize } t1 r shifted
    let (a, index_mut_back) ← Array.index_mut_usize w r
    let a1 ← mldsa.ring.multiply c shifted1
    let a2 ← mldsa.ring.sub_assign a a1
    let target := Array.repeat 256#usize 0#u32
    let target1 ←
      public_test.signature_loop1_loop1
        { start := 0#usize, «end» := 256#usize } w1 r target
    let w2 := index_mut_back a2
    let a3 ← Array.index_usize w2 r
    let a4 ← mldsa.round.high_bits mldsa.params.Set.MlDsa65 a3
    let a5 ← mldsa.round.differences a4 target1
    let h1 ← Array.update h r a5
    let a6 ← Array.index_usize h1 r
    let a7 ← Array.index_usize w2 r
    let hinted ← mldsa.round.use_hints mldsa.params.Set.MlDsa65 a6 a7
    let reached1 ←
      public_test.signature_loop1_loop2
        { start := 0#usize, «end» := 256#usize } reached target1 hinted
    ok (cont (iter1, w2, h1, reached1))

/-- [gyre_helped::public_test::signature]: loop 1:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop1
  (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (w1 : Slice Std.U32) (w : Array (Array Std.U32 256#usize) 8#usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result ((Array (Array Bool 256#usize) 8#usize) × Bool)
  := do
  loop
    (fun (iter1, w2, h1, reached1) => public_test.signature_loop1.body t1 c w1
      iter1 w2 h1 reached1)
    (iter, w, h, reached)

/-- [gyre_helped::public_test::signature]: loop body 5:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.signature_loop2.body
  (h : Array (Array Bool 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some r =>
    let a ← Array.index_usize h r
    let i ← mldsa.round.weight a
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [gyre_helped::public_test::signature]: loop 5:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.signature_loop2
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 8#usize) (count : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, count1) => public_test.signature_loop2.body h iter1 count1)
    (iter, count)

/-- [gyre_helped::public_test::signature]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.signature
  (a : mldsa.ring.Matrix) (t1 : Slice (Array Std.U32 256#usize))
  (c_tilde : Slice Std.U8) (c : Array Std.U32 256#usize) (z : Slice Std.I32)
  (w1 : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let p ← mldsa.params.Set.params mldsa.params.Set.MlDsa65
  if a.k != p.k
  then ok none
  else
    if a.l != p.l
    then ok none
    else
      let i := Slice.len t1
      if i < p.k
      then ok none
      else
        let i1 := Slice.len z
        if i1 != public_test.N1
        then ok none
        else
          let i2 := Slice.len w1
          if i2 != public_test.N2
          then ok none
          else
            let i3 := Slice.len c_tilde
            if i3 < p.hash
            then ok none
            else
              let a1 := Array.repeat 256#usize 0#u32
              let zp := Array.repeat 7#usize a1
              let (zp1, in_range) ←
                public_test.signature_loop0
                  { start := 0#usize, «end» := public_test.N1 } z zp true
              if in_range
              then
                let a2 := Array.repeat 256#usize 0#u32
                let w := Array.repeat 8#usize a2
                let s ← lift (Array.to_slice zp1)
                let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
                let s2 ← mldsa.ring.Matrix.times a s s1
                let a3 := Array.repeat 256#usize false
                let h := Array.repeat 8#usize a3
                let w2 := to_slice_mut_back s2
                let (h1, reached) ←
                  public_test.signature_loop1
                    { start := 0#usize, «end» := p.k } t1 c w1 w2 h true
                let count ←
                  public_test.signature_loop2
                    { start := 0#usize, «end» := p.k } h1 0#u32
                if reached
                then
                  if count > public_test.OMEGA
                  then ok none
                  else
                    let i4 ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
                    let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
                    let s3 ← lift (Array.to_slice zp1)
                    let s4 ← lift (Array.to_slice h1)
                    let (s5, deref_mut_back) ←
                      lift (alloc.vec.Vec.deref_mut sig)
                    let (b, s6) ←
                      mldsa.encode.sig_encode mldsa.params.Set.MlDsa65 c_tilde
                        s3 s4 s5
                    if b
                    then let sig1 := deref_mut_back s6
                         ok (some sig1)
                    else ok none
                else ok none
              else ok none

/-- [gyre_helped::public_test::Y0]
    Source: 'gyre-helped/src/public_test.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.public_test.Y0 : Std.I64 := 523776#i64

/-- [gyre_helped::public_test::response]: loop body 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.public_test.response_loop.body
  (psi : Slice Std.U32) (m : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Slice.index_usize m i
    let i2 ← i1 % mldsa.ring.Q
    let i3 ← mldsa.ring.centre i2
    let mask ← lift (IScalar.cast .I64 i3)
    let i4 ← Slice.index_usize psi i
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← i5 / 8#i64
    let i7 ← i6 - public_test.Y0
    let i8 ← i7 - mask
    let i9 ← lift (IScalar.cast .I32 i8)
    let z1 ← alloc.vec.Vec.push z i9
    ok (cont (iter1, z1))

/-- [gyre_helped::public_test::response]: loop 0:
    Source: 'gyre-helped/src/public_test.rs' -/
@[rust_loop]
def _root_.gyre_helped.public_test.response_loop
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (m : Slice Std.U32) (z : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, z1) => public_test.response_loop.body psi m iter1 z1)
    (iter, z)

/-- [gyre_helped::public_test::response]:
    Source: 'gyre-helped/src/public_test.rs' -/
def _root_.gyre_helped.public_test.response
  (psi : Slice Std.U32) (m : Slice Std.U32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let i := Slice.len psi
  let i1 := Slice.len m
  let n ← if i < i1
          then ok (Slice.len psi)
          else ok (Slice.len m)
  let z := alloc.vec.Vec.with_capacity Std.I32 n
  public_test.response_loop { start := 0#usize, «end» := n } psi m z

end gyre_helped
