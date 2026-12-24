-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.CoreSrcOption
import Rust.Gyre.Funs.Field
import Rust.Std.Extra.Euclid
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::band::MASK_BITS]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.MASK_BITS : Std.U32 := 15#u32

/-- [gyre::band::MASK2_BITS]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.MASK2_BITS : Std.U32 := 13#u32

/-- [gyre::band::CAP]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.CAP : Std.Usize := 120#usize

/-- [gyre::band::BETA]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.BETA : Std.I64 := 196#i64

/-- [gyre::band::GAMMA2]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.GAMMA2 : Std.I64 := 261888#i64

/-- [gyre::band::SHIFT]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.SHIFT : Std.I64 := 261880#i64

/-- [gyre::band::CENTRE]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible] def _root_.gyre.band.CENTRE : Std.I64 := 523776#i64

/-- [gyre::band::QI]
    Source: 'gyre/src/band.rs' -/
@[global_simps, irreducible]
def _root_.gyre.band.QI : Result Std.I64 := ok (UScalar.hcast .I64 mldsa.ring.Q)

/-- [gyre::band::offset]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.offset (d : Std.U32) : Result Std.I64 := do
  let i ← lift (UScalar.hcast .I64 d)
  let i1 ← lift (UScalar.hcast .I64 d)
  let i2 ← band.QI
  let i3 ← i2 - i1
  let i4 ← i3 / 256#i64
  let i5 ← 256#i64 * i4
  let i6 ← i + i5
  let i7 ← band.QI
  i6 - i7

/-- [gyre::band::inside]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.inside (x : Std.I64) : Result Bool := do
  let i ← 8#i64 * band.BETA
  if i <= x
  then let i1 ← 8#i64 * band.BETA
       let i2 ← band.QI
       let i3 ← i2 - i1
       ok (x < i3)
  else ok false

/-- [gyre::band::verdict]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.verdict
  (d : Std.U32) (w1 : Std.U32) (e : Std.I64) (x : Std.I64) :
  Result (Option Bool)
  := do
  let i ← lift (UScalar.hcast .I64 w1)
  let i1 ← x + i
  let i2 ← core.num.I64.div_euclid i1 16#i64
  let r ← i2 - band.SHIFT
  let o ← band.offset d
  let i3 ← 16#i64 * band.BETA
  let i4 ← o + i3
  if i4 <= x
  then
    let i5 ← band.QI
    let i6 ← o + i5
    let i7 ← 16#i64 * band.BETA
    let i8 ← i6 - i7
    if x < i8
    then
      let i9 ← core.num.I64.abs r
      let i10 ← band.GAMMA2 - band.BETA
      if i9 < i10
      then
        let bottom ←
          if w1 = 0#u32
          then -. band.GAMMA2
          else do
               let i11 ← -. band.GAMMA2
               i11 + 1#i64
        let i11 ← r + e
        if band.GAMMA2 < i11
        then ok (some true)
        else let i12 ← r + e
             ok (some (i12 < bottom))
      else ok none
    else ok none
  else ok none

/-- [gyre::band::{gyre::band::Band}::of]: loop body 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.of_loop0.body
  (psi : Slice Std.U32) (top : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Slice.index_usize psi i
    let v ← lift (UScalar.hcast .I64 i1)
    let i2 ← 8#i64 * top
    let i3 ← v - i2
    let b ← band.inside i3
    if b
    then
      let b1 ← band.inside v
      if b1
      then ok (cont (iter1, z))
      else let z1 ← alloc.vec.Vec.push z i
           ok (cont (iter1, z1))
    else let z1 ← alloc.vec.Vec.push z i
         ok (cont (iter1, z1))

/-- [gyre::band::{gyre::band::Band}::of]: loop 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.of_loop0
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (z : alloc.vec.Vec Std.Usize) (top : Std.I64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, z1) => band.Band.of_loop0.body psi top iter1 z1)
    (iter, z)

/-- [gyre::band::{gyre::band::Band}::of]: loop body 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.of_loop1.body
  (d : Slice Std.U32) (w1 : Slice Std.U32) (e : Slice Std.I64)
  (psi : Slice Std.U32) (top2 : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (r : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some k =>
    let i ← circuit.N1 + k
    let i1 ← Slice.index_usize psi i
    let v ← lift (UScalar.hcast .I64 i1)
    let i2 ← Slice.index_usize d k
    let i3 ← Slice.index_usize w1 k
    let i4 ← Slice.index_usize e k
    let i5 ← 16#i64 * top2
    let i6 ← v - i5
    let least ← band.verdict i2 i3 i4 i6
    let i7 ← Slice.index_usize d k
    let i8 ← Slice.index_usize w1 k
    let i9 ← Slice.index_usize e k
    let greatest ← band.verdict i7 i8 i9 v
    let b := core.option.Option.is_none least
    if b
    then let r1 ← alloc.vec.Vec.push r k
         ok (cont (iter1, r1))
    else
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          core.cmp.PartialEqBool) least greatest
      if b1
      then let r1 ← alloc.vec.Vec.push r k
           ok (cont (iter1, r1))
      else ok (cont (iter1, r))

/-- [gyre::band::{gyre::band::Band}::of]: loop 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.of_loop1
  (iter : core.ops.range.Range Std.Usize) (d : Slice Std.U32)
  (w1 : Slice Std.U32) (e : Slice Std.I64) (psi : Slice Std.U32)
  (r : alloc.vec.Vec Std.Usize) (top2 : Std.I64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, r1) => band.Band.of_loop1.body d w1 e psi top2 iter1 r1)
    (iter, r)

/-- [gyre::band::{gyre::band::Band}::of]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.of
  (d : Slice Std.U32) (w1 : Slice Std.U32) (e : Slice Std.I64)
  (psi : Slice Std.U32) :
  Result band.Band
  := do
  let i ← 1#i64 <<< band.MASK_BITS
  let top ← i - 1#i64
  let i1 ← 1#i64 <<< band.MASK2_BITS
  let top2 ← i1 - 1#i64
  let z ←
    band.Band.of_loop0 { start := 0#usize, «end» := circuit.N1 } psi
      (alloc.vec.Vec.new Std.Usize) top
  let r ←
    band.Band.of_loop1 { start := 0#usize, «end» := circuit.N2 } d w1 e psi
      (alloc.vec.Vec.new Std.Usize) top2
  ok { z, r }

/-- [gyre::band::{gyre::band::Band}::len]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.len (self : band.Band) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.z
  let i1 := alloc.vec.Vec.len self.r
  i + i1

/-- [gyre::band::{gyre::band::Band}::is_empty]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.is_empty (self : band.Band) : Result Bool := do
  let i ← band.Band.len self
  ok (i = 0#usize)

/-- [gyre::band::{gyre::band::Band}::opens]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.opens (self : band.Band) : Result Bool := do
  let i ← band.Band.len self
  ok (i <= band.CAP)

/-- [gyre::band::{gyre::band::Band}::shares]: loop body 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.shares_loop0.body
  (v : alloc.vec.Vec Std.Usize) (m : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← Slice.index_usize m i1
    let v1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, v1))

/-- [gyre::band::{gyre::band::Band}::shares]: loop 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.shares_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (m : Slice Std.U32) (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => band.Band.shares_loop0.body v m iter1 out1)
    (iter, out)

/-- [gyre::band::{gyre::band::Band}::shares]: loop body 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.shares_loop1.body
  (v : alloc.vec.Vec Std.Usize) (m2 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i1 ← Slice.index_usize m2 i
    let v1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, v1))

/-- [gyre::band::{gyre::band::Band}::shares]: loop 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.shares_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (m2 : Slice Std.U32) (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => band.Band.shares_loop1.body v m2 iter1 out1)
    (iter, out)

/-- [gyre::band::{gyre::band::Band}::shares]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.shares
  (self : band.Band) (m : Slice Std.U32) (m2 : Slice Std.U32) :
  Result field.Shares
  := do
  let i ← band.Band.len self
  let out ← field.Shares.with_room i
  let i1 := alloc.vec.Vec.len self.z
  let out1 ←
    band.Band.shares_loop0 { start := 0#usize, «end» := i1 } self.z m out
  let i2 := alloc.vec.Vec.len self.r
  band.Band.shares_loop1 { start := 0#usize, «end» := i2 } self.r m2 out1

/-- [gyre::band::{gyre::band::Band}::accepts]: loop body 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.accepts_loop0.body
  (v : alloc.vec.Vec Std.Usize) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (masks : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let i1 ← Slice.index_usize opened i
    let i2 ← 1#u32 <<< band.MASK_BITS
    let value ← i1 % i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        masks i3
    let masks1 := index_mut_back value
    ok (cont (iter1, masks1))

/-- [gyre::band::{gyre::band::Band}::accepts]: loop 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.accepts_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (opened : Slice Std.U32) (masks : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, masks1) => band.Band.accepts_loop0.body v opened iter1 masks1)
    (iter, masks)

/-- [gyre::band::{gyre::band::Band}::accepts]: loop body 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.accepts_loop1.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some k =>
    let i := alloc.vec.Vec.len v
    let i1 ← i + k
    let i2 ← Slice.index_usize opened i1
    let i3 ← 1#u32 <<< band.MASK2_BITS
    let value ← i2 % i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k
    let i5 ← circuit.N1 + i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        masks i5
    let masks1 := index_mut_back value
    ok (cont (iter1, masks1))

/-- [gyre::band::{gyre::band::Band}::accepts]: loop 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.accepts_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (opened : Slice Std.U32)
  (masks : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, masks1) => band.Band.accepts_loop1.body v v1 opened iter1
      masks1)
    (iter, masks)

/-- [gyre::band::{gyre::band::Band}::accepts]: loop body 2:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.accepts_loop2.body
  (psi : Slice Std.U32) (masks : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    if ok1
    then
      let i1 ← Slice.index_usize psi i
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          masks i
      let i3 ← mldsa.ring.mul 8#u32 i2
      let i4 ← mldsa.ring.sub i1 i3
      let i5 ← lift (UScalar.hcast .I64 i4)
      let ok2 ← band.inside i5
      ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [gyre::band::{gyre::band::Band}::accepts]: loop 2:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.accepts_loop2
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (masks : alloc.vec.Vec Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => band.Band.accepts_loop2.body psi masks iter1 ok2)
    (iter, ok1)

/-- [gyre::band::{gyre::band::Band}::accepts]: loop body 3:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.Band.accepts_loop3.body
  (d : Slice Std.U32) (w1 : Slice Std.U32) (e : Slice Std.I64)
  (psi : Slice Std.U32) (masks : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (hints : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I32) (Bool
    × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, hints))
  | some k =>
    let i ← circuit.N1 + k
    let i1 ← Slice.index_usize psi i
    let i2 ← circuit.N1 + k
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) masks
        i2
    let i4 ← mldsa.ring.mul 16#u32 i3
    let i5 ← mldsa.ring.sub i1 i4
    let x ← lift (UScalar.hcast .I64 i5)
    let i6 ← Slice.index_usize d k
    let i7 ← Slice.index_usize w1 k
    let i8 ← Slice.index_usize e k
    let o1 ← band.verdict i6 i7 i8 x
    match o1 with
    | none => ok (cont (iter1, false, hints))
    | some b =>
      if b
      then let hints1 ← hints + 1#i32
           ok (cont (iter1, ok1, hints1))
      else ok (cont (iter1, ok1, hints))

/-- [gyre::band::{gyre::band::Band}::accepts]: loop 3:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.Band.accepts_loop3
  (iter : core.ops.range.Range Std.Usize) (d : Slice Std.U32)
  (w1 : Slice Std.U32) (e : Slice Std.I64) (psi : Slice Std.U32)
  (masks : alloc.vec.Vec Std.U32) (ok1 : Bool) (hints : Std.I32) :
  Result (Bool × Std.I32)
  := do
  loop
    (fun (iter1, ok2, hints1) => band.Band.accepts_loop3.body d w1 e psi masks
      iter1 ok2 hints1)
    (iter, ok1, hints)

/-- [gyre::band::{gyre::band::Band}::accepts]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.Band.accepts
  (self : band.Band) (d : Slice Std.U32) (w1 : Slice Std.U32)
  (e : Slice Std.I64) (psi : Slice Std.U32) (opened : Slice Std.U32) :
  Result Bool
  := do
  let i := Slice.len opened
  let i1 ← band.Band.len self
  if i != i1
  then ok false
  else
    let i2 ← circuit.N1 + circuit.N2
    let masks ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
    let i3 := alloc.vec.Vec.len self.z
    let masks1 ←
      band.Band.accepts_loop0 { start := 0#usize, «end» := i3 } self.z opened
        masks
    let i4 := alloc.vec.Vec.len self.r
    let masks2 ←
      band.Band.accepts_loop1 { start := 0#usize, «end» := i4 } self.z 
        self.r opened masks1
    let ok1 ←
      band.Band.accepts_loop2 { start := 0#usize, «end» := circuit.N1 } psi
        masks2 true
    let (ok2, hints) ←
      band.Band.accepts_loop3 { start := 0#usize, «end» := circuit.N2 } d w1 e
        psi masks2 ok1 0#i32
    if ok2
    then ok (hints <= 55#i32)
    else ok false

/-- [gyre::band::masked]: loop body 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.masked_loop0.body
  (m : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (responses : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done responses)
  | some i =>
    let i1 ← Slice.index_usize responses i
    let i2 ← Slice.index_usize m i
    let i3 ← mldsa.ring.mul 8#u32 i2
    let i4 ← mldsa.ring.add i1 i3
    let s ← Slice.update responses i i4
    ok (cont (iter1, s))

/-- [gyre::band::masked]: loop 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.masked_loop0
  (iter : core.ops.range.Range Std.Usize) (responses : Slice Std.U32)
  (m : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, responses1) => band.masked_loop0.body m iter1 responses1)
    (iter, responses)

/-- [gyre::band::masked]: loop body 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.masked_loop1.body
  (m2 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (responses : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done responses)
  | some k =>
    let i ← circuit.N1 + k
    let i1 ← Slice.index_usize responses i
    let i2 ← Slice.index_usize m2 k
    let i3 ← mldsa.ring.mul 16#u32 i2
    let i4 ← mldsa.ring.add i1 i3
    let i5 ← circuit.N1 + k
    let s ← Slice.update responses i5 i4
    ok (cont (iter1, s))

/-- [gyre::band::masked]: loop 1:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.masked_loop1
  (iter : core.ops.range.Range Std.Usize) (responses : Slice Std.U32)
  (m2 : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, responses1) => band.masked_loop1.body m2 iter1 responses1)
    (iter, responses)

/-- [gyre::band::masked]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.masked
  (responses : Slice Std.U32) (m : Slice Std.U32) (m2 : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let responses1 ←
    band.masked_loop0 { start := 0#usize, «end» := circuit.N1 } responses m
  band.masked_loop1 { start := 0#usize, «end» := circuit.N2 } responses1 m2

/-- [gyre::band::response]: loop body 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop_body]
def _root_.gyre.band.response_loop.body
  (psi : Slice Std.U32) (m : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Slice.index_usize psi i
    let i2 ← Slice.index_usize m i
    let i3 ← 1#u32 <<< band.MASK_BITS
    let i4 ← i2 % i3
    let i5 ← mldsa.ring.mul 8#u32 i4
    let i6 ← mldsa.ring.sub i1 i5
    let unmasked ← lift (UScalar.hcast .I64 i6)
    let i7 ← unmasked / 8#i64
    let i8 ← i7 - band.CENTRE
    let i9 ← band.QI
    let i10 ← core.num.I64.rem_euclid i8 i9
    let i11 ← lift (IScalar.hcast .U32 i10)
    let z1 ← alloc.vec.Vec.push z i11
    ok (cont (iter1, z1))

/-- [gyre::band::response]: loop 0:
    Source: 'gyre/src/band.rs' -/
@[rust_loop]
def _root_.gyre.band.response_loop
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (m : Slice Std.U32) (z : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, z1) => band.response_loop.body psi m iter1 z1)
    (iter, z)

/-- [gyre::band::response]:
    Source: 'gyre/src/band.rs' -/
def _root_.gyre.band.response
  (psi : Slice Std.U32) (m : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let z := alloc.vec.Vec.with_capacity Std.U32 circuit.N1
  band.response_loop { start := 0#usize, «end» := circuit.N1 } psi m z

end gyre
