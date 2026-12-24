-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.Program
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::term]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.term_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  (v : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) v1 i
    let f2 ← moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul f f1
    let sum1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::term]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.term_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  (v : alloc.vec.Vec moulin_core.field.F3) (sum : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, sum1) => mac.Opening.term_loop.body s v iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::term]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.term
  (self : mac.Opening) (r : Std.Usize) (y : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  let i ← r * self.rows.width
  let i1 ← r + 1#usize
  let i2 ← i1 * self.rows.width
  let sum ←
    mac.Opening.term_loop { start := i, «end» := i2 } self.rows.macs
      self.factors moulin_core.field.F3.ZERO
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.F3) self.public r
  let f1 ← moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub y f
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) self.rows.keys
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.F3) v r
  let f3 ← moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul f1 f2
  moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub sum f3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::rows]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.impl.rows (self : mac.Opening) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.public)

/-- [moulin_mpc::mac::KEYS]
    Source: 'moulin/mpc/src/mac.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.mac.KEYS : Std.Usize := 3#usize

/-- [moulin_mpc::mac::element]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.element
  (values : Slice moulin_core.field.Fp) (i : Std.Usize) :
  Result moulin_core.field.F3
  := do
  let i1 ← mac.KEYS * i
  let f ← Slice.index_usize values i1
  let i2 ← mac.KEYS * i
  let i3 ← i2 + 1#usize
  let f1 ← Slice.index_usize values i3
  let i4 ← mac.KEYS * i
  let i5 ← i4 + 2#usize
  let f2 ← Slice.index_usize values i5
  ok (Array.make 3#usize [ f, f1, f2 ])

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::terms]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.terms_loop.body
  (self : mac.Opening) (returned : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let f ← mac.element returned r
    let f1 ← mac.Opening.term self r f
    let sum1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add sum f1
    ok (cont (iter1, sum1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::terms]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : mac.Opening)
  (returned : Slice moulin_core.field.Fp) (sum : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, sum1) => mac.Opening.terms_loop.body self returned iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::terms]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.terms
  (self : mac.Opening) (returned : Slice moulin_core.field.Fp) :
  Result moulin_core.field.F3
  := do
  let i ← mac.Opening.impl.rows self
  mac.Opening.terms_loop { start := 0#usize, «end» := i } self returned
    moulin_core.field.F3.ZERO

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::zero_terms]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.zero_terms_loop.body
  (self : mac.Opening) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let f ← mac.Opening.term self r moulin_core.field.F3.ZERO
    let sum1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add sum f
    ok (cont (iter1, sum1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::zero_terms]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.zero_terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : mac.Opening)
  (sum : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, sum1) => mac.Opening.zero_terms_loop.body self iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::zero_terms]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.zero_terms
  (self : mac.Opening) : Result moulin_core.field.F3 := do
  let i ← mac.Opening.impl.rows self
  mac.Opening.zero_terms_loop { start := 0#usize, «end» := i } self
    moulin_core.field.F3.ZERO

/-- [moulin_mpc::mac::check_share]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.check_share_loop.body
  (sets : alloc.vec.Vec (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp)))
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (mac.Opening ×
        (alloc.vec.Vec moulin_core.field.Fp))) sets i
    let b ← alloc.vec.Vec.is_empty Global v
    let f ←
      if b
      then
        do
        let (o1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) sets i
        mac.Opening.zero_terms o1
      else
        do
        let (o1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) sets i
        let (_, v1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) sets i
        let s := alloc.vec.Vec.deref v1
        mac.Opening.terms o1 s
    let sum1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add sum f
    ok (cont (iter1, sum1))

/-- [moulin_mpc::mac::check_share]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.check_share_loop
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp)))
  (sum : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, sum1) => mac.check_share_loop.body sets iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::mac::check_share]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.check_share
  (sets : alloc.vec.Vec (mac.Opening × (alloc.vec.Vec moulin_core.field.Fp))) :
  Result (moulin_core.secret.Secret (Array moulin_core.field.Fp 3#usize))
  := do
  let i := alloc.vec.Vec.len sets
  let sum ←
    mac.check_share_loop { start := 0#usize, «end» := i } sets
      moulin_core.field.F3.ZERO
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 3#usize
    (zeroize.Zeroize.Blanket
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sum

/-- [moulin_mpc::mac::MASKS]
    Source: 'moulin/mpc/src/mac.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.mac.MASKS : Std.Usize := 3#usize

/-- [moulin_mpc::mac::NONE]
    Source: 'moulin/mpc/src/mac.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.mac.NONE : Std.U32 := core.num.U32.MAX

/-- [moulin_mpc::mac::{impl core::clone::Clone for moulin_mpc::mac::Stacks}::clone]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.Insts.CoreCloneClone.clone
  (self : mac.Stacks) : Result mac.Stacks := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.first
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.masks
  ok { first := v, masks := v1 }

/-- Trait implementation: [moulin_mpc::mac::{impl core::clone::Clone for moulin_mpc::mac::Stacks}]
    Source: 'moulin/mpc/src/mac.rs' -/
@[reducible]
def _root_.moulin_mpc.mac.Stacks.Insts.CoreCloneClone : core.clone.Clone mac.Stacks := {
  clone := mac.Stacks.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::new]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Stacks.new_loop.body
  (masks : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some s =>
    let first1 ← alloc.vec.Vec.push first «at»
    let i ← Slice.index_usize masks s
    let i1 ← mac.KEYS + i
    let at1 ← «at» + i1
    ok (cont (iter1, first1, at1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::new]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Stacks.new_loop
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.Usize)
  (first : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, first1, at1) => mac.Stacks.new_loop.body masks iter1 first1
      at1)
    (iter, first, «at»)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::new]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.new (masks : Slice Std.Usize) : Result mac.Stacks := do
  let i := Slice.len masks
  let first := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len masks
  let first1 ←
    mac.Stacks.new_loop { start := 0#usize, «end» := i1 } masks first 0#usize
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize masks
  ok { first := first1, masks := v }

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::count]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.count (self : mac.Stacks) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.first)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::ciphertexts]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.ciphertexts (self : mac.Stacks) : Result Std.Usize := do
  let i ← mac.Stacks.count self
  let last ← i - 1#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first last
  let i2 ← i1 + mac.KEYS
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.masks last
  i2 + i3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::first]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.impl.first
  (self : mac.Stacks) (s : Std.Usize) : Result Std.Usize := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.first s

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::masks_at]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.masks_at
  (self : mac.Stacks) (place : Std.Usize) : Result Std.Usize := do
  let i ← place / layout.SLOTS
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.masks i

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::key]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.key
  (self : mac.Stacks) (place : Std.Usize) (l : Std.Usize) :
  Result Std.Usize
  := do
  let i ← place / layout.SLOTS
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first i
  let i2 ← i1 + l
  let i3 ← layout.SLOTS * i2
  let i4 ← place % layout.SLOTS
  i3 + i4

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::mask]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.mask
  (self : mac.Stacks) (place : Std.Usize) (g : Std.Usize) :
  Result Std.Usize
  := do
  let i ← place / layout.SLOTS
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first i
  let i2 ← i1 + mac.KEYS
  let i3 ← i2 + g
  let i4 ← layout.SLOTS * i3
  let i5 ← place % layout.SLOTS
  i4 + i5

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::pairs]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Stacks.pairs_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some gl =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let i1 ← gl % mac.KEYS
    let i2 ← i + i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let i4 ← i3 + mac.KEYS
    let i5 ← gl / mac.KEYS
    let i6 ← i4 + i5
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i6 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::pairs]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Stacks.pairs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) (s : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => mac.Stacks.pairs_loop0_loop0.body v s iter1 pairs1)
    (iter, pairs)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::pairs]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Stacks.pairs_loop0.body
  (self : mac.Stacks) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.masks s
    let i1 ← i * mac.KEYS
    let pairs1 ←
      mac.Stacks.pairs_loop0_loop0 { start := 0#usize, «end» := i1 } 
        self.first pairs s
    ok (cont (iter1, pairs1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::pairs]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Stacks.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) (self : mac.Stacks)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => mac.Stacks.pairs_loop0.body self iter1 pairs1)
    (iter, pairs)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Stacks}::pairs]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Stacks.pairs
  (self : mac.Stacks) : Result (alloc.vec.Vec (Array Std.Usize 2#usize)) := do
  let i ← mac.Stacks.count self
  mac.Stacks.pairs_loop0 { start := 0#usize, «end» := i } self
    (alloc.vec.Vec.new (Array Std.Usize 2#usize))

/-- [moulin_mpc::mac::{impl core::clone::Clone for moulin_mpc::mac::Placed}::clone]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.Insts.CoreCloneClone.clone
  (self : mac.Placed) : Result mac.Placed := do
  let s ← mac.Stacks.Insts.CoreCloneClone.clone self.stacks
  let i ← lift (core.clone.impls.CloneUsize.clone self.rows)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.masks)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.places
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.starts
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.links
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.carried
  ok
    {
      «stacks» := s,
      rows := i,
      masks := i1,
      places := v,
      starts := v1,
      links := v2,
      carried := v3
    }

/-- Trait implementation: [moulin_mpc::mac::{impl core::clone::Clone for moulin_mpc::mac::Placed}]
    Source: 'moulin/mpc/src/mac.rs' -/
@[reducible]
def _root_.moulin_mpc.mac.Placed.Insts.CoreCloneClone : core.clone.Clone mac.Placed := {
  clone := mac.Placed.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::new]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.new_loop.body
  («stacks» : mac.Stacks) (places : alloc.vec.Vec Std.U32) (masks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (starts : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (starts, «at»))
  | some _ =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        places «at»
    let i1 ← lift (UScalar.cast .Usize i)
    let c ← mac.Stacks.masks_at «stacks» i1
    let i2 ← core.num.Usize.div_ceil masks c
    let at1 ← «at» + i2
    let i3 ← lift (UScalar.cast .U32 at1)
    let starts1 ← alloc.vec.Vec.push starts i3
    ok (cont (iter1, starts1, at1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::new]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.new_loop
  (iter : core.ops.range.Range Std.Usize) («stacks» : mac.Stacks)
  (places : alloc.vec.Vec Std.U32) (masks : Std.Usize)
  (starts : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, starts1, at1) => mac.Placed.new_loop.body «stacks» places
      masks iter1 starts1 at1)
    (iter, starts, «at»)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::new]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.new
  («stacks» : mac.Stacks) (places : alloc.vec.Vec Std.U32) (rows : Std.Usize)
  (masks : Std.Usize) :
  Result mac.Placed
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u32 ] : Array Std.U32
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (starts, «at») ←
    mac.Placed.new_loop { start := 0#usize, «end» := rows } «stacks» places
      masks ret 0#usize
  let i := alloc.vec.Vec.len places
  massert («at» = i)
  let links ← alloc.vec.from_elem core.clone.CloneU32 mac.NONE «at»
  let i1 ← rows * masks
  let carried ← alloc.vec.from_elem core.clone.CloneU32 mac.NONE i1
  let s ← mac.Stacks.Insts.CoreCloneClone.clone «stacks»
  ok { «stacks» := s, rows, masks, places, starts, links, carried }

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::rows]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.impl.rows (self : mac.Placed) : Result Std.Usize := do
  ok self.rows

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::masks]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.impl.masks (self : mac.Placed) : Result Std.Usize := do
  ok self.masks

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::width]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.width
  (self : mac.Placed) (r : Std.Usize) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.starts r
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.places i1
  let i3 ← lift (UScalar.cast .Usize i2)
  mac.Stacks.masks_at self.stacks i3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::slot]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.slot
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.starts r
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← mac.Placed.width self r
  let i3 ← k / i2
  i1 + i3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::place]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.place
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let i ← mac.Placed.slot self r k
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.places i
  ok (UScalar.cast .Usize i1)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::mask]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.mask
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result program.Wire
  := do
  let i ← mac.Placed.place self r k
  let i1 ← mac.Placed.width self r
  let i2 ← k % i1
  let i3 ← mac.Stacks.mask self.stacks i i2
  program.Wire.slot i3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::key]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.key
  (self : mac.Placed) (r : Std.Usize) (l : Std.Usize) :
  Result program.Wire
  := do
  let i ← mac.Placed.place self r 0#usize
  let i1 ← mac.Stacks.key self.stacks i l
  program.Wire.slot i1

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::key_beside]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.key_beside
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) (l : Std.Usize) :
  Result program.Wire
  := do
  let i ← mac.Placed.place self r k
  let i1 ← mac.Stacks.key self.stacks i l
  program.Wire.slot i1

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::first_key]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.first_key
  (self : mac.Placed) (program1 : program.Program) :
  Result (program.Wires × program.Program)
  := do
  let w ← mac.Placed.key self 0#usize 0#usize
  let w1 ← mac.Placed.key self 0#usize 1#usize
  let w2 ← mac.Placed.key self 0#usize 2#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ w, w1, w2 ]))
  program.Program.list program1 s

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::held]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.held
  (self : mac.Placed) (program1 : program.Program) (r : Std.Usize)
  (k : Std.Usize) (l : Std.Usize) :
  Result program.Wire
  := do
  let w ← mac.Placed.key_beside self r k l
  let i ← lift (UScalar.cast .Usize w)
  let w1 ← mac.Placed.mask self r k
  let i1 ← lift (UScalar.cast .Usize w1)
  let i2 ← layout.Layout.product program1.layout i i1
  program.Wire.slot i2

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::link]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.link
  (self : mac.Placed) (program1 : program.Program) (r : Std.Usize)
  (k : Std.Usize) (l : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← mac.Placed.width self r
  if k < i
  then ok moulin_core.field.Fp.ZERO
  else
    let i1 ← mac.Placed.slot self r k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.links i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← i3 + l
    program.Program.opened program1 i4

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carried_at]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.carried_at
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let i ← r * self.masks
  let i1 ← i + k
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.carried i1
  ok (UScalar.cast .Usize i2)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::tie]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.tie
  (self : mac.Placed) (program1 : program.Program) (r : Std.Usize)
  (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← r * self.masks
  let i1 ← i + k
  let «at» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.carried i1
  if «at» = mac.NONE
  then ok moulin_core.field.Fp.ZERO
  else
    let i2 ← lift (UScalar.cast .Usize «at»)
    program.Program.opened program1 i2

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::times_key]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.times_key_loop.body
  (s : mac.Stacks) (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (program1 : program.Program) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec program.Wire)
  (masks : alloc.vec.Vec program.Wire)
  (links : alloc.vec.Vec moulin_core.field.Fp)
  (ties : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fp))
    ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, masks, links, ties))
  | some k =>
    let w ←
      mac.Placed.held
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 0#usize k l
    let held1 ← alloc.vec.Vec.push held w
    let w1 ←
      mac.Placed.mask
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } 0#usize k
    let masks1 ← alloc.vec.Vec.push masks w1
    let f ←
      mac.Placed.link
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 0#usize k l
    let links1 ← alloc.vec.Vec.push links f
    let f1 ←
      mac.Placed.tie
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 0#usize k
    let ties1 ← alloc.vec.Vec.push ties f1
    ok (cont (iter1, held1, masks1, links1, ties1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::times_key]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.times_key_loop
  (iter : core.ops.range.Range Std.Usize) (s : mac.Stacks) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (program1 : program.Program) (l : Std.Usize)
  (held : alloc.vec.Vec program.Wire) (masks : alloc.vec.Vec program.Wire)
  (links : alloc.vec.Vec moulin_core.field.Fp)
  (ties : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, held1, masks1, links1, ties1) =>
      mac.Placed.times_key_loop.body s i i1 v v1 v2 v3 program1 l iter1 held1
      masks1 links1 ties1)
    (iter, held, masks, links, ties)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::times_key]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.times_key
  (self : mac.Placed) (program1 : program.Program) (l : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let (held, masks, links, ties) ←
    mac.Placed.times_key_loop { start := 0#usize, «end» := self.masks }
      self.stacks self.rows self.masks self.places self.starts self.links
      self.carried program1 l (alloc.vec.Vec.new program.Wire)
      (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new moulin_core.field.Fp)
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let s := alloc.vec.Vec.deref links
  let (links1, program2) ← program.Program.store program1 s
  let s1 := alloc.vec.Vec.deref ties
  let (ties1, program3) ← program.Program.store program2 s1
  let s2 := alloc.vec.Vec.deref held
  let (held1, program4) ← program.Program.list program3 s2
  let s3 := alloc.vec.Vec.deref masks
  let (masks1, program5) ← program.Program.list program4 s3
  let f ← program.Factor.ONE
  let f1 ← program.Factor.stored moulin_core.field.Fp.ONE links1
  let w ← mac.Placed.key self 0#usize l
  let w1 ← program.Wires.repeat w self.masks
  let f2 ← program.Factor.stored moulin_core.field.Fp.ONE ties1
  let s4 ←
    lift (Array.to_slice
      (Array.make 3#usize [
        ({ wires := held1, factor := f } : program.Input),
        ({ wires := masks1, factor := f1 } : program.Input),
        ({ wires := w1, factor := f2 } : program.Input)
        ]))
  program.Program.lanes program5 s4

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::note]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.note
  (self : mac.Placed) (r : Std.Usize) (k : Std.Usize) («at» : Std.Usize) :
  Result mac.Placed
  := do
  let i ← r * self.masks
  let i1 ← i + k
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.carried i1
  let i2 ← lift (UScalar.cast .U32 «at»)
  let v := index_mut_back i2
  ok { self with carried := v }

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::column]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.column_loop.body
  (s : mac.Stacks) (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some r =>
    let w ←
      mac.Placed.mask
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } r k
    let slots1 ← alloc.vec.Vec.push slots w
    ok (cont (iter1, slots1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::column]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.column_loop
  (iter : core.ops.range.Range Std.Usize) (s : mac.Stacks) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (slots : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, slots1) => mac.Placed.column_loop.body s i i1 v v1 v2 v3 k
      iter1 slots1)
    (iter, slots)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::column]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.column
  (self : mac.Placed) (program1 : program.Program) (first : Std.Usize)
  (k : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← self.rows - first
  let slots := alloc.vec.Vec.with_capacity program.Wire i
  let slots1 ←
    mac.Placed.column_loop { start := first, «end» := self.rows } self.stacks
      self.rows self.masks self.places self.starts self.links self.carried k
      slots
  let s := alloc.vec.Vec.deref slots1
  program.Program.list program1 s

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_from]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_from_loop.body
  (first : Std.Usize) («at» : program.Opened)
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mac.Placed)
    mac.Placed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let i ← «at».first + r
    let i1 ← i - first
    let self1 ← mac.Placed.note self r 0#usize i1
    ok (cont (iter1, self1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_from]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_from_loop
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (first : Std.Usize) («at» : program.Opened) :
  Result mac.Placed
  := do
  loop
    (fun (iter1, self1) => mac.Placed.carry_from_loop.body first «at» iter1
      self1)
    (iter, self)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_from]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.carry_from
  (self : mac.Placed) (program1 : program.Program) (first : Std.Usize)
  (values : program.Wires) :
  Result (mac.Placed × program.Program)
  := do
  let (masks, program2) ← mac.Placed.column self program1 first 0#usize
  let («at», program3) ← program.Program.open_masked program2 values masks
  let self1 ←
    mac.Placed.carry_from_loop { start := first, «end» := self.rows } self
      first «at»
  ok (self1, program3)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_row]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_in_row_loop0.body
  (self : mac.Placed) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some k =>
    let i ← first + k
    let w ← mac.Placed.mask self 0#usize i
    let slots1 ← alloc.vec.Vec.push slots w
    ok (cont (iter1, slots1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_row]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_in_row_loop0
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (first : Std.Usize) (slots : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, slots1) => mac.Placed.carry_in_row_loop0.body self first iter1
      slots1)
    (iter, slots)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_row]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_in_row_loop1.body
  (first : Std.Usize) («at» : program.Opened)
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mac.Placed)
    mac.Placed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← first + k
    let i1 ← «at».first + k
    let self1 ← mac.Placed.note self 0#usize i i1
    ok (cont (iter1, self1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_row]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_in_row_loop1
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (first : Std.Usize) («at» : program.Opened) :
  Result mac.Placed
  := do
  loop
    (fun (iter1, self1) => mac.Placed.carry_in_row_loop1.body first «at» iter1
      self1)
    (iter, self)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_row]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.carry_in_row
  (self : mac.Placed) (program1 : program.Program) (first : Std.Usize)
  (values : program.Wires) :
  Result (mac.Placed × program.Program)
  := do
  let i ← program.Wires.impl.len values
  let slots := alloc.vec.Vec.with_capacity program.Wire i
  let i1 ← program.Wires.impl.len values
  let slots1 ←
    mac.Placed.carry_in_row_loop0 { start := 0#usize, «end» := i1 } self first
      slots
  let s := alloc.vec.Vec.deref slots1
  let (masks, program2) ← program.Program.list program1 s
  let («at», program3) ← program.Program.open_masked program2 values masks
  let i2 ← program.Wires.impl.len values
  let self1 ←
    mac.Placed.carry_in_row_loop1 { start := 0#usize, «end» := i2 } self first
      «at»
  ok (self1, program3)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop0.body
  (self : mac.Placed) (first : Std.Usize) (values : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (masked : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wires)) (program.Program × (alloc.vec.Vec
    program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, masked))
  | some j =>
    let i ← first + j
    let (masks, program2) ← mac.Placed.column self program1 0#usize i
    let w ← Slice.index_usize values j
    let (w1, program3) ← program.Program.less_masks program2 w masks
    let masked1 ← alloc.vec.Vec.push masked w1
    ok (cont (iter1, program3, masked1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (program1 : program.Program) (first : Std.Usize)
  (values : Slice program.Wires) (masked : alloc.vec.Vec program.Wires) :
  Result (program.Program × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, program2, masked1) => mac.Placed.carry_in_rows_loop0.body self
      first values iter1 program2 masked1)
    (iter, program1, masked)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop body 2:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop1_loop0.body
  (first : Std.Usize) («at» : program.Opened) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mac.Placed)
    (mac.Placed × program.Opened))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at»))
  | some j =>
    let i ← first + j
    let i1 ← «at».step * r
    let i2 ← «at».first + i1
    let i3 ← i2 + j
    let self1 ← mac.Placed.note self r i i3
    ok (cont (iter1, self1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop 2:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (first : Std.Usize) («at» : program.Opened) (r : Std.Usize) :
  Result (mac.Placed × program.Opened)
  := do
  loop
    (fun (iter1, self1) => mac.Placed.carry_in_rows_loop1_loop0.body first «at»
      r iter1 self1)
    (iter, self)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop1.body
  (first : Std.Usize) (values : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  («at» : program.Opened) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mac.Placed ×
    program.Opened) mac.Placed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let i := Slice.len values
    let (self1, at1) ←
      mac.Placed.carry_in_rows_loop1_loop0 { start := 0#usize, «end» := i }
        self first «at» r
    ok (cont (iter1, self1, at1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.carry_in_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (self : mac.Placed)
  (first : Std.Usize) (values : Slice program.Wires) («at» : program.Opened) :
  Result mac.Placed
  := do
  loop
    (fun (iter1, self1, at1) => mac.Placed.carry_in_rows_loop1.body first
      values iter1 self1 at1)
    (iter, self, «at»)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::carry_in_rows]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.carry_in_rows
  (self : mac.Placed) (program1 : program.Program) (first : Std.Usize)
  (values : Slice program.Wires) :
  Result (mac.Placed × program.Program)
  := do
  let i := Slice.len values
  let masked := alloc.vec.Vec.with_capacity program.Wires i
  let i1 := Slice.len values
  let (program2, masked1) ←
    mac.Placed.carry_in_rows_loop0 { start := 0#usize, «end» := i1 } self
      program1 first values masked
  let s := alloc.vec.Vec.deref masked1
  let («at», program3) ← program.Program.open_zipped program2 s
  let self1 ←
    mac.Placed.carry_in_rows_loop1 { start := 0#usize, «end» := self.rows }
      self first values «at»
  ok (self1, program3)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::mac]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.mac
  (self : mac.Placed) (program1 : program.Program) (r : Std.Usize)
  (k : Std.Usize) (l : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let w ← mac.Placed.held self program1 r k l
  let f ← program.Program.share program1 w
  let f1 ← mac.Placed.link self program1 r k l
  let w1 ← mac.Placed.mask self r k
  let f2 ← program.Program.share program1 w1
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::keep]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.keep_loop0.body
  (s : mac.Stacks) (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (program1 : program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some r =>
    let w ←
      mac.Placed.key
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } r 0#usize
    let f ← program.Program.share program1 w
    let w1 ←
      mac.Placed.key
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } r 1#usize
    let f1 ← program.Program.share program1 w1
    let w2 ←
      mac.Placed.key
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } r 2#usize
    let f2 ← program.Program.share program1 w2
    let keys1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes keys
        (Array.make 3#usize [ f, f1, f2 ])
    ok (cont (iter1, keys1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::keep]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.keep_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mac.Stacks) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (program1 : program.Program)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, keys1) => mac.Placed.keep_loop0.body s i i1 v v1 v2 v3
      program1 iter1 keys1)
    (iter, keys)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::keep]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.keep_loop1.body
  (s : mac.Stacks) (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (program1 : program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (macs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  (ties : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) ×
    (alloc.vec.Vec moulin_core.field.Fp)) ((moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.F3)) × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, macs, ties))
  | some i2 =>
    let r ← i2 / i1
    let k ← i2 % i1
    let w ←
      mac.Placed.mask
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } r k
    let f ← program.Program.share program1 w
    let masks1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes masks f
    let f1 ←
      mac.Placed.mac
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 r k 0#usize
    let f2 ←
      mac.Placed.mac
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 r k 1#usize
    let f3 ←
      mac.Placed.mac
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 r k 2#usize
    let macs1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes macs
        (Array.make 3#usize [ f1, f2, f3 ])
    let f4 ←
      mac.Placed.tie
        {
          «stacks» := s,
          rows := i,
          masks := i1,
          places := v,
          starts := v1,
          links := v2,
          carried := v3
        } program1 r k
    let ties1 ← alloc.vec.Vec.push ties f4
    ok (cont (iter1, masks1, macs1, ties1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::keep]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.keep_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mac.Stacks) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (program1 : program.Program)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (macs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  (ties : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) ×
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, masks1, macs1, ties1) => mac.Placed.keep_loop1.body s i i1 v
      v1 v2 v3 program1 iter1 masks1 macs1 ties1)
    (iter, masks, macs, ties)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::keep]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.keep
  (self : mac.Placed) (program1 : program.Program) : Result mac.Rows := do
  let count ← self.rows * self.masks
  let v := alloc.vec.Vec.with_capacity moulin_core.field.F3 self.rows
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) v
  let keys1 ←
    mac.Placed.keep_loop0 { start := 0#usize, «end» := self.rows } self.stacks
      self.rows self.masks self.places self.starts self.links self.carried
      program1 keys
  let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp count
  let masks ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 := alloc.vec.Vec.with_capacity moulin_core.field.F3 count
  let macs ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) v2
  let ties := alloc.vec.Vec.with_capacity moulin_core.field.Fp count
  let (masks1, macs1, ties1) ←
    mac.Placed.keep_loop1 { start := 0#usize, «end» := count } self.stacks
      self.rows self.masks self.places self.starts self.links self.carried
      program1 masks macs ties
  let w ← program.Program.one program1
  let f ← program.Program.share program1 w
  ok
    {
      width := self.masks,
      one := f,
      ties := ties1,
      keys := keys1,
      masks := masks1,
      macs := macs1
    }

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::enter_later]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.enter_later_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (s : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (table : Slice (Array Std.U32 3#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Slice (Array Std.U32
    3#usize))) (Slice (Array Std.U32 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done table)
  | some own =>
    let i ← lift (UScalar.cast .U32 s)
    let i1 ← lift (UScalar.cast .U32 r)
    let i2 ← lift (UScalar.cast .Usize own)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let s1 ←
      Slice.update table i4 (Array.make 3#usize [ i, i1, own ] : Array Std.U32
        3#usize)
    ok (cont (iter1, s1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::enter_later]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.enter_later_loop0_loop0
  (iter : core.ops.range.Range Std.U32) (v : alloc.vec.Vec Std.U32)
  (s : Std.Usize) (table : Slice (Array Std.U32 3#usize)) (r : Std.Usize) :
  Result (Slice (Array Std.U32 3#usize))
  := do
  loop
    (fun (iter1, table1) => mac.Placed.enter_later_loop0_loop0.body v s r iter1
      table1)
    (iter, table)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::enter_later]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Placed.enter_later_loop0.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U32 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    3#usize))) (Slice (Array Std.U32 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 r
    let i1 ← i + 1#u32
    let i2 ← r + 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i2
    let table1 ←
      mac.Placed.enter_later_loop0_loop0 { start := i1, «end» := i3 } v s table
        r
    ok (cont (iter1, table1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::enter_later]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Placed.enter_later_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (s : Std.Usize)
  (table : Slice (Array Std.U32 3#usize)) :
  Result (Slice (Array Std.U32 3#usize))
  := do
  loop
    (fun (iter1, table1) => mac.Placed.enter_later_loop0.body v v1 s iter1
      table1)
    (iter, table)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::enter_later]:
    Source: 'moulin/mpc/src/mac.rs' -/
@[reducible]
def _root_.moulin_mpc.mac.Placed.enter_later
  (self : mac.Placed) (s : Std.Usize) (table : Slice (Array Std.U32 3#usize)) :
  Result (Slice (Array Std.U32 3#usize))
  := do
  mac.Placed.enter_later_loop0 { start := 0#usize, «end» := self.rows }
    self.places self.starts s table

/-- [moulin_mpc::mac::{moulin_mpc::mac::Placed}::set_link]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Placed.set_link
  (self : mac.Placed) (own : Std.Usize) («at» : Std.Usize) :
  Result mac.Placed
  := do
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.links own
  let i ← lift (UScalar.cast .U32 «at»)
  let v := index_mut_back i
  ok { self with links := v }

/-- [moulin_mpc::mac::set_links]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.set_links_loop.body
  (table : Slice (Array Std.U32 3#usize)) (later : Slice Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sets : Slice mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice mac.Placed))
    (Slice mac.Placed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some i =>
    let i1 ← Slice.index_usize later i
    let a ← Slice.index_usize table i1
    let i2 ← Array.index_usize a 0#usize
    let s ← lift (UScalar.cast .Usize i2)
    let i3 ← Slice.index_usize later i
    let a1 ← Slice.index_usize table i3
    let i4 ← Array.index_usize a1 2#usize
    let own ← lift (UScalar.cast .Usize i4)
    let (p, index_mut_back) ← Slice.index_mut_usize sets s
    let i5 ← mac.KEYS * i
    let i6 ← first + i5
    let p1 ← mac.Placed.set_link p own i6
    let s1 := index_mut_back p1
    ok (cont (iter1, s1))

/-- [moulin_mpc::mac::set_links]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.set_links_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Slice mac.Placed)
  (table : Slice (Array Std.U32 3#usize)) (later : Slice Std.Usize)
  (first : Std.Usize) :
  Result (Slice mac.Placed)
  := do
  loop
    (fun (iter1, sets1) => mac.set_links_loop.body table later first iter1
      sets1)
    (iter, sets)

/-- [moulin_mpc::mac::set_links]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.set_links
  (sets : Slice mac.Placed) (table : Slice (Array Std.U32 3#usize))
  (later : Slice Std.Usize) (first : Std.Usize) :
  Result (Slice mac.Placed)
  := do
  let i := Slice.len later
  mac.set_links_loop { start := 0#usize, «end» := i } sets table later first

/-- [moulin_mpc::mac::link_keys]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.link_keys_loop0.body
  (sets : Slice mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (Array Std.U32 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 3#usize))) (alloc.vec.Vec (Array Std.U32 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some s =>
    let p ← Slice.index_usize sets s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut table)
    let s2 ← mac.Placed.enter_later p s s1
    let table1 := deref_mut_back s2
    ok (cont (iter1, table1))

/-- [moulin_mpc::mac::link_keys]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.link_keys_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : Slice mac.Placed)
  (table : alloc.vec.Vec (Array Std.U32 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 3#usize))
  := do
  loop
    (fun (iter1, table1) => mac.link_keys_loop0.body sets iter1 table1)
    (iter, table)

/-- [moulin_mpc::mac::link_keys]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.link_keys_loop1.body
  (table : alloc.vec.Vec (Array Std.U32 3#usize))
  (iter : core.ops.range.Range Std.Usize) (later : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done later)
  | some place =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        3#usize)) table place
    let i ← Array.index_usize a 0#usize
    if i != mac.NONE
    then let later1 ← alloc.vec.Vec.push later place
         ok (cont (iter1, later1))
    else ok (cont (iter1, later))

/-- [moulin_mpc::mac::link_keys]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.link_keys_loop1
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (Array Std.U32 3#usize))
  (later : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, later1) => mac.link_keys_loop1.body table iter1 later1)
    (iter, later)

/-- [moulin_mpc::mac::link_keys]: loop body 2:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.link_keys_loop2.body
  (sets : Slice mac.Placed) (table : alloc.vec.Vec (Array Std.U32 3#usize))
  (later : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row_keys : alloc.vec.Vec program.Wire)
  (own_keys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row_keys, own_keys))
  | some il =>
    let i ← il / mac.KEYS
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        later i
    let l ← il % mac.KEYS
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        3#usize)) table place
    let i1 ← Array.index_usize a 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let p ← Slice.index_usize sets i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        3#usize)) table place
    let i3 ← Array.index_usize a1 1#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let w ← mac.Placed.key p i4 l
    let row_keys1 ← alloc.vec.Vec.push row_keys w
    let p1 ← Slice.index_usize sets 0#usize
    let i5 ← mac.Stacks.key p1.stacks place l
    let w1 ← program.Wire.slot i5
    let own_keys1 ← alloc.vec.Vec.push own_keys w1
    ok (cont (iter1, row_keys1, own_keys1))

/-- [moulin_mpc::mac::link_keys]: loop 2:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.link_keys_loop2
  (iter : core.ops.range.Range Std.Usize) (sets : Slice mac.Placed)
  (table : alloc.vec.Vec (Array Std.U32 3#usize))
  (later : alloc.vec.Vec Std.Usize) (row_keys : alloc.vec.Vec program.Wire)
  (own_keys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, row_keys1, own_keys1) => mac.link_keys_loop2.body sets table
      later iter1 row_keys1 own_keys1)
    (iter, row_keys, own_keys)

/-- [moulin_mpc::mac::link_keys]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.link_keys
  (program1 : program.Program) (sets : Slice mac.Placed) :
  Result (program.Program × (Slice mac.Placed))
  := do
  let a := Array.repeat 3#usize mac.NONE
  let p ← Slice.index_usize sets 0#usize
  let i ← mac.Stacks.count p.stacks
  let i1 ← layout.SLOTS * i
  let table ←
    alloc.vec.from_elem (core.clone.CloneArray 3#usize core.clone.CloneU32) a
      i1
  let i2 := Slice.len sets
  let table1 ← mac.link_keys_loop0 { start := 0#usize, «end» := i2 } sets table
  let i3 := alloc.vec.Vec.len table1
  let later ←
    mac.link_keys_loop1 { start := 0#usize, «end» := i3 } table1
      (alloc.vec.Vec.new Std.Usize)
  let i4 := alloc.vec.Vec.len later
  let i5 ← mac.KEYS * i4
  let (row_keys, own_keys) ←
    mac.link_keys_loop2 { start := 0#usize, «end» := i5 } sets table1 later
      (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new program.Wire)
  let s := alloc.vec.Vec.deref row_keys
  let (row_keys1, program2) ← program.Program.list program1 s
  let s1 := alloc.vec.Vec.deref own_keys
  let (own_keys1, program3) ← program.Program.list program2 s1
  let (o, program4) ← program.Program.open_masked program3 row_keys1 own_keys1
  let s2 := alloc.vec.Vec.deref table1
  let s3 := alloc.vec.Vec.deref later
  let sets1 ← mac.set_links sets s2 s3 o.first
  ok (program4, sets1)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::rows]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.rows (self : mac.Rows) : Result Std.Usize := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) self.keys
  ok (alloc.vec.Vec.len v)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::mask]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.mask
  (self : mac.Rows) (r : Std.Usize) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masks
  let i ← r * self.width
  let i1 ← i + k
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    moulin_core.field.Fp) v i1

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::tie]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.tie
  (self : mac.Rows) (r : Std.Usize) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← r * self.width
  let i1 ← i + k
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    moulin_core.field.Fp) self.ties i1

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::key]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.key
  (self : mac.Rows) (r : Std.Usize) : Result moulin_core.field.F3 := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) self.keys
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    moulin_core.field.F3) v r

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::value]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.value
  (self : mac.Rows) (r : Std.Usize) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let f ← mac.Rows.mask self r k
  let f1 ← mac.Rows.tie self r k
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul self.one f1
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::combine]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Rows.combine_loop0_loop0.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize) (y : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f2 ← moulin_core.field.F3.scale f f1
    let y1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add y f2
    ok (cont (iter1, y1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::combine]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Rows.combine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3) (y : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, y1) => mac.Rows.combine_loop0_loop0.body v factors iter1 y1)
    (iter, y)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::combine]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Rows.combine_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constants : Slice moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  («public» : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «public»)
  | some r =>
    let y ← Slice.index_usize constants r
    let i1 ← r * i
    let i2 ← r + 1#usize
    let i3 ← i2 * i
    let y1 ←
      mac.Rows.combine_loop0_loop0 { start := i1, «end» := i3 } v factors y
    let public1 ← alloc.vec.Vec.push «public» y1
    ok (cont (iter1, public1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::combine]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Rows.combine_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constants : Slice moulin_core.field.F3)
  («public» : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, public1) => mac.Rows.combine_loop0.body i v factors constants
      iter1 public1)
    (iter, «public»)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::combine]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.combine
  (self : mac.Rows) (factors : alloc.vec.Vec moulin_core.field.F3)
  (constants : Slice moulin_core.field.F3) :
  Result mac.Opening
  := do
  let rows ← mac.Rows.rows self
  let i := alloc.vec.Vec.len factors
  let i1 ← rows * self.width
  massert (i = i1)
  let i2 := Slice.len constants
  massert (i2 = rows)
  let «public» := alloc.vec.Vec.with_capacity moulin_core.field.F3 rows
  let public1 ←
    mac.Rows.combine_loop0 { start := 0#usize, «end» := rows } self.width
      self.ties factors constants «public»
  ok { rows := self, factors, «public» := public1 }

/-- [moulin_mpc::mac::power]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.power (k : Std.Usize) : Result moulin_core.field.F3 := do
  let a := moulin_core.field.F3.ZERO
  let a1 ← Array.update a k moulin_core.field.Fp.ONE
  ok a1

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::elements]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Rows.elements_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i1 =>
    let i2 ← i1 % i
    let f ← mac.power i2
    let factors1 ← alloc.vec.Vec.push factors f
    ok (cont (iter1, factors1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::elements]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Rows.elements_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => mac.Rows.elements_loop.body i iter1 factors1)
    (iter, factors)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Rows}::elements]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Rows.elements
  (self : mac.Rows) (constants : Slice moulin_core.field.F3) :
  Result mac.Opening
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masks
  let i := alloc.vec.Vec.len v
  let factors := alloc.vec.Vec.with_capacity moulin_core.field.F3 i
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masks
  let i1 := alloc.vec.Vec.len v1
  let factors1 ←
    mac.Rows.elements_loop { start := 0#usize, «end» := i1 } self.width factors
  mac.Rows.combine self factors1 constants

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::shares]: loop body 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.shares_loop0_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize) (y : moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3)
    moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let f2 ← moulin_core.field.F3.scale f f1
    let y1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add y f2
    ok (cont (iter1, y1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::shares]: loop 1:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.shares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.F3) (y : moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, y1) => mac.Opening.shares_loop0_loop0.body s v iter1 y1)
    (iter, y)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::shares]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.shares_loop0.body
  (self : mac.Opening) (f : moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.F3)
  (v1 : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) v1 r
    let y ← moulin_core.field.F3.scale f1 f
    let i ← r * self.rows.width
    let i1 ← r + 1#usize
    let i2 ← i1 * self.rows.width
    let y1 ← mac.Opening.shares_loop0_loop0 { start := i, «end» := i2 } s v y
    let s1 ← lift (Array.to_slice y1)
    let out1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s1
    ok (cont (iter1, out1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::shares]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.shares_loop0
  (self : mac.Opening) (iter : core.ops.range.Range Std.Usize)
  (f : moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec moulin_core.field.F3)
  (v1 : alloc.vec.Vec moulin_core.field.F3)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => mac.Opening.shares_loop0.body self f s v v1 iter1
      out1)
    (iter, out)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::shares]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.shares
  (self : mac.Opening) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← mac.Opening.impl.rows self
  let i1 ← mac.KEYS * i
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← mac.Opening.impl.rows self
  mac.Opening.shares_loop0 self { start := 0#usize, «end» := i2 } self.rows.one
    self.rows.masks self.factors self.public out

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::check]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.check
  (self : mac.Opening) (returned : Slice moulin_core.field.Fp) :
  Result moulin_core.field.F3
  := do
  mac.Opening.terms self returned

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::check_zero]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.check_zero
  (self : mac.Opening) : Result moulin_core.field.F3 := do
  mac.Opening.zero_terms self

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::check_each]: loop body 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.mac.Opening.check_each_loop.body
  (self : mac.Opening) (iter : core.ops.range.Range Std.Usize)
  (terms : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some r =>
    let f ← mac.Opening.term self r moulin_core.field.F3.ZERO
    let terms1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes terms f
    ok (cont (iter1, terms1))

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::check_each]: loop 0:
    Source: 'moulin/mpc/src/mac.rs' -/
@[rust_loop]
def _root_.moulin_mpc.mac.Opening.check_each_loop
  (iter : core.ops.range.Range Std.Usize) (self : mac.Opening)
  (terms : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, terms1) => mac.Opening.check_each_loop.body self iter1 terms1)
    (iter, terms)

/-- [moulin_mpc::mac::{moulin_mpc::mac::Opening}::check_each]:
    Source: 'moulin/mpc/src/mac.rs' -/
def _root_.moulin_mpc.mac.Opening.check_each
  (self : mac.Opening) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3))
  := do
  let i ← mac.Opening.impl.rows self
  let v := alloc.vec.Vec.with_capacity moulin_core.field.F3 i
  let terms ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← mac.Opening.impl.rows self
  mac.Opening.check_each_loop { start := 0#usize, «end» := i1 } self terms

end moulin_mpc
