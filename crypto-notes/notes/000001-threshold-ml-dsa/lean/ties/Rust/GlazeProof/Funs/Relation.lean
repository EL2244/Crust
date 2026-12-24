-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.Field
import Rust.GlazeProof.Funs.Lppc
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::relation::BLOCKS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.BLOCKS : Std.Usize := 10#usize

/-- [glaze_proof::relation::SLACK_DIGITS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.SLACK_DIGITS : Std.Usize := 10#usize

/-- [glaze_proof::relation::K0_DIGITS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.K0_DIGITS : Std.Usize := 5#usize

/-- [glaze_proof::relation::A_DIGITS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.A_DIGITS : Std.Usize := 4#usize

/-- [glaze_proof::relation::TAIL_LEN]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_proof.relation.TAIL_LEN : Result Std.Usize := do
  let i ← 2#usize + 1#usize
  i + 4#usize

/-- [glaze_proof::relation::NK]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.NK : Std.Usize := 128#usize

/-- [glaze_proof::relation::NA]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.NA : Std.Usize := 257#usize

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::new]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Layout.new_loop.body
  (s : Std.Usize) (sizes : Array Std.Usize 10#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Array Std.Usize 10#usize)
  (first : Array Std.Usize 10#usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    10#usize) × (Array Std.Usize 10#usize) × Std.Usize) ((Array Std.Usize
    10#usize) × (Array Std.Usize 10#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, first, «at»))
  | some b =>
    let i ← Array.index_usize sizes b
    let i1 ← core.num.Usize.div_ceil i s
    let count1 ← Array.update count b i1
    let a ← Array.update first b «at»
    let i2 ← Array.index_usize count1 b
    let at1 ← «at» + i2
    ok (cont (iter1, count1, a, at1))

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::new]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (sizes : Array Std.Usize 10#usize) (count : Array Std.Usize 10#usize)
  (first : Array Std.Usize 10#usize) («at» : Std.Usize) :
  Result ((Array Std.Usize 10#usize) × (Array Std.Usize 10#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, count1, first1, at1) => relation.Layout.new_loop.body s sizes
      iter1 count1 first1 at1)
    (iter, count, first, «at»)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::new]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.new
  (s : Std.Usize) (kappa_digits : Std.Usize) : Result relation.Layout := do
  let slack_digits ← relation.SLACK_DIGITS + 1#usize
  let i ← relation.NK - 1#usize
  let i1 ← i * kappa_digits
  let key_digits ← relation.K0_DIGITS + i1
  let i2 ← 8#usize + 4#usize
  let i3 ← i2 + 4#usize
  let i4 ← i3 + 6#usize
  let i5 ← i4 + 6#usize
  let i6 ← i5 + 6#usize
  let i7 ← i6 + 8#usize
  let i8 ← i7 + 6#usize
  let digits ← i8 + slack_digits
  let i9 ← core.num.Usize.div_ceil relation.NA s
  let plane ← i9 * s
  let i10 ← relation.A_DIGITS * plane
  let i11 ← relation.TAIL_LEN
  let count := Array.repeat 10#usize 0#usize
  let first := Array.repeat 10#usize 0#usize
  let (count1, first1, «at») ←
    relation.Layout.new_loop { start := 0#usize, «end» := relation.BLOCKS } s
      (Array.make 10#usize [
        i10, i11, relation.NK, key_digits, digits, 32#usize, 32#usize,
        32#usize, 258#usize, 258#usize
        ]) count first 0#usize
  ok
    {
      s,
      kappa_digits,
      slack_digits,
      key_digits,
      digits,
      first := first1,
      count := count1,
      rows := «at»
    }

/-- [glaze_proof::relation::LEAF]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_proof.relation.LEAF : Result Std.Usize := do
  let i ← relation.A_DIGITS * relation.NA
  let i1 ← relation.TAIL_LEN
  i + i1

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::at]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.at
  (self : relation.Layout) (block : Std.Usize) (i : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i1 ← Array.index_usize self.first block
  let i2 ← i / self.s
  let i3 ← i1 + i2
  let i4 ← i % self.s
  ok (i3, i4)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::places]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Layout.places_loop.body
  (self : relation.Layout) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let p ← relation.Layout.at self block i
    let v1 ← alloc.vec.Vec.push v p
    ok (cont (iter1, v1))

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::places]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Layout.places_loop
  (iter : core.ops.range.Range Std.Usize) (self : relation.Layout)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (block : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => relation.Layout.places_loop.body self block iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::places]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.Layout.places
  (self : relation.Layout) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (block : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  relation.Layout.places_loop { start := 0#usize, «end» := n } self v block

/-- [glaze_proof::relation::FB]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.FB : Std.Usize := 9#usize

/-- [glaze_proof::relation::KB]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.KB : Std.Usize := 8#usize

/-- [glaze_proof::relation::HB]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.HB : Std.Usize := 7#usize

/-- [glaze_proof::relation::JT]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.JT : Std.Usize := 6#usize

/-- [glaze_proof::relation::JB]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.JB : Std.Usize := 5#usize

/-- [glaze_proof::relation::DIGITS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.DIGITS : Std.Usize := 4#usize

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::post_places]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.post_places
  (self : relation.Layout) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i ← 3#usize * 32#usize
  let i1 ← self.digits + i
  let i2 ← 2#usize * 258#usize
  let i3 ← i1 + i2
  let v := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i3
  let v1 ← relation.Layout.places self v relation.DIGITS self.digits
  let v2 ← relation.Layout.places self v1 relation.JB 32#usize
  let v3 ← relation.Layout.places self v2 relation.JT 32#usize
  let v4 ← relation.Layout.places self v3 relation.HB 32#usize
  let v5 ← relation.Layout.places self v4 relation.KB 258#usize
  relation.Layout.places self v5 relation.FB 258#usize

/-- [glaze_proof::relation::AD]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.AD : Std.Usize := 0#usize

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::a_digit]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.a_digit
  (self : relation.Layout) (k : Std.Usize) (t : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← core.num.Usize.div_ceil relation.NA self.s
  let i1 ← k * i
  let i2 ← i1 * self.s
  let i3 ← i2 + t
  relation.Layout.at self relation.AD i3

/-- [glaze_proof::relation::TAIL]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.TAIL : Std.Usize := 1#usize

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::leaf_places]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Layout.leaf_places_loop0_loop0.body
  (self : relation.Layout) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some t =>
    let p ← relation.Layout.a_digit self k t
    let v1 ← alloc.vec.Vec.push v p
    ok (cont (iter1, v1))

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::leaf_places]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Layout.leaf_places_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relation.Layout)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => relation.Layout.leaf_places_loop0_loop0.body self k
      iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::leaf_places]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Layout.leaf_places_loop0.body
  (self : relation.Layout) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let v1 ←
      relation.Layout.leaf_places_loop0_loop0
        { start := 0#usize, «end» := relation.NA } self v k
    ok (cont (iter1, v1))

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::leaf_places]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Layout.leaf_places_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relation.Layout)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => relation.Layout.leaf_places_loop0.body self iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::leaf_places]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.leaf_places
  (self : relation.Layout) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i ← relation.LEAF
  let v := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i
  let v1 ←
    relation.Layout.leaf_places_loop0
      { start := 0#usize, «end» := relation.A_DIGITS } self v
  let i1 ← relation.TAIL_LEN
  relation.Layout.places self v1 relation.TAIL i1

/-- [glaze_proof::relation::put]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.put
  (l : relation.Layout) (g : lppc.Global) (block : Std.Usize) (i : Std.Usize)
  (x : field.Fp) :
  Result lppc.Global
  := do
  let (r, c) ← relation.Layout.at l block i
  let v ← alloc.vec.Vec.push g.lin (r, c, x)
  ok { g with lin := v }

/-- [glaze_proof::relation::LINK]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.LINK : Std.Usize := 3#usize

/-- [glaze_proof::relation::EXP]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.EXP : Std.Usize := 2#usize

/-- [glaze_proof::relation::link]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.link
  (l : relation.Layout) (j : Std.Usize) (challenge : field.Fp)
  (value : field.Fp) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let i ← relation.LINK + j
  let g1 ← relation.put l g relation.TAIL i field.Fp.ONE
  let g2 ← relation.put l g1 relation.TAIL relation.EXP challenge
  ok { g2 with target := value }

/-- [glaze_proof::relation::link_constraints]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.link_constraints_loop.body
  (l : relation.Layout) (challenge : Array field.Fp 4#usize)
  (links : Array field.Fp 4#usize) (iter : core.ops.range.Range Std.Usize)
  (gl : alloc.vec.Vec lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Global)) (alloc.vec.Vec lppc.Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some j =>
    let f ← Array.index_usize challenge j
    let f1 ← Array.index_usize links j
    let g ← relation.link l j f f1
    let gl1 ← alloc.vec.Vec.push gl g
    ok (cont (iter1, gl1))

/-- [glaze_proof::relation::link_constraints]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.link_constraints_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (gl : alloc.vec.Vec lppc.Global) (challenge : Array field.Fp 4#usize)
  (links : Array field.Fp 4#usize) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  loop
    (fun (iter1, gl1) => relation.link_constraints_loop.body l challenge links
      iter1 gl1)
    (iter, gl)

/-- [glaze_proof::relation::link_constraints]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.link_constraints
  (l : relation.Layout) (gl : alloc.vec.Vec lppc.Global)
  (challenge : Array field.Fp 4#usize) (links : Array field.Fp 4#usize) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  relation.link_constraints_loop { start := 0#usize, «end» := 4#usize } l gl
    challenge links

/-- [glaze_proof::relation::nine]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.nine (k : Std.Usize) : Result field.Fp := do
  let i ← lift (UScalar.cast .U32 k)
  let i1 ← core.num.I64.pow 9#i64 i
  field.Fp.from_i64 i1

/-- [glaze_proof::relation::put_a]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_a_loop.body
  (l : relation.Layout) (i : Std.Usize) (x : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k =>
    let (r, c) ← relation.Layout.a_digit l k i
    let f ← relation.nine k
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul x f
    let v ← alloc.vec.Vec.push g.lin (r, c, f1)
    ok (cont (iter1, { g with lin := v }))

/-- [glaze_proof::relation::put_a]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_a_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (g : lppc.Global) (i : Std.Usize) (x : field.Fp) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.put_a_loop.body l i x iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::put_a]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.put_a
  (l : relation.Layout) (g : lppc.Global) (i : Std.Usize) (x : field.Fp) :
  Result lppc.Global
  := do
  relation.put_a_loop { start := 0#usize, «end» := relation.A_DIGITS } l g i x

/-- [glaze_proof::relation::rotated]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.rotated_loop.body
  (l : relation.Layout) (rotation : Slice Std.I16) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ← t * relation.NA
    let i2 ← i1 + i
    let o1 ← Slice.index_usize rotation i2
    if o1 != 0#i16
    then
      let i3 ← lift (IScalar.cast .I64 o1)
      let i4 ← -. i3
      let f ← field.Fp.from_i64 i4
      let g1 ← relation.put_a l g i f
      ok (cont (iter1, g1))
    else ok (cont (iter1, g))

/-- [glaze_proof::relation::rotated]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.rotated_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (rotation : Slice Std.I16) (t : Std.Usize) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.rotated_loop.body l rotation t iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::rotated]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.rotated
  (l : relation.Layout) (rotation : Slice Std.I16) (t : Std.Usize) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.put l g relation.FB t field.Fp.ONE
  relation.rotated_loop { start := 0#usize, «end» := relation.NA } l rotation t
    g1

/-- [glaze_proof::relation::rotation_constraints]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.rotation_constraints_loop.body
  (l : relation.Layout) (rotation : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (gl : alloc.vec.Vec lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Global)) (alloc.vec.Vec lppc.Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some t =>
    let g ← relation.rotated l rotation t
    let gl1 ← alloc.vec.Vec.push gl g
    ok (cont (iter1, gl1))

/-- [glaze_proof::relation::rotation_constraints]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.rotation_constraints_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (gl : alloc.vec.Vec lppc.Global) (rotation : Slice Std.I16) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  loop
    (fun (iter1, gl1) => relation.rotation_constraints_loop.body l rotation
      iter1 gl1)
    (iter, gl)

/-- [glaze_proof::relation::rotation_constraints]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.rotation_constraints
  (l : relation.Layout) (gl : alloc.vec.Vec lppc.Global)
  (rotation : Slice Std.I16) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  relation.rotation_constraints_loop { start := 0#usize, «end» := 257#usize } l
    gl rotation

/-- [glaze_proof::relation::KV]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.KV : Std.Usize := 2#usize

/-- [glaze_proof::relation::product]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.product_loop.body
  (l : relation.Layout) (row : Array Std.I64 128#usize)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let i ← Array.index_usize row j
    if i != 0#i64
    then
      let i1 ← Array.index_usize row j
      let i2 ← -. i1
      let f ← field.Fp.from_i64 i2
      let g1 ← relation.put l g relation.KV j f
      ok (cont (iter1, g1))
    else ok (cont (iter1, g))

/-- [glaze_proof::relation::product]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.product_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (row : Array Std.I64 128#usize) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.product_loop.body l row iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::product]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.product
  (l : relation.Layout) (row : Array Std.I64 128#usize) (t : Std.Usize) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.put l g relation.KB t field.Fp.ONE
  relation.product_loop { start := 0#usize, «end» := relation.NK } l row g1

/-- [glaze_proof::relation::turned]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.turned
  (challenge : Array Std.I8 256#usize) (m : Std.Usize) (t : Std.Usize) :
  Result Std.I64
  := do
  if m <= t
  then
    let i ← t - m
    let i1 ← Array.index_usize challenge i
    ok (IScalar.cast .I64 i1)
  else
    let i ← t + 256#usize
    let i1 ← i - m
    let i2 ← Array.index_usize challenge i1
    let i3 ← lift (IScalar.cast .I64 i2)
    -. i3

/-- [glaze_proof::relation::kappa_c]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.kappa_c_loop0_loop0.body
  (challenge : Array Std.I8 256#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let i ← relation.turned challenge j t
    let i1 ← 256#usize - j
    let i2 ← relation.turned challenge i1 t
    let i3 ← i - i2
    let a ← Array.update row j i3
    ok (cont (iter1, a))

/-- [glaze_proof::relation::kappa_c]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.kappa_c_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (challenge : Array Std.I8 256#usize)
  (t : Std.Usize) (row : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, row1) => relation.kappa_c_loop0_loop0.body challenge t iter1
      row1)
    (iter, row)

/-- [glaze_proof::relation::kappa_c]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.kappa_c_loop0.body
  (challenge : Array Std.I8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 128#usize))) (alloc.vec.Vec (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize challenge t
    let i1 ← lift (IScalar.cast .I64 i)
    let row := Array.repeat 128#usize i1
    let row1 ←
      relation.kappa_c_loop0_loop0 { start := 1#usize, «end» := relation.NK }
        challenge t row
    let out1 ← alloc.vec.Vec.push out row1
    ok (cont (iter1, out1))

/-- [glaze_proof::relation::kappa_c]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.kappa_c_loop0
  (iter : core.ops.range.Range Std.Usize) (challenge : Array Std.I8 256#usize)
  (out : alloc.vec.Vec (Array Std.I64 128#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, out1) => relation.kappa_c_loop0.body challenge iter1 out1)
    (iter, out)

/-- [glaze_proof::relation::kappa_c]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.kappa_c
  (challenge : Array Std.I8 256#usize) :
  Result (alloc.vec.Vec (Array Std.I64 128#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.I64 128#usize) 256#usize
  relation.kappa_c_loop0 { start := 0#usize, «end» := 256#usize } challenge out

/-- [glaze_proof::relation::product_constraints]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.product_constraints_loop.body
  (l : relation.Layout) (kc : alloc.vec.Vec (Array Std.I64 128#usize))
  (iter : core.ops.range.Range Std.Usize) (gl : alloc.vec.Vec lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Global)) (alloc.vec.Vec lppc.Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some t =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        128#usize)) kc t
    let g ← relation.product l a t
    let gl1 ← alloc.vec.Vec.push gl g
    ok (cont (iter1, gl1))

/-- [glaze_proof::relation::product_constraints]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.product_constraints_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (gl : alloc.vec.Vec lppc.Global)
  (kc : alloc.vec.Vec (Array Std.I64 128#usize)) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  loop
    (fun (iter1, gl1) => relation.product_constraints_loop.body l kc iter1 gl1)
    (iter, gl)

/-- [glaze_proof::relation::product_constraints]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.product_constraints
  (l : relation.Layout) (gl : alloc.vec.Vec lppc.Global)
  (challenge : Array Std.I8 256#usize) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  let kc ← relation.kappa_c challenge
  relation.product_constraints_loop { start := 0#usize, «end» := 256#usize } l
    gl kc

/-- [glaze_proof::relation::digits_term]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.digits_term_loop.body
  (l : relation.Layout) (block : Std.Usize) («from» : Std.Usize)
  (sign : Std.I64) (iter : core.ops.range.Range Std.Usize) (g : lppc.Global)
  (p : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global ×
    Std.I64) lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k =>
    let i ← «from» + k
    let (r, c) ← relation.Layout.at l block i
    let i1 ← sign * p
    let f ← field.Fp.from_i64 i1
    let v ← alloc.vec.Vec.push g.lin (r, c, f)
    let p1 ← p * 9#i64
    ok (cont (iter1, { g with lin := v }, p1))

/-- [glaze_proof::relation::digits_term]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.digits_term_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (g : lppc.Global) (block : Std.Usize) («from» : Std.Usize) (sign : Std.I64)
  (p : Std.I64) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1, p1) => relation.digits_term_loop.body l block «from» sign
      iter1 g1 p1)
    (iter, g, p)

/-- [glaze_proof::relation::digits_term]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.digits_term
  (l : relation.Layout) (g : lppc.Global) (block : Std.Usize)
  («from» : Std.Usize) (m : Std.Usize) (sign : Std.I64) :
  Result lppc.Global
  := do
  relation.digits_term_loop { start := 0#usize, «end» := m } l g block «from»
    sign 1#i64

/-- [glaze_proof::relation::KD]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.KD : Std.Usize := 3#usize

/-- [glaze_proof::relation::kappa_digits]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.kappa_digits
  (l : relation.Layout) (t : Std.Usize) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.put l g relation.KV t field.Fp.ONE
  if t = 0#usize
  then
    relation.digits_term l g1 relation.KD 0#usize relation.K0_DIGITS (-1)#i64
  else
    let i ← t - 1#usize
    let i1 ← i * l.kappa_digits
    let i2 ← relation.K0_DIGITS + i1
    relation.digits_term l g1 relation.KD i2 l.kappa_digits (-1)#i64

/-- [glaze_proof::relation::key_constraints]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.key_constraints_loop.body
  (l : relation.Layout) (iter : core.ops.range.Range Std.Usize)
  (gl : alloc.vec.Vec lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Global)) (alloc.vec.Vec lppc.Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some t =>
    let g ← relation.kappa_digits l t
    let gl1 ← alloc.vec.Vec.push gl g
    ok (cont (iter1, gl1))

/-- [glaze_proof::relation::key_constraints]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.key_constraints_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (gl : alloc.vec.Vec lppc.Global) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  loop
    (fun (iter1, gl1) => relation.key_constraints_loop.body l iter1 gl1)
    (iter, gl)

/-- [glaze_proof::relation::key_constraints]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.key_constraints
  (l : relation.Layout) (gl : alloc.vec.Vec lppc.Global) :
  Result (alloc.vec.Vec lppc.Global)
  := do
  relation.key_constraints_loop { start := 0#usize, «end» := relation.NK } l gl

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::plan]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.plan
  (self : relation.Layout) : Result relation.DigitPlan := do
  let low ← 0#usize + 8#usize
  let high ← low + 4#usize
  let sigma ← high + 4#usize
  let pad_low ← sigma + 6#usize
  let pad_high ← pad_low + 6#usize
  let n1 ← pad_high + 6#usize
  let n0 ← n1 + 8#usize
  let slack ← n0 + 6#usize
  ok { norm := 0#usize, low, high, sigma, pad_low, pad_high, n1, n0, slack }

/-- [glaze_proof::relation::SLACK]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.SLACK : Std.I64 := 2141450960#i64

/-- [glaze_proof::relation::half]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.half (m : Std.Usize) : Result Std.I64 := do
  let i ← lift (UScalar.cast .U32 m)
  let i1 ← core.num.I64.pow 9#i64 i
  let i2 ← i1 - 1#i64
  i2 / 2#i64

/-- [glaze_proof::relation::SLACK_TOP]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_proof.relation.SLACK_TOP : Result Std.I64 := do
  let i ← relation.half relation.SLACK_DIGITS
  let i1 ← relation.SLACK - i
  i1 / 4#i64

/-- [glaze_proof::relation::score]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.score
  (l : relation.Layout) (multiplier : Std.U64) (sent : field.Fp)
  (half_b2 : field.Fp) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let (r, c) ← relation.Layout.at l relation.KB 257#usize
  let (r2, _) ← relation.Layout.at l relation.FB 257#usize
  let dp ← relation.Layout.plan l
  let f ← field.Fp.new multiplier
  let v ← alloc.vec.Vec.push g.quad (r, r2, c, f)
  let f1 ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  let g1 ← relation.put l { g with quad := v } relation.TAIL relation.EXP f1
  let g2 ←
    relation.digits_term l g1 relation.DIGITS dp.slack relation.SLACK_DIGITS
      (-1)#i64
  let i ← dp.slack + relation.SLACK_DIGITS
  let i1 ← relation.SLACK_TOP
  let f2 ← field.Fp.from_i64 i1
  let f3 ← field.Fp.Insts.CoreOpsArithNegFp.neg f2
  let g3 ← relation.put l g2 relation.DIGITS i f3
  let f4 ← field.Fp.Insts.CoreOpsArithNegFp.neg sent
  let f5 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 half_b2
  ok { g3 with target := f5 }

/-- [glaze_proof::relation::top_of_cut]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.top_of_cut (l : relation.Layout) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.put l g relation.FB 257#usize field.Fp.ONE
  let dp ← relation.Layout.plan l
  relation.digits_term l g1 relation.DIGITS dp.n1 8#usize (-1)#i64

/-- [glaze_proof::relation::with_k]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.with_k_loop.body
  (l : relation.Layout) (block : Std.Usize) (x : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some t =>
    let (r, c) ← relation.Layout.at l relation.KB t
    let (r2, _) ← relation.Layout.at l block t
    let v ← alloc.vec.Vec.push g.quad (r, r2, c, x)
    ok (cont (iter1, { g with quad := v }))

/-- [glaze_proof::relation::with_k]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.with_k_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (block : Std.Usize) (x : field.Fp) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.with_k_loop.body l block x iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::with_k]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.with_k
  (l : relation.Layout) (block : Std.Usize) (x : field.Fp) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  relation.with_k_loop { start := 0#usize, «end» := 257#usize } l block x g

/-- [glaze_proof::relation::cut]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.cut (l : relation.Layout) : Result lppc.Global := do
  let g ← relation.with_k l relation.FB field.Fp.ONE
  let f ← field.Fp.from_i64 531441#i64
  let f1 ← field.Fp.Insts.CoreOpsArithNegFp.neg f
  let g1 ← relation.put l g relation.FB 257#usize f1
  let dp ← relation.Layout.plan l
  relation.digits_term l g1 relation.DIGITS dp.n0 6#usize (-1)#i64

/-- [glaze_proof::relation::pad_high]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.pad_high
  (l : relation.Layout) (b2 : Std.I64) : Result lppc.Global := do
  let g ← relation.with_k l relation.KB field.Fp.ONE
  let f ← field.Fp.new 2#u64
  let g1 ← relation.put l g relation.KB 256#usize f
  let dp ← relation.Layout.plan l
  let g2 ←
    relation.digits_term l g1 relation.DIGITS dp.pad_high 6#usize (-1)#i64
  let i ← relation.half 6#usize
  let i1 ← i + b2
  let f1 ← field.Fp.from_i64 i1
  ok { g2 with target := f1 }

/-- [glaze_proof::relation::pad_low]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.pad_low
  (l : relation.Layout) (b2 : Std.I64) : Result lppc.Global := do
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  let g ← relation.with_k l relation.KB f
  let dp ← relation.Layout.plan l
  let g1 ← relation.digits_term l g relation.DIGITS dp.pad_low 6#usize (-1)#i64
  let i ← relation.half 6#usize
  let i1 ← i - b2
  let f1 ← field.Fp.from_i64 i1
  ok { g1 with target := f1 }

/-- [glaze_proof::relation::varsigma]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.varsigma (l : relation.Layout) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.put l g relation.KB 256#usize field.Fp.ONE
  let dp ← relation.Layout.plan l
  let g2 ← relation.digits_term l g1 relation.DIGITS dp.sigma 6#usize (-1)#i64
  let i ← relation.half 6#usize
  let f ← field.Fp.from_i64 i
  ok { g2 with target := f }

/-- [glaze_proof::relation::SHELLS]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.SHELLS : Std.Usize := 32#usize

/-- [glaze_proof::relation::within]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.within_loop0.body
  (l : relation.Layout) (ends : Array Std.U32 63#usize) (sign : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some t =>
    let i ← Array.index_usize ends t
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← field.Fp.new i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul sign f
    let g1 ← relation.put l g relation.JB t f1
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::within]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.within_loop0
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (ends : Array Std.U32 63#usize) (sign : field.Fp) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.within_loop0.body l ends sign iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::within]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.within_loop1.body
  (l : relation.Layout) (ends : Array Std.U32 63#usize) (sign : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some u =>
    let i ← relation.SHELLS - 1#usize
    let i1 ← i + u
    let i2 ← Array.index_usize ends i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let f ← field.Fp.new i3
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul sign f
    let g1 ← relation.put l g relation.HB u f1
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::within]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.within_loop1
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (ends : Array Std.U32 63#usize) (sign : field.Fp) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.within_loop1.body l ends sign iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::within]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.within
  (l : relation.Layout) (ends : Array Std.U32 63#usize) (sign : field.Fp)
  (digits : Std.Usize) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg sign
  let g1 ← relation.put l g relation.KB 257#usize f
  let i ← relation.SHELLS - 1#usize
  let g2 ←
    relation.within_loop0 { start := 0#usize, «end» := i } l ends sign g1
  let g3 ←
    relation.within_loop1 { start := 0#usize, «end» := relation.SHELLS } l ends
      sign g2
  let g4 ← relation.digits_term l g3 relation.DIGITS digits 4#usize (-1)#i64
  let i1 ← relation.half 4#usize
  let f1 ← field.Fp.from_i64 i1
  ok { g4 with target := f1 }

/-- [glaze_proof::relation::top_part]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.top_part_loop.body
  (l : relation.Layout) (iter : core.ops.range.Range Std.Usize)
  (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some u =>
    let g1 ← relation.put l g relation.HB u field.Fp.ONE
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::top_part]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.top_part_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.top_part_loop.body l iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::top_part]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.top_part (l : relation.Layout) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ←
    relation.top_part_loop { start := 0#usize, «end» := relation.SHELLS } l g
  let i ← relation.SHELLS - 1#usize
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  relation.put l g1 relation.JB i f

/-- [glaze_proof::relation::shifted_index]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.shifted_index_loop.body
  (l : relation.Layout) (block : Std.Usize) (shift : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some t =>
    let i ← t + relation.SHELLS
    let i1 ← lift (UScalar.cast .Usize shift)
    let i2 ← i1 % relation.SHELLS
    let i3 ← i - i2
    let back ← i3 % relation.SHELLS
    let i4 ← lift (UScalar.cast .U64 back)
    let f ← field.Fp.new i4
    let g1 ← relation.put l g block t f
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::shifted_index]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.shifted_index_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (block : Std.Usize) (shift : Std.U8) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.shifted_index_loop.body l block shift iter1
      g1)
    (iter, g)

/-- [glaze_proof::relation::shifted_index]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.shifted_index
  (l : relation.Layout) (block : Std.Usize) (shift : Std.U8)
  (index : Std.Usize) :
  Result lppc.Global
  := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ←
    relation.shifted_index_loop { start := 0#usize, «end» := relation.SHELLS }
      l block shift g
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  relation.put l g1 relation.TAIL index f

/-- [glaze_proof::relation::one_hot]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.one_hot_loop.body
  (l : relation.Layout) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some t =>
    let g1 ← relation.put l g block t field.Fp.ONE
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::one_hot]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.one_hot_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (block : Std.Usize) (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.one_hot_loop.body l block iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::one_hot]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.one_hot
  (l : relation.Layout) (block : Std.Usize) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ←
    relation.one_hot_loop { start := 0#usize, «end» := relation.SHELLS } l
      block g
  ok { g1 with target := field.Fp.ONE }

/-- [glaze_proof::relation::square_terms]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.square_terms_loop.body
  (l : relation.Layout) (t : Std.Usize) (k : Std.Usize) (r : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize × field.Fp))) (alloc.vec.Vec (Std.Usize
    × Std.Usize × Std.Usize × field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k2 =>
    let (r2, _) ← relation.Layout.a_digit l k2 t
    let f ← field.Fp.new 2#u64
    let i ← k + k2
    let f1 ← relation.nine i
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let v1 ← alloc.vec.Vec.push v (r, r2, c, f2)
    ok (cont (iter1, v1))

/-- [glaze_proof::relation::square_terms]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.square_terms_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × field.Fp))
  (t : Std.Usize) (k : Std.Usize) (r : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × field.Fp))
  := do
  loop
    (fun (iter1, v1) => relation.square_terms_loop.body l t k r c iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::square_terms]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.square_terms
  (l : relation.Layout) (g : lppc.Global) (t : Std.Usize) (k : Std.Usize) :
  Result lppc.Global
  := do
  let (r, c) ← relation.Layout.a_digit l k t
  let i ← 2#usize * k
  let f ← relation.nine i
  let v ← alloc.vec.Vec.push g.quad (r, r, c, f)
  let i1 ← k + 1#usize
  let v1 ←
    relation.square_terms_loop { start := i1, «end» := relation.A_DIGITS } l v
      t k r c
  ok { g with quad := v1 }

/-- [glaze_proof::relation::NORM]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.NORM : Std.I64 := 4101#i64

/-- [glaze_proof::relation::norm]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.norm_loop0_loop0.body
  (l : relation.Layout) (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k => let g1 ← relation.square_terms l g t k
              ok (cont (iter1, g1))

/-- [glaze_proof::relation::norm]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.norm_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (g : lppc.Global) (t : Std.Usize) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.norm_loop0_loop0.body l t iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::norm]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.norm_loop0.body
  (l : relation.Layout) (iter : core.ops.range.Range Std.Usize)
  (g : lppc.Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Global)
    lppc.Global)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some t =>
    let g1 ←
      relation.norm_loop0_loop0
        { start := 0#usize, «end» := relation.A_DIGITS } l g t
    ok (cont (iter1, g1))

/-- [glaze_proof::relation::norm]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.norm_loop0
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (g : lppc.Global) :
  Result lppc.Global
  := do
  loop
    (fun (iter1, g1) => relation.norm_loop0.body l iter1 g1)
    (iter, g)

/-- [glaze_proof::relation::norm]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.norm (l : relation.Layout) : Result lppc.Global := do
  let g ← lppc.Global.Insts.CoreDefaultDefault.default
  let g1 ← relation.norm_loop0 { start := 0#usize, «end» := relation.NA } l g
  let dp ← relation.Layout.plan l
  let g2 ← relation.digits_term l g1 relation.DIGITS dp.norm 8#usize 1#i64
  let i ← relation.NORM * relation.NORM
  let i1 ← relation.half 8#usize
  let i2 ← i - i1
  let f ← field.Fp.from_i64 i2
  ok { g2 with target := f }

/-- [glaze_proof::relation::bit_rows]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.bit_rows_loop.body
  (a : Array Std.Usize 10#usize) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (par : alloc.vec.Vec lppc.Parallel) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Parallel)) (alloc.vec.Vec lppc.Parallel))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done par)
  | some r =>
    let i ← Array.index_usize a block
    let i1 ← i + r
    let par1 ← alloc.vec.Vec.push par (lppc.Parallel.Bit i1)
    ok (cont (iter1, par1))

/-- [glaze_proof::relation::bit_rows]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.bit_rows_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 10#usize)
  (par : alloc.vec.Vec lppc.Parallel) (block : Std.Usize) :
  Result (alloc.vec.Vec lppc.Parallel)
  := do
  loop
    (fun (iter1, par1) => relation.bit_rows_loop.body a block iter1 par1)
    (iter, par)

/-- [glaze_proof::relation::bit_rows]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.bit_rows
  (l : relation.Layout) (par : alloc.vec.Vec lppc.Parallel) (block : Std.Usize)
  :
  Result (alloc.vec.Vec lppc.Parallel)
  := do
  let i ← Array.index_usize l.count block
  relation.bit_rows_loop { start := 0#usize, «end» := i } l.first par block

/-- [glaze_proof::relation::digit_rows]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.digit_rows_loop.body
  (a : Array Std.Usize 10#usize) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (par : alloc.vec.Vec lppc.Parallel) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Parallel)) (alloc.vec.Vec lppc.Parallel))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done par)
  | some r =>
    let i ← Array.index_usize a block
    let i1 ← i + r
    let par1 ← alloc.vec.Vec.push par (lppc.Parallel.Digit i1)
    ok (cont (iter1, par1))

/-- [glaze_proof::relation::digit_rows]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.digit_rows_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 10#usize)
  (par : alloc.vec.Vec lppc.Parallel) (block : Std.Usize) :
  Result (alloc.vec.Vec lppc.Parallel)
  := do
  loop
    (fun (iter1, par1) => relation.digit_rows_loop.body a block iter1 par1)
    (iter, par)

/-- [glaze_proof::relation::digit_rows]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.digit_rows
  (l : relation.Layout) (par : alloc.vec.Vec lppc.Parallel) (block : Std.Usize)
  :
  Result (alloc.vec.Vec lppc.Parallel)
  := do
  let i ← Array.index_usize l.count block
  relation.digit_rows_loop { start := 0#usize, «end» := i } l.first par block

/-- [glaze_proof::relation::parallels]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.parallels_loop.body
  (a : Array Std.Usize 10#usize) (iter : core.ops.range.Range Std.Usize)
  (par : alloc.vec.Vec lppc.Parallel) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.Parallel)) (alloc.vec.Vec lppc.Parallel))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done par)
  | some r =>
    let i ← Array.index_usize a relation.HB
    let i1 ← i + r
    let i2 ← Array.index_usize a relation.JT
    let i3 ← i2 + r
    let par1 ← alloc.vec.Vec.push par (lppc.Parallel.Off i1 i3)
    ok (cont (iter1, par1))

/-- [glaze_proof::relation::parallels]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.parallels_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 10#usize)
  (par : alloc.vec.Vec lppc.Parallel) :
  Result (alloc.vec.Vec lppc.Parallel)
  := do
  loop
    (fun (iter1, par1) => relation.parallels_loop.body a iter1 par1)
    (iter, par)

/-- [glaze_proof::relation::parallels]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.parallels
  (l : relation.Layout) : Result (alloc.vec.Vec lppc.Parallel) := do
  let par ← relation.digit_rows l (alloc.vec.Vec.new lppc.Parallel) relation.AD
  let par1 ← relation.digit_rows l par relation.KD
  let par2 ← relation.digit_rows l par1 relation.DIGITS
  let par3 ← relation.bit_rows l par2 relation.JB
  let par4 ← relation.bit_rows l par3 relation.JT
  let i ← Array.index_usize l.count relation.HB
  relation.parallels_loop { start := 0#usize, «end» := i } l.first par4

/-- [glaze_proof::relation::INDEX]
    Source: 'glaze/proof/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.relation.INDEX : Std.Usize := 0#usize

/-- [glaze_proof::relation::system]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.system
  (l : relation.Layout) (st : relation.Statement) : Result lppc.System := do
  let par ← relation.parallels l
  let gl ← relation.key_constraints l (alloc.vec.Vec.new lppc.Global)
  let g ← relation.norm l
  let gl1 ← alloc.vec.Vec.push gl g
  let g1 ← relation.one_hot l relation.JB
  let gl2 ← alloc.vec.Vec.push gl1 g1
  let i ← Array.index_usize st.shifts 0#usize
  let g2 ← relation.shifted_index l relation.JB i relation.INDEX
  let gl3 ← alloc.vec.Vec.push gl2 g2
  let g3 ← relation.one_hot l relation.JT
  let gl4 ← alloc.vec.Vec.push gl3 g3
  let i1 ← Array.index_usize st.shifts 1#usize
  let i2 ← relation.INDEX + 1#usize
  let g4 ← relation.shifted_index l relation.JT i1 i2
  let gl5 ← alloc.vec.Vec.push gl4 g4
  let g5 ← relation.top_part l
  let gl6 ← alloc.vec.Vec.push gl5 g5
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  let dp ← relation.Layout.plan l
  let g6 ← relation.within l st.low f dp.low
  let gl7 ← alloc.vec.Vec.push gl6 g6
  let dp1 ← relation.Layout.plan l
  let g7 ← relation.within l st.high field.Fp.ONE dp1.high
  let gl8 ← alloc.vec.Vec.push gl7 g7
  let gl9 ← relation.product_constraints l gl8 st.challenge
  let g8 ← relation.varsigma l
  let gl10 ← alloc.vec.Vec.push gl9 g8
  let i3 ← lift (UScalar.hcast .I64 st.b_scaled)
  let i4 ← lift (UScalar.hcast .I64 st.b_scaled)
  let b2 ← i3 * i4
  let g9 ← relation.pad_low l b2
  let gl11 ← alloc.vec.Vec.push gl10 g9
  let g10 ← relation.pad_high l b2
  let gl12 ← alloc.vec.Vec.push gl11 g10
  let gl13 ← relation.rotation_constraints l gl12 st.rotation
  let g11 ← relation.cut l
  let gl14 ← alloc.vec.Vec.push gl13 g11
  let g12 ← relation.top_of_cut l
  let gl15 ← alloc.vec.Vec.push gl14 g12
  let g13 ← relation.score l st.multiplier st.sent st.half_b2
  let gl16 ← alloc.vec.Vec.push gl15 g13
  let gl17 ← relation.link_constraints l gl16 st.link_challenge st.links
  lppc.System.new l.s l.rows par gl17

end glaze_proof
