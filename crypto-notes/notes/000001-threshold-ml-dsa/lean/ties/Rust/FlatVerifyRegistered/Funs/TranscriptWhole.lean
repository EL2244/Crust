-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.OraclePlainKeyed
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::absorb]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.absorb
  (self : transcript.whole.Reader) (words1 : Slice Std.U64) :
  Result transcript.whole.Reader
  := do
  let c ← oracle.plain.keyed.Chain.absorb_words self.chain words1
  ok { self with chain := c }

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw
  (self : transcript.whole.Reader) :
  Result (Std.U64 × transcript.whole.Reader)
  := do
  let (i, c) ← oracle.plain.keyed.Chain.squeeze self.chain
  ok (i, { self with chain := c })

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draws]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draws_loop.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : transcript.whole.Reader) (out : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Array Std.U64 N)) (oracle.plain.keyed.Chain ×
    (Slice Std.U64) × (Array Std.U64 N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.chain, self.rest, out))
  | some i =>
    let (i1, self1) ← transcript.whole.Reader.draw self
    let a ← Array.update out i i1
    ok (cont (iter1, self1, a))

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draws]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draws_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : transcript.whole.Reader) (out : Array Std.U64 N) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (Array Std.U64 N))
  := do
  loop
    (fun (iter1, self1, out1) => transcript.whole.Reader.draws_loop.body iter1
      self1 out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draws]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draws
  (N : Std.Usize) (self : transcript.whole.Reader) :
  Result ((Array Std.U64 N) × transcript.whole.Reader)
  := do
  let out := Array.repeat N 0#u64
  let (c, s, out1) ←
    transcript.whole.Reader.draws_loop { start := 0#usize, «end» := N } self
      out
  ok (out1, { chain := c, rest := s })

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_e]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_e
  (self : transcript.whole.Reader) :
  Result (e.E × transcript.whole.Reader)
  := do
  let (a, self1) ← transcript.whole.Reader.draws 3#usize self
  ok (a, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::hints]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.hints
  (self : transcript.whole.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) Refusal) ×
    transcript.whole.Reader)
  := do
  let o ← core.slice.Slice.split_at_checked self.rest n
  let r ← core.option.Option.ok_or o check.Check.ProofShort
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (w, rest) := p
    ok (core.result.Result.Ok w, { self with rest })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) (core.convert.FromSame Refusal) residual
    ok (r1, self)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::words]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.words
  (self : transcript.whole.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, self1) ← transcript.whole.Reader.hints self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let self2 ← transcript.whole.Reader.absorb self1 val
    ok (core.result.Result.Ok val, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::in_turn]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.transcript.whole.in_turn_loop.body
  {N : Std.Usize} (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array e.E N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array e.E N)) (Array
    e.E N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← e.E.WORDS * i
    let i2 ← i1 + 0#usize
    let i3 ← Slice.index_usize w i2
    let i4 ← e.E.WORDS * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize w i5
    let i7 ← e.E.WORDS * i
    let i8 ← i7 + 2#usize
    let i9 ← Slice.index_usize w i8
    let a ←
      Array.update out i (Array.make 3#usize [ i3, i6, i9 ] : Array Std.U64
        3#usize)
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::transcript::whole::in_turn]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.transcript.whole.in_turn_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : Array e.E N) :
  Result (Array e.E N)
  := do
  loop
    (fun (iter1, out1) => transcript.whole.in_turn_loop.body w iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::transcript::whole::in_turn]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.in_turn
  (N : Std.Usize) (w : Slice Std.U64) : Result (Array e.E N) := do
  let out := Array.repeat N e.E.ZERO
  transcript.whole.in_turn_loop { start := 0#usize, «end» := N } w out

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_es]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_es
  (N : Std.Usize) (self : transcript.whole.Reader) :
  Result ((core.result.Result (Array e.E N) Refusal) × transcript.whole.Reader)
  := do
  let i ← e.E.WORDS * N
  let (r, self1) ← transcript.whole.Reader.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← transcript.whole.in_turn N val
    ok (core.result.Result.Ok a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array e.E N) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::array]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.array
  (N : Std.Usize) (self : transcript.whole.Reader) :
  Result ((core.result.Result (Array Std.U64 N) Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, self1) ← transcript.whole.Reader.words self N
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := Array.repeat N 0#u64
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U64 N) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_e]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_e
  (self : transcript.whole.Reader) :
  Result ((core.result.Result e.E Refusal) × transcript.whole.Reader)
  := do
  let (r, self1) ← transcript.whole.Reader.array 3#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_es]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_es_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : transcript.whole.Reader)
  (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (alloc.vec.Vec e.E)) (oracle.plain.keyed.Chain ×
    (Slice Std.U64) × (alloc.vec.Vec e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.chain, self.rest, out))
  | some _ =>
    let (e1, self1) ← transcript.whole.Reader.draw_e self
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, self1, out1))

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_es]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_es_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.whole.Reader)
  (out : alloc.vec.Vec e.E) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec e.E))
  := do
  loop
    (fun (iter1, self1, out1) => transcript.whole.Reader.draw_es_loop.body
      iter1 self1 out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_es]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_es
  (self : transcript.whole.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec e.E) × transcript.whole.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity e.E n
  let (c, s, out1) ←
    transcript.whole.Reader.draw_es_loop { start := 0#usize, «end» := n } self
      out
  ok (out1, { chain := c, rest := s })

/-- [aggregate_flat_verify_registered::transcript::whole::by_limbs]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.transcript.whole.by_limbs_loop.body
  (w : Slice Std.U64) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 0#usize * n
    let i2 ← i1 + i
    let i3 ← Slice.index_usize w i2
    let i4 ← 1#usize * n
    let i5 ← i4 + i
    let i6 ← Slice.index_usize w i5
    let i7 ← 2#usize * n
    let i8 ← i7 + i
    let i9 ← Slice.index_usize w i8
    let out1 ←
      alloc.vec.Vec.push out (Array.make 3#usize [ i3, i6, i9 ] : Array Std.U64
        3#usize)
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::transcript::whole::by_limbs]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.transcript.whole.by_limbs_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64) (n : Std.Usize)
  (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => transcript.whole.by_limbs_loop.body w n iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::transcript::whole::by_limbs]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.by_limbs
  (w : Slice Std.U64) (n : Std.Usize) : Result (alloc.vec.Vec e.E) := do
  let out := alloc.vec.Vec.with_capacity e.E n
  transcript.whole.by_limbs_loop { start := 0#usize, «end» := n } w n out

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_list]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_list
  (self : transcript.whole.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader)
  := do
  let i ← e.E.WORDS * n
  let (r, self1) ← transcript.whole.Reader.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← transcript.whole.by_limbs val n
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::grind_subfield]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.grind_subfield
  (self : transcript.whole.Reader) (i : Std.U32) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  ok (core.result.Result.Ok (), self)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_map]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_map
  (self : transcript.whole.Reader) :
  Result (transcript.whole.Map × transcript.whole.Reader)
  := do
  ok ((), self)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_whole]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_whole
  (N : Std.Usize) (self : transcript.whole.Reader) :
  Result ((core.result.Result (Array e.E N) Refusal) × transcript.whole.Reader)
  := do
  transcript.whole.Reader.read_es N self

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Map}::of]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Map.of
  (self : transcript.whole.Map) (e1 : e.E) : Result e.E := do
  ok e1

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_whole]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_whole
  (self : transcript.whole.Reader) :
  Result (e.E × transcript.whole.Reader)
  := do
  transcript.whole.Reader.draw_e self

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::grind]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.grind
  (self : transcript.whole.Reader) (bits : Std.U32) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  if bits = 0#u32
  then ok (core.result.Result.Ok (), self)
  else
    let (r, self1) ← transcript.whole.Reader.words self 1#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (word, self2) ← transcript.whole.Reader.draw self1
      let i ← core.num.U64.trailing_zeros word
      let r1 ← need (i >= bits) check.Check.Grinding
      ok (r1, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_root]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_root
  (self : transcript.whole.Reader) :
  Result ((core.result.Result (Array Std.U64 4#usize) Refusal) ×
    transcript.whole.Reader)
  := do
  transcript.whole.Reader.array 4#usize self

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::tree_start]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.tree_start
  (self : transcript.whole.Reader) : Result oracle.plain.keyed.Start := do
  oracle.plain.keyed.Chain.tree_start self.chain

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_f]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_f
  (self : transcript.whole.Reader) :
  Result (fq.F × transcript.whole.Reader)
  := do
  let (a, self1) ← transcript.whole.Reader.draws 9#usize self
  let f ← fq.F.from_draw a
  ok (f, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::draw_fp]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.draw_fp
  (self : transcript.whole.Reader) :
  Result (fp.Fp × transcript.whole.Reader)
  := do
  let (a, self1) ← transcript.whole.Reader.draws 5#usize self
  let f ← fp.Fp.from_words a
  ok (f, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_f]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_f
  (self : transcript.whole.Reader) :
  Result ((core.result.Result fq.F Refusal) × transcript.whole.Reader)
  := do
  let (r, self1) ← transcript.whole.Reader.array 5#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ← fq.F.from_words val
    ok (core.result.Result.Ok f, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fq.F (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::read_fp]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.read_fp
  (self : transcript.whole.Reader) :
  Result ((core.result.Result fp.Fp Refusal) × transcript.whole.Reader)
  := do
  let (r, self1) ← transcript.whole.Reader.array 5#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ← fp.Fp.from_words val
    ok (core.result.Result.Ok f, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fp.Fp (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::finish]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.finish
  (self : transcript.whole.Reader) :
  Result (core.result.Result Unit Refusal)
  := do
  let b ← core.slice.Slice.is_empty self.rest
  need b check.Check.ProofLong

/-- [aggregate_flat_verify_registered::transcript::whole::{aggregate_flat_verify_registered::transcript::whole::Reader<'a>}::keyed]:
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
def _root_.aggregate_flat_verify_registered.transcript.whole.Reader.keyed
  («class» : Std.U8) (statement1 : Slice Std.U64) (proof : Slice Std.U64) :
  Result transcript.whole.Reader
  := do
  let a ← oracle.plain.keyed.statement_key «class» statement1
  let c ← oracle.plain.keyed.Chain.keyed a «class»
  transcript.whole.Reader.absorb { chain := c, rest := proof } statement1

end aggregate_flat_verify_registered
