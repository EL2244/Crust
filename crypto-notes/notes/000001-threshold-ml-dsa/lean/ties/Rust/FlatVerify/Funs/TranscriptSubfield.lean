-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify.Types
import Rust.FlatVerify.Funs.E
import Rust.FlatVerify.Funs.Fp
import Rust.FlatVerify.Funs.Fq
import Rust.FlatVerify.Funs.Lib
import Rust.FlatVerify.Funs.Pins
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- [aggregate_flat_verify::transcript::subfield::nonce_check]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.nonce_check
  (bits : Std.U32) (first : Bool) : Result check.Check := do
  if first
  then ok check.Check.FirstNonce
  else
    match bits with
    | 6#uscalar => ok check.Check.RingNonce
    | 18#uscalar => ok check.Check.LinkNonce
    | 19#uscalar => ok check.Check.ZerocheckNonce
    | 21#uscalar => ok check.Check.SkipNonce
    | 16#uscalar => ok check.Check.Grinding
    | _ => ok check.Check.PointNonce

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::grind]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.grind
  (self : transcript.subfield.Reader) (bits : Std.U32) :
  Result ((core.result.Result Unit Refusal) × transcript.subfield.Reader)
  := do
  let check1 ← transcript.subfield.nonce_check bits self.first
  let (r, t) ← aggregate_verify.outer.shared.Transcript.nonce self.outer bits
  let b ← core.result.Result.is_ok r
  let r1 ← need b check1
  ok (r1, { self with outer := t, fresh := false, first := false })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::grind_subfield]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.grind_subfield
  (self : transcript.subfield.Reader) (bits : Std.U32) :
  Result ((core.result.Result Unit Refusal) × transcript.subfield.Reader)
  := do
  transcript.subfield.Reader.grind self bits

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw
  (self : transcript.subfield.Reader) :
  Result (Std.U64 × transcript.subfield.Reader)
  := do
  let (i, t) ← aggregate_verify.outer.shared.Transcript.word self.outer
  ok (i, { self with outer := t, fresh := false })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draws]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draws_loop.body
  {N : Std.Usize} (self : transcript.subfield.Reader) (out : Array Std.U64 N)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (transcript.subfield.Reader × (Array Std.U64 N) ×
    (core.ops.range.Range Std.Usize)) (aggregate_verify.oracle.plain.Chain ×
    (Slice Std.U64) × Std.Usize × Std.Usize × (Slice Std.U64) × Bool × Bool ×
    Bool × (Array Std.U64 N)))
  := do
  let r := self.outer
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (r.chain, r.block, r.block_bits, r.taken, r.rest, self.fresh,
      self.missed, self.first, out))
  | some i =>
    let (i1, self1) ← transcript.subfield.Reader.draw self
    let a ← Array.update out i i1
    ok (cont (self1, a, iter1))

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draws]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draws_loop
  {N : Std.Usize} (self : transcript.subfield.Reader) (out : Array Std.U64 N)
  (iter : core.ops.range.Range Std.Usize) :
  Result (aggregate_verify.oracle.plain.Chain × (Slice Std.U64) × Std.Usize ×
    Std.Usize × (Slice Std.U64) × Bool × Bool × Bool × (Array Std.U64 N))
  := do
  loop
    (fun (self1, out1, iter1) => transcript.subfield.Reader.draws_loop.body
      self1 out1 iter1)
    (self, out, iter)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draws]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draws
  (N : Std.Usize) (self : transcript.subfield.Reader) :
  Result ((Array Std.U64 N) × transcript.subfield.Reader)
  := do
  let out := Array.repeat N 0#u64
  let (c, s, i, i1, s1, b, b1, b2, out1) ←
    transcript.subfield.Reader.draws_loop self out
      { start := 0#usize, «end» := N }
  ok (out1,
    {
      outer :=
        { chain := c, block := s, block_bits := i, taken := i1, rest := s1 },
      fresh := b,
      missed := b1,
      first := b2
    })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::coin]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.coin
  (N : Std.Usize) (self : transcript.subfield.Reader) :
  Result ((Array Std.U64 N) × transcript.subfield.Reader)
  := do
  if self.fresh
  then
    let (r, self1) ←
      transcript.subfield.Reader.grind self pins.level1.GRIND_EACH
    let failed ← core.result.Result.is_err r
    transcript.subfield.Reader.draws N
      { self1 with missed := (self1.missed || failed) }
  else transcript.subfield.Reader.draws N self

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_e]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_e
  (self : transcript.subfield.Reader) :
  Result (e.E × transcript.subfield.Reader)
  := do
  let (a, self1) ← transcript.subfield.Reader.coin 2#usize self
  let a1 ← aggregate_verify.outer.shared.embed a
  ok (a1, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_es]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_es_loop.body
  (self : transcript.subfield.Reader) (out : alloc.vec.Vec e.E)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (transcript.subfield.Reader × (alloc.vec.Vec e.E) ×
    (core.ops.range.Range Std.Usize)) (aggregate_verify.oracle.plain.Chain ×
    (Slice Std.U64) × Std.Usize × Std.Usize × (Slice Std.U64) × Bool × Bool ×
    Bool × (alloc.vec.Vec e.E)))
  := do
  let r := self.outer
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (r.chain, r.block, r.block_bits, r.taken, r.rest, self.fresh,
      self.missed, self.first, out))
  | some _ =>
    let (e1, self1) ← transcript.subfield.Reader.draw_e self
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (self1, out1, iter1))

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_es]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_es_loop
  (self : transcript.subfield.Reader) (out : alloc.vec.Vec e.E)
  (iter : core.ops.range.Range Std.Usize) :
  Result (aggregate_verify.oracle.plain.Chain × (Slice Std.U64) × Std.Usize ×
    Std.Usize × (Slice Std.U64) × Bool × Bool × Bool × (alloc.vec.Vec e.E))
  := do
  loop
    (fun (self1, out1, iter1) => transcript.subfield.Reader.draw_es_loop.body
      self1 out1 iter1)
    (self, out, iter)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_es]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_es
  (self : transcript.subfield.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec e.E) × transcript.subfield.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity e.E n
  let (c, s, i, i1, s1, b, b1, b2, out1) ←
    transcript.subfield.Reader.draw_es_loop self out
      { start := 0#usize, «end» := n }
  ok (out1,
    {
      outer :=
        { chain := c, block := s, block_bits := i, taken := i1, rest := s1 },
      fresh := b,
      missed := b1,
      first := b2
    })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::hints]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.hints
  (self : transcript.subfield.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) Refusal) ×
    transcript.subfield.Reader)
  := do
  let (r, t) ← aggregate_verify.outer.shared.Transcript.hint self.outer n
  match r with
  | core.result.Result.Ok w =>
    ok (core.result.Result.Ok w, { self with outer := t })
  | core.result.Result.Err _ =>
    ok (core.result.Result.Err check.Check.ProofShort,
      { self with outer := t })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::absorb]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.absorb
  (self : transcript.subfield.Reader) (words1 : Slice Std.U64) :
  Result transcript.subfield.Reader
  := do
  let t ← aggregate_verify.outer.shared.Transcript.absorb self.outer words1
  ok { self with outer := t, fresh := true }

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::words]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.words
  (self : transcript.subfield.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) Refusal) ×
    transcript.subfield.Reader)
  := do
  let (r, self1) ← transcript.subfield.Reader.hints self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let self2 ← transcript.subfield.Reader.absorb self1 val
    ok (core.result.Result.Ok val, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify::transcript::subfield::by_limbs]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.by_limbs_loop.body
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
    let i1 ← Slice.index_usize w i
    let i2 ← n + i
    let i3 ← Slice.index_usize w i2
    let a ← aggregate_verify.outer.shared.embed (Array.make 2#usize [ i1, i3 ])
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify::transcript::subfield::by_limbs]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.by_limbs_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64) (n : Std.Usize)
  (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => transcript.subfield.by_limbs_loop.body w n iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify::transcript::subfield::by_limbs]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.by_limbs
  (w : Slice Std.U64) (n : Std.Usize) : Result (alloc.vec.Vec e.E) := do
  let out := alloc.vec.Vec.with_capacity e.E n
  transcript.subfield.by_limbs_loop { start := 0#usize, «end» := n } w n out

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_list]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_list
  (self : transcript.subfield.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.subfield.Reader)
  := do
  let i ← 2#usize * n
  let (r, self1) ← transcript.subfield.Reader.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← transcript.subfield.by_limbs val n
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::array]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.array
  (N : Std.Usize) (self : transcript.subfield.Reader) :
  Result ((core.result.Result (Array Std.U64 N) Refusal) ×
    transcript.subfield.Reader)
  := do
  let (r, self1) ← transcript.subfield.Reader.words self N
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

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_e]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_e
  (self : transcript.subfield.Reader) :
  Result ((core.result.Result e.E Refusal) × transcript.subfield.Reader)
  := do
  let (r, self1) ← transcript.subfield.Reader.array 2#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← aggregate_verify.outer.shared.embed val
    ok (core.result.Result.Ok a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify::transcript::subfield::in_turn]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.in_turn_loop.body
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
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize w i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize w i4
    let a ← aggregate_verify.outer.shared.embed (Array.make 2#usize [ i2, i5 ])
    let a1 ← Array.update out i a
    ok (cont (iter1, a1))

/-- [aggregate_flat_verify::transcript::subfield::in_turn]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.in_turn_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : Array e.E N) :
  Result (Array e.E N)
  := do
  loop
    (fun (iter1, out1) => transcript.subfield.in_turn_loop.body w iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify::transcript::subfield::in_turn]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.in_turn
  (N : Std.Usize) (w : Slice Std.U64) : Result (Array e.E N) := do
  let out := Array.repeat N e.E.ZERO
  transcript.subfield.in_turn_loop { start := 0#usize, «end» := N } w out

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_es]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_es
  (N : Std.Usize) (self : transcript.subfield.Reader) :
  Result ((core.result.Result (Array e.E N) Refusal) ×
    transcript.subfield.Reader)
  := do
  let i ← 2#usize * N
  let (r, self1) ← transcript.subfield.Reader.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← transcript.subfield.in_turn N val
    ok (core.result.Result.Ok a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array e.E N) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify::transcript::subfield::named]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.named
  (failed : aggregate_verify.outer.shared.Failed) : Result Refusal := do
  match failed with
  | aggregate_verify.outer.shared.Failed.Shape => ok check.Check.Opening
  | aggregate_verify.outer.shared.Failed.Length => ok check.Check.ProofShort
  | aggregate_verify.outer.shared.Failed.Check c =>
    match c with
    | aggregate_verify.base.Check.Accumulator => ok check.Check.Opening
    | aggregate_verify.base.Check.AccumulatorPadding => ok check.Check.Opening
    | aggregate_verify.base.Check.DirectRow => ok check.Check.Opening
    | aggregate_verify.base.Check.EqualPoints => ok check.Check.Opening
    | aggregate_verify.base.Check.FoldOne => ok check.Check.Opening
    | aggregate_verify.base.Check.Grinding => ok check.Check.OpeningNonce
    | aggregate_verify.base.Check.InnerProof => ok check.Check.Opening
    | aggregate_verify.base.Check.Layout => ok check.Check.Opening
    | aggregate_verify.base.Check.Length => ok check.Check.Opening
    | aggregate_verify.base.Check.Level => ok check.Check.Opening
    | aggregate_verify.base.Check.Lincheck => ok check.Check.Opening
    | aggregate_verify.base.Check.MatrixClaim => ok check.Check.Opening
    | aggregate_verify.base.Check.Merkle => ok check.Check.OpeningPaths
    | aggregate_verify.base.Check.MiddleProof => ok check.Check.Opening
    | aggregate_verify.base.Check.NonceBlock => ok check.Check.NonceBlock
    | aggregate_verify.base.Check.OpeningFinal => ok check.Check.OpeningEnd
    | aggregate_verify.base.Check.OpeningPoint => ok check.Check.Opening
    | aggregate_verify.base.Check.OpeningValue => ok check.Check.Opening
    | aggregate_verify.base.Check.RepeatedKey => ok check.Check.Opening
    | aggregate_verify.base.Check.Rows => ok check.Check.Opening
    | aggregate_verify.base.Check.Slices => ok check.Check.Slices
    | aggregate_verify.base.Check.Statement => ok check.Check.Opening
    | aggregate_verify.base.Check.StatementLength => ok check.Check.Opening
    | aggregate_verify.base.Check.SystemByte => ok check.Check.Opening
    | aggregate_verify.base.Check.TypeCode => ok check.Check.Opening
    | aggregate_verify.base.Check.UnusedCode => ok check.Check.Opening

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::over]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.over
  («class» : Std.U8) (statement1 : Slice Std.U64) (nonce_bits : Std.Usize)
  (proof : Slice Std.U64) :
  Result (core.result.Result transcript.subfield.Reader Refusal)
  := do
  let r ←
    aggregate_verify.outer.shared.Transcript.new «class» statement1 nonce_bits
      proof
  match r with
  | core.result.Result.Ok t =>
    ok (core.result.Result.Ok
      { outer := t, fresh := true, missed := false, first := true })
  | core.result.Result.Err failed =>
    let r1 ← transcript.subfield.named failed
    ok (core.result.Result.Err r1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_fp]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_fp
  (self : transcript.subfield.Reader) :
  Result (fp.Fp × transcript.subfield.Reader)
  := do
  let (a, self1) ← transcript.subfield.Reader.draws 4#usize self
  let f ← fp.Fp.from_words a
  ok (f, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_fp]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_fp
  (self : transcript.subfield.Reader) :
  Result ((core.result.Result fp.Fp Refusal) × transcript.subfield.Reader)
  := do
  let (r, self1) ← transcript.subfield.Reader.array 4#usize self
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

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_f]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_f
  (self : transcript.subfield.Reader) :
  Result (fq.F × transcript.subfield.Reader)
  := do
  let (a, self1) ← transcript.subfield.Reader.draws 6#usize self
  let f ← fq.F.from_draw a
  ok (f, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_f]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_f
  (self : transcript.subfield.Reader) :
  Result ((core.result.Result fq.F Refusal) × transcript.subfield.Reader)
  := do
  let (r, self1) ← transcript.subfield.Reader.array 3#usize self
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

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_map]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_map
  (self : transcript.subfield.Reader) :
  Result (transcript.subfield.Map × transcript.subfield.Reader)
  := do
  let (rho, self1) ← transcript.subfield.Reader.coin 2#usize self
  let p ← aggregate_verify.outer.shared.Projection.new rho
  ok (p, self1)

/-- [aggregate_flat_verify::transcript::subfield::whole_in_turn]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.whole_in_turn_loop.body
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
    let i1 ← 4#usize * i
    let i2 ← Slice.index_usize w i1
    let i3 ← 4#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize w i4
    let i6 ← 4#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Slice.index_usize w i7
    let i9 ← 4#usize * i
    let i10 ← i9 + 3#usize
    let i11 ← Slice.index_usize w i10
    let a ←
      Array.update out i (Array.make 4#usize [ i2, i5, i8, i11 ] : Array
        Std.U64 4#usize)
    ok (cont (iter1, a))

/-- [aggregate_flat_verify::transcript::subfield::whole_in_turn]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.whole_in_turn_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : Array e.E N) :
  Result (Array e.E N)
  := do
  loop
    (fun (iter1, out1) => transcript.subfield.whole_in_turn_loop.body w iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify::transcript::subfield::whole_in_turn]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.whole_in_turn
  (N : Std.Usize) (w : Slice Std.U64) : Result (Array e.E N) := do
  let out := Array.repeat N e.E.ZERO
  transcript.subfield.whole_in_turn_loop { start := 0#usize, «end» := N } w out

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::read_whole]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.read_whole
  (N : Std.Usize) (self : transcript.subfield.Reader) :
  Result ((core.result.Result (Array e.E N) Refusal) ×
    transcript.subfield.Reader)
  := do
  let i ← 4#usize * N
  let (r, self1) ← transcript.subfield.Reader.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← transcript.subfield.whole_in_turn N val
    ok (core.result.Result.Ok a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array e.E N) (core.convert.FromSame Refusal) residual
    ok (r1, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Map}::of]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Map.of
  (self : transcript.subfield.Map) (e1 : e.E) : Result e.E := do
  let a ← aggregate_verify.outer.shared.Projection.of self e1
  let a1 ← aggregate_verify.outer.shared.embed a
  ok a1

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::draw_whole]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.draw_whole
  (self : transcript.subfield.Reader) :
  Result (e.E × transcript.subfield.Reader)
  := do
  let (a, self1) ← transcript.subfield.Reader.coin 4#usize self
  ok (a, self1)

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::finish]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.finish
  (self : transcript.subfield.Reader) :
  Result (core.result.Result Unit Refusal)
  := do
  let r ← need (¬ self.missed) check.Check.Grinding
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← aggregate_verify.outer.shared.Transcript.finish self.outer
    match r1 with
    | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
    | core.result.Result.Err f =>
      match f with
      | aggregate_verify.outer.shared.Failed.Shape =>
        ok (core.result.Result.Err check.Check.NoncesLeft)
      | aggregate_verify.outer.shared.Failed.Length =>
        ok (core.result.Result.Err check.Check.ProofLong)
      | aggregate_verify.outer.shared.Failed.Check _ =>
        ok (core.result.Result.Err check.Check.NoncesLeft)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify::transcript::subfield::down]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.down (e1 : e.E) : Result (Array Std.U64 2#usize) := do
  let a := Array.repeat 2#usize 0#u64
  let p ← aggregate_verify.outer.shared.Projection.new a
  aggregate_verify.outer.shared.Projection.of p e1

/-- [aggregate_flat_verify::transcript::subfield::all_down]: loop body 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.transcript.subfield.all_down_loop.body
  (point : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let e1 ← Slice.index_usize point i
    let a ← transcript.subfield.down e1
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify::transcript::subfield::all_down]: loop 0:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.transcript.subfield.all_down_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice e.E)
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, out1) => transcript.subfield.all_down_loop.body point iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify::transcript::subfield::all_down]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.all_down
  (point : Slice e.E) : Result (alloc.vec.Vec (Array Std.U64 2#usize)) := do
  let i := Slice.len point
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 2#usize) i
  let i1 := Slice.len point
  transcript.subfield.all_down_loop { start := 0#usize, «end» := i1 } point out

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::open]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.open
  (self : transcript.subfield.Reader)
  (shapes : ((Slice (Array Std.Usize 4#usize)) × Std.Usize))
  (first : aggregate_verify.outer.shared.First)
  (p : ((Slice e.E) × (Slice e.E))) (value : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.subfield.Reader)
  := do
  let (point, bit) := p
  let v ← transcript.subfield.all_down point
  let s := alloc.vec.Vec.deref v
  let v1 ← transcript.subfield.all_down bit
  let s1 := alloc.vec.Vec.deref v1
  let a ← transcript.subfield.down value
  let (r, t) ←
    aggregate_verify.outer.shared.Transcript.open self.outer shapes first (s,
      s1) a
  match r with
  | core.result.Result.Ok _ =>
    ok (core.result.Result.Ok (), { self with outer := t })
  | core.result.Result.Err failed =>
    let r1 ← transcript.subfield.named failed
    ok (core.result.Result.Err r1, { self with outer := t })

/-- [aggregate_flat_verify::transcript::subfield::{aggregate_flat_verify::transcript::subfield::Reader<'a>}::first]:
    Source: 'aggregate/flat-verify/src/transcript/subfield.rs' -/
def _root_.aggregate_flat_verify.transcript.subfield.Reader.impl.first
  (self : transcript.subfield.Reader) :
  Result ((core.result.Result aggregate_verify.outer.shared.First Refusal) ×
    transcript.subfield.Reader)
  := do
  let (r, t) ← aggregate_verify.outer.shared.Transcript.first self.outer
  match r with
  | core.result.Result.Ok first =>
    ok (core.result.Result.Ok first, { self with outer := t })
  | core.result.Result.Err failed =>
    let r1 ← transcript.subfield.named failed
    ok (core.result.Result.Err r1, { self with outer := t })

end aggregate_flat_verify
