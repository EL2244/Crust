-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterKeccakLayers
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::keccak_layers::clog2]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.clog2_loop.body
  (n : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 1#usize <<< k
  if i < n
  then let k1 ← k + 1#usize
       ok (cont k1)
  else ok (done k)

/-- [aggregate_verify::outer::keccak_layers::clog2]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.clog2_loop
  (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun k1 => outer.keccak_layers.clog2_loop.body n k1)
    k

/-- [aggregate_verify::outer::keccak_layers::clog2]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.keccak_layers.clog2 (n : Std.Usize) : Result Std.Usize := do
  outer.keccak_layers.clog2_loop n 0#usize

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::of]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.of
  (lay : base.Layout) :
  Result (core.result.Result outer.keccak_layers.Sizes base.Error)
  := do
  let b : Bool ←
    if lay.lu >= 4#usize
    then
      do
      let i ← lay.nb + lay.na
      if i >= 1#usize
      then
        if lay.nn <= lay.nb
        then let i1 ← lay.lu + 6#usize
             ok (lay.mu >= i1)
        else ok false
      else ok false
    else ok false
  let r ← base.check b base.Check.Layout
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lay.nb + lay.na
    let lf ← outer.keccak_layers.clog2 i
    let i1 ← lay.mu - 6#usize
    let lb ← i1 - lay.lu
    let b1 : Bool ←
      if lf <= lb
      then if lb < 32#usize
           then ok (lay.lu < 32#usize)
           else ok false
      else ok false
    let r1 ← base.check b1 base.Check.Layout
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← lay.lu + 1#usize
      let i3 ← i2 + lf
      ok (core.result.Result.Ok
        {
          lu := lay.lu,
          lf,
          v := i3,
          lb,
          nn := lay.nn,
          nb := lay.nb,
          na := lay.na
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.keccak_layers.Sizes (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      outer.keccak_layers.Sizes (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::outer::keccak_layers::eq_bits]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_bits_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (r : Slice F) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (e : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some k =>
    let i ← x >>> k
    let i1 ← lift (i &&& 1#usize)
    let t ←
      if i1 = 1#usize
      then Slice.index_usize r k
      else
        do
        let t1 ← Slice.index_usize r k
        let t2 ← subfieldFeInst.ONE
        subfieldFeInst.coreopsarithAddInst.add t2 t1
    let e1 ← subfieldFeInst.coreopsarithMulInst.mul e t
    ok (cont (iter1, e1))

/-- [aggregate_verify::outer::keccak_layers::eq_bits]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_bits_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (r : Slice F) (x : Std.Usize) 
  (e : F) :
  Result F
  := do
  loop
    (fun (iter1, e1) => outer.keccak_layers.eq_bits_loop.body subfieldFeInst r
      x iter1 e1)
    (iter, e)

/-- [aggregate_verify::outer::keccak_layers::eq_bits]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.eq_bits
  {F : Type} (subfieldFeInst : subfield.Fe F) (r : Slice F) (x : Std.Usize) :
  Result F
  := do
  let e ← subfieldFeInst.ONE
  let i := Slice.len r
  outer.keccak_layers.eq_bits_loop subfieldFeInst
    { start := 0#usize, «end» := i } r x e

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::class_banks]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.class_banks
  (self : outer.keccak_layers.Sizes) (cls : Std.Usize) :
  Result (core.ops.range.Range Std.Usize)
  := do
  match cls.val with
  | 0 => ok { start := 0#usize, «end» := self.nn }
  | 1 => ok { start := self.nn, «end» := self.nb }
  | 2 => let i ← self.nb + self.na
         ok { start := self.nb, «end» := i }
  | _ =>
    let i ← self.nb + self.na
    let i1 ← 1#usize <<< self.lf
    ok { start := i, «end» := i1 }

/-- [aggregate_verify::outer::keccak_layers::kind_cls]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.kind_cls (kind : Std.U8) : Result Std.Usize := do
  let i ← lift (kind &&& 3#u8)
  ok (UScalar.cast .Usize i)

/-- [aggregate_verify::outer::keccak_layers::kind_j]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.kind_j (kind : Std.U8) : Result Std.Usize := do
  let i ← kind >>> 2#i32
  let i1 ← lift (i &&& 1#u8)
  ok (UScalar.cast .Usize i1)

/-- [aggregate_verify::outer::keccak_layers::below]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.below_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (n : Std.Usize)
  (w : Slice (Array F 2#usize)) (iter : core.ops.range.Range Std.Usize)
  (part : F) (all : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) (F × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (part, all))
  | some k =>
    let a ← Slice.index_usize w k
    let zero ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize w k
    let one ← Array.index_usize a1 1#usize
    let i ← n >>> k
    let i1 ← lift (i &&& 1#usize)
    let part1 ←
      if i1 = 1#usize
      then
        do
        let t ← subfieldFeInst.coreopsarithMulInst.mul zero all
        let t1 ← subfieldFeInst.coreopsarithMulInst.mul one part
        subfieldFeInst.coreopsarithAddInst.add t t1
      else subfieldFeInst.coreopsarithMulInst.mul zero part
    let t ← subfieldFeInst.coreopsarithAddInst.add zero one
    let all1 ← subfieldFeInst.coreopsarithMulInst.mul all t
    ok (cont (iter1, part1, all1))

/-- [aggregate_verify::outer::keccak_layers::below]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.below_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (w : Slice (Array F 2#usize)) (part : F) (all : F) :
  Result (F × F)
  := do
  loop
    (fun (iter1, part1, all1) => outer.keccak_layers.below_loop.body
      subfieldFeInst n w iter1 part1 all1)
    (iter, part, all)

/-- [aggregate_verify::outer::keccak_layers::below]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.below
  {F : Type} (subfieldFeInst : subfield.Fe F) (n : Std.Usize)
  (w : Slice (Array F 2#usize)) :
  Result F
  := do
  let part ← subfieldFeInst.ZERO
  let all ← subfieldFeInst.ONE
  let i := Slice.len w
  let (part1, all1) ←
    outer.keccak_layers.below_loop subfieldFeInst
      { start := 0#usize, «end» := i } n w part all
  let i1 := Slice.len w
  let i2 ← n >>> i1
  if i2 = 0#usize
  then ok part1
  else ok all1

/-- [aggregate_verify::outer::keccak_layers::bank_sum]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.bank_sum
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (banks : core.ops.range.Range Std.Usize) (w : Slice (Array F 2#usize)) :
  Result F
  := do
  if banks.start >= banks.end
  then subfieldFeInst.ZERO
  else
    let t ← outer.keccak_layers.below subfieldFeInst banks.end w
    let t1 ← outer.keccak_layers.below subfieldFeInst banks.start w
    subfieldFeInst.coreopsarithAddInst.add t t1

/-- [aggregate_verify::outer::keccak_layers::round_chal]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.round_chal
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (deg : Std.U32) :
  Result ((core.result.Result F base.Error) × T1)
  := do
  let (r, tx1) ← FrontTxInst.pow tx deg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => FrontTxInst.chal tx1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        F (core.convert.FromSame base.Error) residual
    ok (r1, tx1)

/-- [aggregate_verify::outer::keccak_layers::eq_factors]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_factors_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (r : Slice F)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array F 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    F 2#usize))) (alloc.vec.Vec (Array F 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some k =>
    let t ← Slice.index_usize r k
    let t1 ← subfieldFeInst.ONE
    let t2 ← subfieldFeInst.coreopsarithAddInst.add t1 t
    let t3 ← Slice.index_usize r k
    let factors1 ←
      alloc.vec.Vec.push factors (Array.make 2#usize [ t2, t3 ] : Array F
        2#usize)
    ok (cont (iter1, factors1))

/-- [aggregate_verify::outer::keccak_layers::eq_factors]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_factors_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (r : Slice F)
  (factors : alloc.vec.Vec (Array F 2#usize)) :
  Result (alloc.vec.Vec (Array F 2#usize))
  := do
  loop
    (fun (iter1, factors1) => outer.keccak_layers.eq_factors_loop.body
      subfieldFeInst r iter1 factors1)
    (iter, factors)

/-- [aggregate_verify::outer::keccak_layers::eq_factors]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.eq_factors
  {F : Type} (subfieldFeInst : subfield.Fe F) (r : Slice F) :
  Result (alloc.vec.Vec (Array F 2#usize))
  := do
  let i := Slice.len r
  let factors := alloc.vec.Vec.with_capacity (Array F 2#usize) i
  let i1 := Slice.len r
  outer.keccak_layers.eq_factors_loop subfieldFeInst
    { start := 0#usize, «end» := i1 } r factors

/-- [aggregate_verify::outer::keccak_layers::lam_dot]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.lam_dot_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (lam : Array F 64#usize)
  (w : Std.U64) (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some z =>
    let i ← w >>> z
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let t ← Array.index_usize lam z
      let s1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign s t
      ok (cont (iter1, s1))
    else ok (cont (iter1, s))

/-- [aggregate_verify::outer::keccak_layers::lam_dot]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.lam_dot_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (lam : Array F 64#usize)
  (w : Std.U64) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => outer.keccak_layers.lam_dot_loop.body subfieldFeInst
      lam w iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::keccak_layers::lam_dot]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.lam_dot
  {F : Type} (subfieldFeInst : subfield.Fe F) (lam : Array F 64#usize)
  (w : Std.U64) :
  Result F
  := do
  let s ← subfieldFeInst.ZERO
  outer.keccak_layers.lam_dot_loop subfieldFeInst
    { start := 0#usize, «end» := 64#usize } lam w s

/-- [aggregate_verify::outer::keccak_layers::eq_array]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_array_loop0_loop0.body
  {F : Type} {N : Std.Usize} (subfieldFeInst : subfield.Fe F) (k : Std.Usize)
  (rk : F) (iter : core.ops.range.Range Std.Usize) (t : Array F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F N)) (Array F
    N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some x =>
    let t1 ← Array.index_usize t x
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t1 rk
    let i ← 1#usize <<< k
    let i1 ← x + i
    let t3 ← Array.update t i1 t2
    let t4 ← Array.index_usize t3 x
    let i2 ← 1#usize <<< k
    let i3 ← x + i2
    let t5 ← Array.index_usize t3 i3
    let t6 ← subfieldFeInst.coreopsarithAddInst.add t4 t5
    let a ← Array.update t3 x t6
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::eq_array]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_array_loop0_loop0
  {F : Type} {N : Std.Usize} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (t : Array F N) (k : Std.Usize)
  (rk : F) :
  Result (Array F N)
  := do
  loop
    (fun (iter1, t1) => outer.keccak_layers.eq_array_loop0_loop0.body
      subfieldFeInst k rk iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::keccak_layers::eq_array]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_array_loop0.body
  {F : Type} {N : Std.Usize} (subfieldFeInst : subfield.Fe F) (r : Slice F)
  (iter : core.ops.range.Range Std.Usize) (t : Array F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F N)) (Array F
    N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let rk ← Slice.index_usize r k
    let i ← 1#usize <<< k
    let t1 ←
      outer.keccak_layers.eq_array_loop0_loop0 subfieldFeInst
        { start := 0#usize, «end» := i } t k rk
    ok (cont (iter1, t1))

/-- [aggregate_verify::outer::keccak_layers::eq_array]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_array_loop0
  {F : Type} {N : Std.Usize} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (r : Slice F) (t : Array F N) :
  Result (Array F N)
  := do
  loop
    (fun (iter1, t1) => outer.keccak_layers.eq_array_loop0.body subfieldFeInst
      r iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::keccak_layers::eq_array]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.eq_array
  {F : Type} (N : Std.Usize) (subfieldFeInst : subfield.Fe F) (r : Slice F) :
  Result (Array F N)
  := do
  let t ← subfieldFeInst.ZERO
  let t1 := Array.repeat N t
  let t2 ← subfieldFeInst.ONE
  let a ← Array.update t1 0#usize t2
  let i := Slice.len r
  outer.keccak_layers.eq_array_loop0 subfieldFeInst
    { start := 0#usize, «end» := i } r a

/-- [aggregate_verify::outer::keccak_layers::lam_table]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.lam_table
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize) :
  Result (Array F 64#usize)
  := do
  let s ← lift (Array.to_slice rz)
  outer.keccak_layers.eq_array 64#usize subfieldFeInst s

/-- [aggregate_verify::outer::keccak_layers::pi]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.pi (l : Std.Usize) : Result Std.Usize := do
  let x ← l % 5#usize
  let y ← l / 5#usize
  let i ← 2#usize * x
  let i1 ← 3#usize * y
  let i2 ← i + i1
  let i3 ← i2 % 5#usize
  let i4 ← 5#usize * i3
  y + i4

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (iter : core.ops.range.Range Std.Usize)
  (own : Array F 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 25#usize))
    (Array F 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let i ← outer.keccak_layers.pi l
    let t ← Array.index_usize gam i
    let i1 ← Array.index_usize shake.RHO l
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 % 64#usize
    let t1 ← Array.index_usize rr i3
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let a ← Array.update own l t2
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (own : Array F 25#usize) :
  Result (Array F 25#usize)
  := do
  loop
    (fun (iter1, own1) => outer.keccak_layers.theta_terms_loop0.body
      subfieldFeInst gam rr iter1 own1)
    (iter, own)

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop body 2:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop1_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (own : Array F 25#usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some y =>
    let i ← x + 4#usize
    let i1 ← i % 5#usize
    let i2 ← 5#usize * y
    let l ← i1 + i2
    let i3 ← x + 1#usize
    let i4 ← i3 % 5#usize
    let i5 ← 5#usize * y
    let i6 ← i4 + i5
    let t1 ← Array.index_usize own i6
    let t2 ← subfieldFeInst.coreopsarithAddInst.add t t1
    let i7 ← outer.keccak_layers.pi l
    let t3 ← Array.index_usize gam i7
    let i8 ← Array.index_usize shake.RHO l
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← i9 + 1#usize
    let i11 ← i10 % 64#usize
    let t4 ← Array.index_usize rr i11
    let t5 ← subfieldFeInst.coreopsarithMulInst.mul t3 t4
    let t6 ← subfieldFeInst.coreopsarithAddInst.add t2 t5
    ok (cont (iter1, t6))

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop 2:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop1_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (own : Array F 25#usize) (x : Std.Usize) (t : F) :
  Result F
  := do
  loop
    (fun (iter1, t1) => outer.keccak_layers.theta_terms_loop1_loop0.body
      subfieldFeInst gam rr own x iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop1.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (own : Array F 25#usize)
  (iter : core.ops.range.Range Std.Usize) (column : Array F 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 5#usize))
    (Array F 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some x =>
    let t ← subfieldFeInst.ZERO
    let t1 ←
      outer.keccak_layers.theta_terms_loop1_loop0 subfieldFeInst
        { start := 0#usize, «end» := 5#usize } gam rr own x t
    let a ← Array.update column x t1
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::theta_terms]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.theta_terms_loop1
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (own : Array F 25#usize) (column : Array F 5#usize) :
  Result (Array F 5#usize)
  := do
  loop
    (fun (iter1, column1) => outer.keccak_layers.theta_terms_loop1.body
      subfieldFeInst gam rr own iter1 column1)
    (iter, column)

/-- [aggregate_verify::outer::keccak_layers::theta_terms]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.theta_terms
  {F : Type} (subfieldFeInst : subfield.Fe F) (gam : Array F 25#usize)
  (rr : Array F 64#usize) :
  Result ((Array F 25#usize) × (Array F 5#usize))
  := do
  let t ← subfieldFeInst.ZERO
  let own := Array.repeat 25#usize t
  let own1 ←
    outer.keccak_layers.theta_terms_loop0 subfieldFeInst
      { start := 0#usize, «end» := 25#usize } gam rr own
  let t1 ← subfieldFeInst.ZERO
  let column := Array.repeat 5#usize t1
  let column1 ←
    outer.keccak_layers.theta_terms_loop1 subfieldFeInst
      { start := 0#usize, «end» := 5#usize } gam rr own1 column
  ok (own1, column1)

/-- [aggregate_verify::outer::keccak_layers::scale_carried]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.scale_carried_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (ks : Array F 6#usize)
  (iter : core.ops.range.Range Std.Usize) (scale : Array F 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 6#usize))
    (Array F 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scale)
  | some i =>
    let i1 ← i - 1#usize
    let t ← Array.index_usize scale i1
    let i2 ← i - 1#usize
    let t1 ← Array.index_usize ks i2
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let a ← Array.update scale i t2
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::scale_carried]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.scale_carried_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (ks : Array F 6#usize)
  (scale : Array F 6#usize) :
  Result (Array F 6#usize)
  := do
  loop
    (fun (iter1, scale1) => outer.keccak_layers.scale_carried_loop0.body
      subfieldFeInst ks iter1 scale1)
    (iter, scale)

/-- [aggregate_verify::outer::keccak_layers::scale_carried]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.scale_carried_loop1.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (scale : Array F 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (outer.keccak_layers.Carried F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (outer.keccak_layers.Carried F))) (Slice (outer.keccak_layers.Carried F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carried)
  | some n =>
    let c ← Slice.index_usize carried n
    let c1 ← Slice.index_usize carried n
    let i ← lift (UScalar.cast .Usize c1.origin)
    let t ← Array.index_usize scale i
    let t1 ← subfieldFeInst.coreopsarithMulInst.mul c.cc t
    let (c2, index_mut_back) ← Slice.index_mut_usize carried n
    let s := index_mut_back { c2 with cc := t1 }
    ok (cont (iter1, s))

/-- [aggregate_verify::outer::keccak_layers::scale_carried]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.scale_carried_loop1
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (outer.keccak_layers.Carried F)) (scale : Array F 6#usize) :
  Result (Slice (outer.keccak_layers.Carried F))
  := do
  loop
    (fun (iter1, carried1) => outer.keccak_layers.scale_carried_loop1.body
      subfieldFeInst scale iter1 carried1)
    (iter, carried)

/-- [aggregate_verify::outer::keccak_layers::scale_carried]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.scale_carried
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : Slice (outer.keccak_layers.Carried F)) (ks : Array F 6#usize) :
  Result (Slice (outer.keccak_layers.Carried F))
  := do
  let t ← subfieldFeInst.ONE
  let scale := Array.repeat 6#usize t
  let scale1 ←
    outer.keccak_layers.scale_carried_loop0 subfieldFeInst
      { start := 1#usize, «end» := 6#usize } ks scale
  let i := Slice.len carried
  outer.keccak_layers.scale_carried_loop1 subfieldFeInst
    { start := 0#usize, «end» := i } carried scale1

/-- [aggregate_verify::outer::keccak_layers::low_weight]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.low_weight_loop0_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (e : Array F 8#usize)
  (own : Array F 25#usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some y =>
    let t1 ← Array.index_usize e y
    let i ← 5#usize * y
    let i1 ← x + i
    let t2 ← Array.index_usize own i1
    let t3 ← subfieldFeInst.coreopsarithMulInst.mul t1 t2
    let t4 ← subfieldFeInst.coreopsarithAddInst.add t t3
    ok (cont (iter1, t4))

/-- [aggregate_verify::outer::keccak_layers::low_weight]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.low_weight_loop0_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (e : Array F 8#usize)
  (own : Array F 25#usize) (x : Std.Usize) (t : F) :
  Result F
  := do
  loop
    (fun (iter1, t1) => outer.keccak_layers.low_weight_loop0_loop0.body
      subfieldFeInst e own x iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::keccak_layers::low_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.low_weight_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (e : Array F 8#usize) (s : F)
  (own : Array F 25#usize) (column : Array F 5#usize)
  (iter : core.ops.range.Range Std.Usize) (w : Array F 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 5#usize))
    (Array F 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some x =>
    let t ← Array.index_usize column x
    let t1 ← subfieldFeInst.coreopsarithMulInst.mul s t
    let t2 ←
      outer.keccak_layers.low_weight_loop0_loop0 subfieldFeInst
        { start := 0#usize, «end» := 5#usize } e own x t1
    let a ← Array.update w x t2
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::low_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.low_weight_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (e : Array F 8#usize) (s : F)
  (own : Array F 25#usize) (column : Array F 5#usize) (w : Array F 5#usize) :
  Result (Array F 5#usize)
  := do
  loop
    (fun (iter1, w1) => outer.keccak_layers.low_weight_loop0.body
      subfieldFeInst e s own column iter1 w1)
    (iter, w)

/-- [aggregate_verify::outer::keccak_layers::low_weight]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.low_weight
  {F : Type} (subfieldFeInst : subfield.Fe F) (gam : Array F 25#usize)
  (rr : Array F 64#usize) (e : Array F 8#usize) :
  Result (Array F 5#usize)
  := do
  let t ← Array.index_usize e 0#usize
  let t1 ← Array.index_usize e 1#usize
  let t2 ← subfieldFeInst.coreopsarithAddInst.add t t1
  let t3 ← Array.index_usize e 2#usize
  let t4 ← subfieldFeInst.coreopsarithAddInst.add t2 t3
  let t5 ← Array.index_usize e 3#usize
  let t6 ← subfieldFeInst.coreopsarithAddInst.add t4 t5
  let t7 ← Array.index_usize e 4#usize
  let s ← subfieldFeInst.coreopsarithAddInst.add t6 t7
  let (own, column) ← outer.keccak_layers.theta_terms subfieldFeInst gam rr
  let t8 ← subfieldFeInst.ZERO
  let w := Array.repeat 5#usize t8
  outer.keccak_layers.low_weight_loop0 subfieldFeInst
    { start := 0#usize, «end» := 5#usize } e s own column w

/-- [aggregate_verify::outer::keccak_layers::read_some]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.read_some_loop.body
  {F : Type} {T2 : Type} {N : Std.Usize} (FrontTxInst :
  outer.keccak_layers.FrontTx T2 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T2) (h : Array F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T2 × (Array F N))
    ((core.result.Result (Array F N) base.Error) × T2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok h, tx))
  | some i =>
    let (r, tx1) ← FrontTxInst.read tx
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.update h i val
      ok (cont (iter1, tx1, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array F N) (core.convert.FromSame base.Error) residual
      ok (done (r1, tx1))

/-- [aggregate_verify::outer::keccak_layers::read_some]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.read_some_loop
  {F : Type} {T2 : Type} {N : Std.Usize} (FrontTxInst :
  outer.keccak_layers.FrontTx T2 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T2) (h : Array F N) :
  Result ((core.result.Result (Array F N) base.Error) × T2)
  := do
  loop
    (fun (iter1, tx1, h1) => outer.keccak_layers.read_some_loop.body
      FrontTxInst iter1 tx1 h1)
    (iter, tx, h)

/-- [aggregate_verify::outer::keccak_layers::read_some]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.read_some
  {F : Type} {T2 : Type} (N : Std.Usize) (subfieldFeInst : subfield.Fe F)
  (FrontTxInst : outer.keccak_layers.FrontTx T2 F) (tx : T2) (n : Std.Usize) :
  Result ((core.result.Result (Array F N) base.Error) × T2)
  := do
  let t ← subfieldFeInst.ZERO
  let h := Array.repeat N t
  outer.keccak_layers.read_some_loop FrontTxInst
    { start := 0#usize, «end» := n } tx h

/-- [aggregate_verify::outer::keccak_layers::eq_round]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_round_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (e : F) (h : Array F 3#usize)
  (x : F) (iter : core.ops.range.Range Std.Usize) (c : F) (xp : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let t ← Array.index_usize h i
    let t1 ← subfieldFeInst.coreopsarithMulInst.mul e t
    let c1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign c t1
    let xp1 ← subfieldFeInst.coreopsarithMulInst.mul xp x
    let t2 ← Array.index_usize h i
    let t3 ← subfieldFeInst.coreopsarithMulInst.mul xp1 t2
    let c2 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign c1 t3
    ok (cont (iter1, c2, xp1))

/-- [aggregate_verify::outer::keccak_layers::eq_round]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_round_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (e : F) (h : Array F 3#usize) 
  (x : F) (c : F) (xp : F) :
  Result F
  := do
  loop
    (fun (iter1, c1, xp1) => outer.keccak_layers.eq_round_loop.body
      subfieldFeInst e h x iter1 c1 xp1)
    (iter, c, xp)

/-- [aggregate_verify::outer::keccak_layers::eq_round]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.eq_round
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (claim : F) (e : F) (n : Std.U32)
  :
  Result ((core.result.Result F base.Error) × T1 × F)
  := do
  let i ← lift (UScalar.cast .Usize n)
  let (r, tx1) ←
    outer.keccak_layers.read_some 3#usize subfieldFeInst FrontTxInst tx i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tx2) ←
      outer.keccak_layers.round_chal subfieldFeInst FrontTxInst tx1 n
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let xp ← subfieldFeInst.ONE
      let i1 ← lift (UScalar.cast .Usize n)
      let c ←
        outer.keccak_layers.eq_round_loop subfieldFeInst
          { start := 0#usize, «end» := i1 } e val val1 claim xp
      ok (core.result.Result.Ok val1, tx2, c)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          F (core.convert.FromSame base.Error) residual
      ok (r2, tx2, claim)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        F (core.convert.FromSame base.Error) residual
    ok (r1, tx1, claim)

/-- [aggregate_verify::outer::keccak_layers::eq_rounds]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.eq_rounds_loop.body
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (rt : Slice F)
  (iter : core.ops.range.Range Std.Usize) (tx : T1) (claim : F)
  (r : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 × F ×
    (alloc.vec.Vec F)) ((core.result.Result (alloc.vec.Vec F) base.Error) × T1
    × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok r, tx, claim))
  | some k =>
    let t ← Slice.index_usize rt k
    let (r1, tx1, claim1) ←
      outer.keccak_layers.eq_round subfieldFeInst FrontTxInst tx claim t 2#u32
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← alloc.vec.Vec.push r val
      ok (cont (iter1, tx1, claim1, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
      ok (done (r2, tx1, claim1))

/-- [aggregate_verify::outer::keccak_layers::eq_rounds]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.eq_rounds_loop
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (claim : F) (rt : Slice F) (r : alloc.vec.Vec F) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  loop
    (fun (iter1, tx1, claim1, r1) => outer.keccak_layers.eq_rounds_loop.body
      subfieldFeInst FrontTxInst rt iter1 tx1 claim1 r1)
    (iter, tx, claim, r)

/-- [aggregate_verify::outer::keccak_layers::eq_rounds]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.eq_rounds
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (claim : F) (rt : Slice F)
  (v : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  let r := alloc.vec.Vec.with_capacity F v
  outer.keccak_layers.eq_rounds_loop subfieldFeInst FrontTxInst
    { start := 0#usize, «end» := v } tx claim rt r

/-- [aggregate_verify::outer::keccak_layers::cubic]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.cubic
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (claim : F) :
  Result ((core.result.Result F base.Error) × T1 × F)
  := do
  let (r, tx1) ← FrontTxInst.read tx
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tx2) ← FrontTxInst.read tx1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tx3) ← FrontTxInst.read tx2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tx4) ←
          outer.keccak_layers.round_chal subfieldFeInst FrontTxInst tx3 3#u32
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let t ← subfieldFeInst.ONE
          let x1 ← subfieldFeInst.coreopsarithAddInst.add val3 t
          let t1 ← subfieldFeInst.coreopsarithMulInst.mul x1 val2
          let t2 ← subfieldFeInst.coreopsarithAddInst.add val1 t1
          let t3 ← subfieldFeInst.coreopsarithMulInst.mul x1 t2
          let t4 ← subfieldFeInst.coreopsarithAddInst.add claim t3
          let t5 ← subfieldFeInst.coreopsarithMulInst.mul val3 t4
          let claim1 ← subfieldFeInst.coreopsarithAddInst.add val t5
          ok (core.result.Result.Ok val3, tx4, claim1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              F (core.convert.FromSame base.Error) residual
          ok (r4, tx4, claim)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            F (core.convert.FromSame base.Error) residual
        ok (r3, tx3, claim)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          F (core.convert.FromSame base.Error) residual
      ok (r2, tx2, claim)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        F (core.convert.FromSame base.Error) residual
    ok (r1, tx1, claim)

/-- [aggregate_verify::outer::keccak_layers::cubics]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.cubics_loop.body
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (claim : F) (r : Array F 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 × F × (Array F
    9#usize)) ((core.result.Result (Array F 9#usize) base.Error) × T1 × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok r, tx, claim))
  | some k =>
    let (r1, tx1, claim1) ←
      outer.keccak_layers.cubic subfieldFeInst FrontTxInst tx claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.update r k val
      ok (cont (iter1, tx1, claim1, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array F 9#usize) (core.convert.FromSame base.Error) residual
      ok (done (r2, tx1, claim1))

/-- [aggregate_verify::outer::keccak_layers::cubics]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.cubics_loop
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (claim : F) (r : Array F 9#usize) :
  Result ((core.result.Result (Array F 9#usize) base.Error) × T1 × F)
  := do
  loop
    (fun (iter1, tx1, claim1, r1) => outer.keccak_layers.cubics_loop.body
      subfieldFeInst FrontTxInst iter1 tx1 claim1 r1)
    (iter, tx, claim, r)

/-- [aggregate_verify::outer::keccak_layers::cubics]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.cubics
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (claim : F) :
  Result ((core.result.Result (Array F 9#usize) base.Error) × T1 × F)
  := do
  let t ← subfieldFeInst.ZERO
  let r := Array.repeat 9#usize t
  outer.keccak_layers.cubics_loop subfieldFeInst FrontTxInst
    { start := 0#usize, «end» := 9#usize } tx claim r

/-- [aggregate_verify::outer::keccak_layers::push_const]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.push_const
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F)) (kind : Std.U8)
  (word : Std.U64) (cc : F) (i : Std.Usize) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  let i1 ← lift (UScalar.cast .U8 i)
  alloc.vec.Vec.push carried
    ({ kind, src := (outer.keccak_layers.Src.Const word), cc, origin := i1 } :
    outer.keccak_layers.Carried F)

/-- [aggregate_verify::outer::keccak_layers::rc]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.rc
  (j : Std.Usize) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← 6#usize * j
  let i2 ← 12#usize + i1
  let i3 ← i2 + i
  Array.index_usize shake.RC i3

/-- [aggregate_verify::outer::keccak_layers::push_rc]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.push_rc
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F)) (i : Std.Usize)
  (c : F) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  let i1 ← outer.keccak_layers.rc 0#usize i
  let carried1 ←
    outer.keccak_layers.push_const subfieldFeInst carried 0#u8 i1 c i
  let i2 ← outer.keccak_layers.rc 0#usize i
  let carried2 ←
    outer.keccak_layers.push_const subfieldFeInst carried1 1#u8 i2 c i
  let i3 ← outer.keccak_layers.rc 1#usize i
  let carried3 ←
    outer.keccak_layers.push_const subfieldFeInst carried2 4#u8 i3 c i
  let i4 ← outer.keccak_layers.rc 1#usize i
  outer.keccak_layers.push_const subfieldFeInst carried3 5#u8 i4 c i

/-- [aggregate_verify::outer::keccak_layers::first_six]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.first_six
  {F : Type} (subfieldFeInst : subfield.Fe F) (r : Slice F) :
  Result (Array F 6#usize)
  := do
  let t ← Slice.index_usize r 0#usize
  let t1 ← Slice.index_usize r 1#usize
  let t2 ← Slice.index_usize r 2#usize
  let t3 ← Slice.index_usize r 3#usize
  let t4 ← Slice.index_usize r 4#usize
  let t5 ← Slice.index_usize r 5#usize
  ok (Array.make 6#usize [ t, t1, t2, t3, t4, t5 ])

/-- [aggregate_verify::outer::keccak_layers::shift_run]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.shift_run_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (p : Array F 64#usize)
  (c : Array F 3#usize) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (next : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some d =>
    let (t, index_mut_back) ← Array.index_mut_usize next d
    let t1 ← Array.index_usize c 0#usize
    let t2 ← Array.index_usize p d
    let t3 ← subfieldFeInst.coreopsarithMulInst.mul t1 t2
    let t4 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign t t3
    let i ← d + s
    let i1 ← i % 64#usize
    let next1 := index_mut_back t4
    let (t5, index_mut_back1) ← Array.index_mut_usize next1 i1
    let t6 ← Array.index_usize c 1#usize
    let t7 ← Array.index_usize p d
    let t8 ← subfieldFeInst.coreopsarithMulInst.mul t6 t7
    let t9 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign t5 t8
    let i2 ← d + 64#usize
    let i3 ← i2 - s
    let i4 ← i3 % 64#usize
    let next2 := index_mut_back1 t9
    let (t10, index_mut_back2) ← Array.index_mut_usize next2 i4
    let t11 ← Array.index_usize c 2#usize
    let t12 ← Array.index_usize p d
    let t13 ← subfieldFeInst.coreopsarithMulInst.mul t11 t12
    let t14 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign t10 t13
    let a := index_mut_back2 t14
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::shift_run]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.shift_run_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (next : Array F 64#usize)
  (p : Array F 64#usize) (c : Array F 3#usize) (s : Std.Usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, next1) => outer.keccak_layers.shift_run_loop.body
      subfieldFeInst p c s iter1 next1)
    (iter, next)

/-- [aggregate_verify::outer::keccak_layers::shift_run]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.keccak_layers.shift_run
  {F : Type} (subfieldFeInst : subfield.Fe F) (next : Array F 64#usize)
  (p : Array F 64#usize) (c : Array F 3#usize) (s : Std.Usize)
  (ds : core.ops.range.Range Std.Usize) :
  Result (Array F 64#usize)
  := do
  outer.keccak_layers.shift_run_loop subfieldFeInst ds next p c s

/-- [aggregate_verify::outer::keccak_layers::shift_table]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.shift_table_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (rz2 : Slice F) (iter : core.ops.range.Range Std.Usize)
  (p : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let a ← Array.index_usize rz k
    let b ← Slice.index_usize rz2 k
    let t ← subfieldFeInst.ONE
    let t1 ← subfieldFeInst.coreopsarithAddInst.add t a
    let c0 ← subfieldFeInst.coreopsarithAddInst.add t1 b
    let t2 ← subfieldFeInst.ONE
    let t3 ← subfieldFeInst.coreopsarithAddInst.add t2 b
    let cp ← subfieldFeInst.coreopsarithMulInst.mul a t3
    let t4 ← subfieldFeInst.ONE
    let t5 ← subfieldFeInst.coreopsarithAddInst.add t4 a
    let cm ← subfieldFeInst.coreopsarithMulInst.mul b t5
    let s ← 1#usize <<< k
    let t6 ← subfieldFeInst.ZERO
    let next := Array.repeat 64#usize t6
    let i ← 65#usize - s
    let next1 ←
      outer.keccak_layers.shift_run subfieldFeInst next p
        (Array.make 3#usize [ c0, cp, cm ]) s { start := i, «end» := 64#usize }
    let next2 ←
      outer.keccak_layers.shift_run subfieldFeInst next1 p
        (Array.make 3#usize [ c0, cp, cm ]) s { start := 0#usize, «end» := s }
    ok (cont (iter1, next2))

/-- [aggregate_verify::outer::keccak_layers::shift_table]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.shift_table_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (rz : Array F 6#usize)
  (rz2 : Slice F) (p : Array F 64#usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, p1) => outer.keccak_layers.shift_table_loop.body
      subfieldFeInst rz rz2 iter1 p1)
    (iter, p)

/-- [aggregate_verify::outer::keccak_layers::shift_table]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.shift_table
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (rz2 : Slice F) :
  Result (Array F 64#usize)
  := do
  let t ← subfieldFeInst.ZERO
  let p := Array.repeat 64#usize t
  let t1 ← subfieldFeInst.ONE
  let a ← Array.update p 0#usize t1
  outer.keccak_layers.shift_table_loop subfieldFeInst
    { start := 0#usize, «end» := 6#usize } rz rz2 a

/-- [aggregate_verify::outer::keccak_layers::gam_table]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.gam_table_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (eta : F)
  (iter : core.ops.range.Range Std.Usize) (ep : Array F 5#usize) (p : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 5#usize) ×
    F) (Array F 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ep)
  | some x =>
    let p1 ← subfieldFeInst.coreopsarithMulInst.mul p eta
    let a ← Array.update ep x p1
    ok (cont (iter1, a, p1))

/-- [aggregate_verify::outer::keccak_layers::gam_table]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.gam_table_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (eta : F) (ep : Array F 5#usize)
  (p : F) :
  Result (Array F 5#usize)
  := do
  loop
    (fun (iter1, ep1, p1) => outer.keccak_layers.gam_table_loop0.body
      subfieldFeInst eta iter1 ep1 p1)
    (iter, ep, p)

/-- [aggregate_verify::outer::keccak_layers::gam_table]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.gam_table_loop1.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (e : Array F 8#usize)
  (ep : Array F 5#usize) (iter : core.ops.range.Range Std.Usize)
  (gam : Array F 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 25#usize))
    (Array F 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gam)
  | some l =>
    let i ← l % 5#usize
    let t ← Array.index_usize ep i
    let i1 ← l / 5#usize
    let t1 ← Array.index_usize e i1
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let a ← Array.update gam l t2
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::keccak_layers::gam_table]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.gam_table_loop1
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (e : Array F 8#usize)
  (ep : Array F 5#usize) (gam : Array F 25#usize) :
  Result (Array F 25#usize)
  := do
  loop
    (fun (iter1, gam1) => outer.keccak_layers.gam_table_loop1.body
      subfieldFeInst e ep iter1 gam1)
    (iter, gam)

/-- [aggregate_verify::outer::keccak_layers::gam_table]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.gam_table
  {F : Type} (subfieldFeInst : subfield.Fe F) (eta : F) (e : Array F 8#usize) :
  Result (Array F 25#usize)
  := do
  let t ← subfieldFeInst.ZERO
  let ep := Array.repeat 5#usize t
  let p ← subfieldFeInst.ONE
  let ep1 ←
    outer.keccak_layers.gam_table_loop0 subfieldFeInst
      { start := 0#usize, «end» := 5#usize } eta ep p
  let t1 ← subfieldFeInst.ZERO
  let gam := Array.repeat 25#usize t1
  outer.keccak_layers.gam_table_loop1 subfieldFeInst
    { start := 0#usize, «end» := 25#usize } e ep1 gam

/-- [aggregate_verify::outer::keccak_layers::e_table]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.e_table
  {F : Type} (subfieldFeInst : subfield.Fe F) (ry : Slice F) :
  Result (Array F 8#usize)
  := do
  outer.keccak_layers.eq_array 8#usize subfieldFeInst ry

/-- [aggregate_verify::outer::keccak_layers::close]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.close_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (w : Array F 5#usize)
  (b : Array F 5#usize) (eta : F) (iter : core.ops.range.Range Std.Usize)
  (c : F) (ep : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some x =>
    let t ← Array.index_usize w x
    let t1 ← Array.index_usize b x
    let i ← x + 2#usize
    let i1 ← i % 5#usize
    let t2 ← Array.index_usize b i1
    let t3 ← subfieldFeInst.coreopsarithAddInst.add t1 t2
    let i2 ← x + 1#usize
    let i3 ← i2 % 5#usize
    let t4 ← Array.index_usize b i3
    let i4 ← x + 2#usize
    let i5 ← i4 % 5#usize
    let t5 ← Array.index_usize b i5
    let t6 ← subfieldFeInst.coreopsarithMulInst.mul t4 t5
    let t7 ← subfieldFeInst.coreopsarithAddInst.add t3 t6
    let t8 ← subfieldFeInst.coreopsarithMulInst.mul t t7
    let c1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign c t8
    let ep1 ← subfieldFeInst.coreopsarithMulInst.mul ep eta
    let t9 ← Array.index_usize b x
    let t10 ← subfieldFeInst.coreopsarithMulInst.mul ep1 t9
    let c2 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign c1 t10
    ok (cont (iter1, c2, ep1))

/-- [aggregate_verify::outer::keccak_layers::close]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.close_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (w : Array F 5#usize)
  (b : Array F 5#usize) (eta : F) (c : F) (ep : F) :
  Result F
  := do
  loop
    (fun (iter1, c1, ep1) => outer.keccak_layers.close_loop.body subfieldFeInst
      w b eta iter1 c1 ep1)
    (iter, c, ep)

/-- [aggregate_verify::outer::keccak_layers::close]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.close
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (claim : F) (w : Array F 5#usize)
  :
  Result ((core.result.Result F base.Error) × T1 × F)
  := do
  let (r, tx1) ←
    outer.keccak_layers.read_some 5#usize subfieldFeInst FrontTxInst tx 5#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tx2) ←
      outer.keccak_layers.round_chal subfieldFeInst FrontTxInst tx1 5#u32
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let ep ← subfieldFeInst.ONE
      let c ←
        outer.keccak_layers.close_loop subfieldFeInst
          { start := 0#usize, «end» := 5#usize } w val val1 claim ep
      ok (core.result.Result.Ok val1, tx2, c)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          F (core.convert.FromSame base.Error) residual
      ok (r2, tx2, claim)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        F (core.convert.FromSame base.Error) residual
    ok (r1, tx1, claim)

/-- [aggregate_verify::outer::keccak_layers::lower_layer]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.lower_layer
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (sz : outer.keccak_layers.Sizes)
  (i : Std.Usize) (up : outer.keccak_layers.Layer F) :
  Result ((core.result.Result (outer.keccak_layers.Layer F) base.Error) × T1)
  := do
  let gam ← outer.keccak_layers.gam_table subfieldFeInst up.eta up.e
  let (r, tx1, claim) ←
    outer.keccak_layers.cubics subfieldFeInst FrontTxInst tx up.claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice val)
    let rz ← outer.keccak_layers.first_six subfieldFeInst s
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice F)) val
        { start := 6#usize, «end» := 9#usize }
    let e ← outer.keccak_layers.e_table subfieldFeInst s1
    let s2 := alloc.vec.Vec.deref up.rt
    let (r1, tx2, claim1) ←
      outer.keccak_layers.eq_rounds subfieldFeInst FrontTxInst tx1 claim s2
        sz.v
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 ← lift (Array.to_slice rz)
      let rr ← outer.keccak_layers.shift_table subfieldFeInst up.rz s3
      let w ← outer.keccak_layers.low_weight subfieldFeInst gam rr e
      let (r2, tx3, claim2) ←
        outer.keccak_layers.close subfieldFeInst FrontTxInst tx2 claim1 w
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let t ← Array.index_usize e 0#usize
        let t1 ← Array.index_usize rr 0#usize
        let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
        let ks ← Array.update up.ks i t2
        let t3 ← Array.index_usize w 0#usize
        let t4 ← Array.index_usize e 0#usize
        let t5 ← subfieldFeInst.coreopsarithMulInst.mul t3 t4
        let carried ←
          outer.keccak_layers.push_rc subfieldFeInst up.carried i t5
        ok (core.result.Result.Ok
          { claim := claim2, eta := val2, rz, e, rt := val1, carried, ks },
          tx3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
            residual
        ok (r3, tx3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
          residual
      ok (r2, tx2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
        residual
    ok (r1, tx1)

/-- [aggregate_verify::outer::keccak_layers::lower_layers]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.lower_layers_loop.body
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (sz : outer.keccak_layers.Sizes)
  (iter : core.ops.range.Range Std.Usize) (tx : T1)
  (layer : outer.keccak_layers.Layer F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 ×
    (outer.keccak_layers.Layer F)) ((core.result.Result
    (outer.keccak_layers.Layer F) base.Error) × T1))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok layer, tx))
  | some n =>
    let i ← 4#usize - n
    let (r, tx1) ←
      outer.keccak_layers.lower_layer subfieldFeInst FrontTxInst tx sz i layer
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, tx1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
          residual
      ok (done (r1, tx1))

/-- [aggregate_verify::outer::keccak_layers::lower_layers]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.lower_layers_loop
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (sz : outer.keccak_layers.Sizes)
  (layer : outer.keccak_layers.Layer F) :
  Result ((core.result.Result (outer.keccak_layers.Layer F) base.Error) × T1)
  := do
  loop
    (fun (iter1, tx1, layer1) => outer.keccak_layers.lower_layers_loop.body
      subfieldFeInst FrontTxInst sz iter1 tx1 layer1)
    (iter, tx, layer)

/-- [aggregate_verify::outer::keccak_layers::lower_layers]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.keccak_layers.lower_layers
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (sz : outer.keccak_layers.Sizes)
  (layer : outer.keccak_layers.Layer F) :
  Result ((core.result.Result (outer.keccak_layers.Layer F) base.Error) × T1)
  := do
  outer.keccak_layers.lower_layers_loop subfieldFeInst FrontTxInst
    { start := 0#usize, «end» := 5#usize } tx sz layer

/-- [aggregate_verify::outer::keccak_layers::push_col]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.push_col
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F)) (kind : Std.U8)
  (col : Std.Usize) (cc : F) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  let i ← lift (UScalar.cast .U32 col)
  alloc.vec.Vec.push carried
    ({ kind, src := (outer.keccak_layers.Src.Col i), cc, origin := 5#u8 } :
    outer.keccak_layers.Carried F)

/-- [aggregate_verify::outer::keccak_layers::push_ands]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.push_ands_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (w : Array F 5#usize)
  (e : Array F 8#usize) (e2 : F) (e3 : F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (outer.keccak_layers.Carried F))) (alloc.vec.Vec
    (outer.keccak_layers.Carried F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carried)
  | some y =>
    let t ← Array.index_usize w 1#usize
    let t1 ← Array.index_usize w 4#usize
    let t2 ← subfieldFeInst.coreopsarithAddInst.add t t1
    let t3 ← subfieldFeInst.coreopsarithAddInst.add t2 e2
    let t4 ← Array.index_usize e y
    let t5 ← subfieldFeInst.coreopsarithMulInst.mul t3 t4
    let carried1 ←
      outer.keccak_layers.push_col subfieldFeInst carried 2#u8 y t5
    let i ← 8#usize + y
    let t6 ← Array.index_usize w 0#usize
    let t7 ← Array.index_usize w 2#usize
    let t8 ← subfieldFeInst.coreopsarithAddInst.add t6 t7
    let t9 ← subfieldFeInst.coreopsarithAddInst.add t8 e3
    let t10 ← Array.index_usize e y
    let t11 ← subfieldFeInst.coreopsarithMulInst.mul t9 t10
    let carried2 ←
      outer.keccak_layers.push_col subfieldFeInst carried1 2#u8 i t11
    let i1 ← 16#usize + y
    let t12 ← Array.index_usize w 0#usize
    let t13 ← Array.index_usize e y
    let t14 ← subfieldFeInst.coreopsarithMulInst.mul t12 t13
    let carried3 ←
      outer.keccak_layers.push_col subfieldFeInst carried2 2#u8 i1 t14
    ok (cont (iter1, carried3))

/-- [aggregate_verify::outer::keccak_layers::push_ands]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.push_ands_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F))
  (w : Array F 5#usize) (e : Array F 8#usize) (e2 : F) (e3 : F) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  loop
    (fun (iter1, carried1) => outer.keccak_layers.push_ands_loop.body
      subfieldFeInst w e e2 e3 iter1 carried1)
    (iter, carried)

/-- [aggregate_verify::outer::keccak_layers::push_ands]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.push_ands
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F))
  (w : Array F 5#usize) (eta : F) (e : Array F 8#usize) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  let e2 ← subfieldFeInst.coreopsarithMulInst.mul eta eta
  let t ← subfieldFeInst.coreopsarithMulInst.mul eta eta
  let e3 ← subfieldFeInst.coreopsarithMulInst.mul t eta
  outer.keccak_layers.push_ands_loop subfieldFeInst
    { start := 0#usize, «end» := 8#usize } carried w e e2 e3

/-- [aggregate_verify::outer::keccak_layers::push_lanes]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.push_lanes_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (w : Array F 5#usize)
  (e : Array F 8#usize) (iter : core.ops.range.Range Std.Usize)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (outer.keccak_layers.Carried F))) (alloc.vec.Vec
    (outer.keccak_layers.Carried F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carried)
  | some l =>
    let i ← l % 5#usize
    let t ← Array.index_usize w i
    let i1 ← l / 5#usize
    let t1 ← Array.index_usize e i1
    let c ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let i2 ← 24#usize + l
    let carried1 ←
      outer.keccak_layers.push_col subfieldFeInst carried 0#u8 i2 c
    let i3 ← 24#usize + l
    let carried2 ←
      outer.keccak_layers.push_col subfieldFeInst carried1 1#u8 i3 c
    let carried3 ←
      if l < 7#usize
      then
        do
        let i4 ← 49#usize + l
        let carried4 ←
          outer.keccak_layers.push_col subfieldFeInst carried2 4#u8 i4 c
        let i5 ← 49#usize + l
        outer.keccak_layers.push_col subfieldFeInst carried4 5#u8 i5 c
      else ok carried2
    if l >= 17#usize
    then
      let i4 ← 39#usize + l
      let carried4 ←
        outer.keccak_layers.push_col subfieldFeInst carried3 5#u8 i4 c
      ok (cont (iter1, carried4))
    else ok (cont (iter1, carried3))

/-- [aggregate_verify::outer::keccak_layers::push_lanes]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.push_lanes_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F))
  (w : Array F 5#usize) (e : Array F 8#usize) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  loop
    (fun (iter1, carried1) => outer.keccak_layers.push_lanes_loop.body
      subfieldFeInst w e iter1 carried1)
    (iter, carried)

/-- [aggregate_verify::outer::keccak_layers::push_lanes]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.keccak_layers.push_lanes
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : alloc.vec.Vec (outer.keccak_layers.Carried F))
  (w : Array F 5#usize) (e : Array F 8#usize) :
  Result (alloc.vec.Vec (outer.keccak_layers.Carried F))
  := do
  outer.keccak_layers.push_lanes_loop subfieldFeInst
    { start := 0#usize, «end» := 25#usize } carried w e

/-- [aggregate_verify::outer::keccak_layers::top_mask]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.top_mask
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (rj : F) (rb : Slice F) (e : Array F 8#usize) :
  Result (Array F 3#usize)
  := do
  let factors ← outer.keccak_layers.eq_factors subfieldFeInst rb
  let r ← outer.keccak_layers.Sizes.class_banks sz 1#usize
  let s := alloc.vec.Vec.deref factors
  let big_a ← outer.keccak_layers.bank_sum subfieldFeInst r s
  let t ← Array.index_usize e 2#usize
  let t1 ← Array.index_usize e 3#usize
  let t2 ← subfieldFeInst.coreopsarithAddInst.add t t1
  let t3 ← Array.index_usize e 4#usize
  let t4 ← subfieldFeInst.coreopsarithAddInst.add t2 t3
  let t5 ← Array.index_usize e 4#usize
  let t6 ← subfieldFeInst.coreopsarithMulInst.mul big_a t5
  let t7 ← subfieldFeInst.coreopsarithAddInst.add t4 t6
  let t8 ← subfieldFeInst.coreopsarithMulInst.mul rj t7
  let t9 ← subfieldFeInst.ONE
  let t10 ← subfieldFeInst.coreopsarithAddInst.add t9 t8
  let t11 ← Array.index_usize e 2#usize
  let t12 ← Array.index_usize e 3#usize
  let t13 ← subfieldFeInst.coreopsarithAddInst.add t11 t12
  let t14 ← Array.index_usize e 4#usize
  let t15 ← subfieldFeInst.coreopsarithAddInst.add t13 t14
  let t16 ← Array.index_usize e 4#usize
  let t17 ← subfieldFeInst.coreopsarithMulInst.mul big_a t16
  let t18 ← subfieldFeInst.coreopsarithAddInst.add t15 t17
  let t19 ← subfieldFeInst.coreopsarithMulInst.mul rj t18
  let t20 ← subfieldFeInst.ONE
  let t21 ← subfieldFeInst.coreopsarithAddInst.add t20 t19
  let t22 ← Array.index_usize e 1#usize
  let t23 ← Array.index_usize e 2#usize
  let t24 ← subfieldFeInst.coreopsarithAddInst.add t22 t23
  let t25 ← Array.index_usize e 3#usize
  let t26 ← subfieldFeInst.coreopsarithAddInst.add t24 t25
  let t27 ← Array.index_usize e 4#usize
  let t28 ← subfieldFeInst.coreopsarithAddInst.add t26 t27
  let t29 ← Array.index_usize e 3#usize
  let t30 ← Array.index_usize e 4#usize
  let t31 ← subfieldFeInst.coreopsarithAddInst.add t29 t30
  let t32 ← subfieldFeInst.coreopsarithMulInst.mul big_a t31
  let t33 ← subfieldFeInst.coreopsarithAddInst.add t28 t32
  let t34 ← subfieldFeInst.coreopsarithMulInst.mul rj t33
  let t35 ← subfieldFeInst.ONE
  let t36 ← subfieldFeInst.coreopsarithAddInst.add t35 t34
  ok (Array.make 3#usize [ t10, t21, t36 ])

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::b_pos]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.b_pos
  (self : outer.keccak_layers.Sizes) (k : Std.Usize) : Result Std.Usize := do
  let i ← self.lu - 2#usize
  i + k

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bank_point]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bank_point_loop.body
  {F : Type} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i7 ←
      outer.keccak_layers.Sizes.b_pos
        { lu := i, lf := i1, v := i2, lb := i3, nn := i4, nb := i5, na := i6 }
        k
    let t ← Slice.index_usize rt i7
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bank_point]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bank_point_loop
  {F : Type} (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => outer.keccak_layers.Sizes.bank_point_loop.body i i1
      i2 i3 i4 i5 i6 rt iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bank_point]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bank_point
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (self : outer.keccak_layers.Sizes) (rt : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F self.lf
  outer.keccak_layers.Sizes.bank_point_loop
    { start := 0#usize, «end» := self.lf } self.lu self.lf self.v self.lb
    self.nn self.nb self.na rt out

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::j_pos]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.j_pos
  (self : outer.keccak_layers.Sizes) : Result Std.Usize := do
  self.lu - 3#usize

/-- [aggregate_verify::outer::keccak_layers::pow_f]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.pow_f_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (a : F)
  (iter : core.ops.range.Range Std.Usize) (p : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some _ =>
    let p1 ← subfieldFeInst.coreopsarithMulInst.mul p a
    ok (cont (iter1, p1))

/-- [aggregate_verify::outer::keccak_layers::pow_f]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.pow_f_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (a : F) (p : F) :
  Result F
  := do
  loop
    (fun (iter1, p1) => outer.keccak_layers.pow_f_loop.body subfieldFeInst a
      iter1 p1)
    (iter, p)

/-- [aggregate_verify::outer::keccak_layers::pow_f]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.pow_f
  {F : Type} (subfieldFeInst : subfield.Fe F) (a : F) (n : Std.Usize) :
  Result F
  := do
  let p ← subfieldFeInst.ONE
  outer.keccak_layers.pow_f_loop subfieldFeInst
    { start := 0#usize, «end» := n } a p

/-- [aggregate_verify::outer::keccak_layers::top_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.top_weight_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (a : F) (m : Array F 3#usize)
  (iter : core.ops.range.Range Std.Usize) (w : Array F 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 5#usize))
    (Array F 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some x =>
    let t ← outer.keccak_layers.pow_f subfieldFeInst a x
    let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize x 2#usize
    let t1 ← Array.index_usize m i
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let a1 ← Array.update w x t2
    ok (cont (iter1, a1))

/-- [aggregate_verify::outer::keccak_layers::top_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.top_weight_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (a : F) (m : Array F 3#usize)
  (w : Array F 5#usize) :
  Result (Array F 5#usize)
  := do
  loop
    (fun (iter1, w1) => outer.keccak_layers.top_weight_loop.body subfieldFeInst
      a m iter1 w1)
    (iter, w)

/-- [aggregate_verify::outer::keccak_layers::top_weight]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.top_weight
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (a : F) (rt : Slice F) (e : Array F 8#usize) :
  Result (Array F 5#usize)
  := do
  let i ← outer.keccak_layers.Sizes.j_pos sz
  let t ← Slice.index_usize rt i
  let v ← outer.keccak_layers.Sizes.bank_point subfieldFeInst sz rt
  let s := alloc.vec.Vec.deref v
  let m ← outer.keccak_layers.top_mask subfieldFeInst sz t s e
  let t1 ← subfieldFeInst.ZERO
  let w := Array.repeat 5#usize t1
  outer.keccak_layers.top_weight_loop subfieldFeInst
    { start := 0#usize, «end» := 5#usize } a m w

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::top_deg]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.top_deg
  (self : outer.keccak_layers.Sizes) (k : Std.Usize) : Result Std.U32 := do
  let i ← self.lu - 3#usize
  if k >= i
  then
    let i1 ← self.lu - 2#usize
    let i2 ← i1 + self.lf
    if k < i2
    then ok 3#u32
    else ok 2#u32
  else ok 2#u32

/-- [aggregate_verify::outer::keccak_layers::top_rounds]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.top_rounds_loop.body
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (r0 : Slice F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (claim : F) (r : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 × F ×
    (alloc.vec.Vec F)) ((core.result.Result (alloc.vec.Vec F) base.Error) × T1
    × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok r, tx, claim))
  | some k =>
    let (iter2, n) ←
      if k < 6#usize
      then ok (iter1, 2#u32)
      else
        do
        let i7 ←
          if k < 9#usize
          then ok 3#u32
          else
            do
            let i8 ← k - 9#usize
            outer.keccak_layers.Sizes.top_deg
              {
                lu := i,
                lf := i1,
                v := i2,
                lb := i3,
                nn := i4,
                nb := i5,
                na := i6
              } i8
        ok (iter1, i7)
    let t ← Slice.index_usize r0 k
    let (r1, tx1, claim1) ←
      outer.keccak_layers.eq_round subfieldFeInst FrontTxInst tx claim t n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← alloc.vec.Vec.push r val
      ok (cont (iter2, tx1, claim1, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
      ok (done (r2, tx1, claim1))

/-- [aggregate_verify::outer::keccak_layers::top_rounds]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.top_rounds_loop
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (iter : core.ops.range.Range Std.Usize)
  (tx : T1) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (claim : F) (r0 : Slice F)
  (r : alloc.vec.Vec F) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  loop
    (fun (iter1, tx1, claim1, r1) => outer.keccak_layers.top_rounds_loop.body
      subfieldFeInst FrontTxInst i i1 i2 i3 i4 i5 i6 r0 iter1 tx1 claim1 r1)
    (iter, tx, claim, r)

/-- [aggregate_verify::outer::keccak_layers::top_rounds]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.top_rounds
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (sz : outer.keccak_layers.Sizes)
  (claim : F) (r0 : Slice F) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  let i ← 9#usize + sz.v
  let r := alloc.vec.Vec.with_capacity F i
  let i1 ← 9#usize + sz.v
  outer.keccak_layers.top_rounds_loop subfieldFeInst FrontTxInst
    { start := 0#usize, «end» := i1 } tx sz.lu sz.lf sz.v sz.lb sz.nn 
    sz.nb sz.na claim r0 r

/-- [aggregate_verify::outer::keccak_layers::chals]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.chals_loop.body
  {F : Type} {T1 : Type} (FrontTxInst : outer.keccak_layers.FrontTx T1 F)
  (iter : core.ops.range.Range Std.Usize) (tx : T1) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 × (alloc.vec.Vec
    F)) ((core.result.Result (alloc.vec.Vec F) base.Error) × T1))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, tx))
  | some _ =>
    let (r, tx1) ← FrontTxInst.chal tx
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, tx1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
      ok (done (r1, tx1))

/-- [aggregate_verify::outer::keccak_layers::chals]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.chals_loop
  {F : Type} {T1 : Type} (FrontTxInst : outer.keccak_layers.FrontTx T1 F)
  (iter : core.ops.range.Range Std.Usize) (tx : T1) (out : alloc.vec.Vec F) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1)
  := do
  loop
    (fun (iter1, tx1, out1) => outer.keccak_layers.chals_loop.body FrontTxInst
      iter1 tx1 out1)
    (iter, tx, out)

/-- [aggregate_verify::outer::keccak_layers::chals]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.chals
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1)
  := do
  let out := alloc.vec.Vec.with_capacity F n
  outer.keccak_layers.chals_loop FrontTxInst { start := 0#usize, «end» := n }
    tx out

/-- [aggregate_verify::outer::keccak_layers::top_point]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.top_point
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (v : Std.Usize) :
  Result ((core.result.Result (F × (alloc.vec.Vec F)) base.Error) × T1)
  := do
  let i ← lift (UScalar.cast .U32 v)
  let i1 ← 13#u32 + i
  let (r, tx1) ← FrontTxInst.pow tx i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, tx2) ← FrontTxInst.chal tx1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← 9#usize + v
      let (r2, tx3) ←
        outer.keccak_layers.chals subfieldFeInst FrontTxInst tx2 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val, val1), tx3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (F × (alloc.vec.Vec F)) (core.convert.FromSame base.Error) residual
        ok (r3, tx3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (F × (alloc.vec.Vec F)) (core.convert.FromSame base.Error) residual
      ok (r2, tx2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (F × (alloc.vec.Vec F)) (core.convert.FromSame base.Error) residual
    ok (r1, tx1)

/-- [aggregate_verify::outer::keccak_layers::top_layer]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.top_layer
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (sz : outer.keccak_layers.Sizes)
  :
  Result ((core.result.Result (outer.keccak_layers.Layer F) base.Error) × T1)
  := do
  let (r, tx1) ←
    outer.keccak_layers.top_point subfieldFeInst FrontTxInst tx sz.v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (a, r0) := val
    let claim ← subfieldFeInst.ZERO
    let s := alloc.vec.Vec.deref r0
    let (r1, tx2, claim1) ←
      outer.keccak_layers.top_rounds subfieldFeInst FrontTxInst tx1 sz claim s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val1
      let rz ← outer.keccak_layers.first_six subfieldFeInst s1
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) val1
          { start := 6#usize, «end» := 9#usize }
      let e ← outer.keccak_layers.e_table subfieldFeInst s2
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F)
          val1 { start := 9#usize }
      let rt ←
        alloc.slice.Slice.to_vec subfieldFeInst.coremarkerCopyInst.cloneInst s3
      let s4 := alloc.vec.Vec.deref rt
      let w ← outer.keccak_layers.top_weight subfieldFeInst sz a s4 e
      let (r2, tx3, claim2) ←
        outer.keccak_layers.close subfieldFeInst FrontTxInst tx2 claim1 w
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let carried ←
          outer.keccak_layers.push_lanes subfieldFeInst (alloc.vec.Vec.new
            (outer.keccak_layers.Carried F)) w e
        let carried1 ←
          if sz.na > 0#usize
          then outer.keccak_layers.push_ands subfieldFeInst carried w val2 e
          else ok carried
        let t ← Array.index_usize w 0#usize
        let t1 ← Array.index_usize e 0#usize
        let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
        let carried2 ←
          outer.keccak_layers.push_rc subfieldFeInst carried1 5#usize t2
        let t3 ← subfieldFeInst.ONE
        let a1 := Array.repeat 6#usize t3
        ok (core.result.Result.Ok
          {
            claim := claim2,
            eta := val2,
            rz,
            e,
            rt,
            carried := carried2,
            ks := a1
          }, tx3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
            residual
        ok (r3, tx3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
          residual
      ok (r2, tx2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.keccak_layers.Layer F) (core.convert.FromSame base.Error)
        residual
    ok (r1, tx1)

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::u_pos]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.u_pos
  (self : outer.keccak_layers.Sizes) (k : Std.Usize) : Result Std.Usize := do
  if k < 3#usize
  then let i ← self.lu - 2#usize
       let i1 ← i + self.lf
       i1 + k
  else k - 3#usize

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bit_order]: loop body 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bit_order_loop0.body
  {F : Type} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i7 ←
      outer.keccak_layers.Sizes.u_pos
        { lu := i, lf := i1, v := i2, lb := i3, nn := i4, nb := i5, na := i6 }
        k
    let t ← Slice.index_usize rt i7
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bit_order]: loop 0:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bit_order_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => outer.keccak_layers.Sizes.bit_order_loop0.body i i1
      i2 i3 i4 i5 i6 rt iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bit_order]: loop body 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bit_order_loop1.body
  {F : Type} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i7 ←
      outer.keccak_layers.Sizes.b_pos
        { lu := i, lf := i1, v := i2, lb := i3, nn := i4, nb := i5, na := i6 }
        k
    let t ← Slice.index_usize rt i7
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bit_order]: loop 1:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bit_order_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (rt : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => outer.keccak_layers.Sizes.bit_order_loop1.body i i1
      i2 i3 i4 i5 i6 rt iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::keccak_layers::{aggregate_verify::outer::keccak_layers::Sizes}::bit_order]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.Sizes.bit_order
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (self : outer.keccak_layers.Sizes) (rt : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F self.v
  let out1 ←
    outer.keccak_layers.Sizes.bit_order_loop0
      { start := 0#usize, «end» := self.lu } self.lu self.lf self.v self.lb
      self.nn self.nb self.na rt out
  let i ← outer.keccak_layers.Sizes.j_pos self
  let t ← Slice.index_usize rt i
  let out2 ← alloc.vec.Vec.push out1 t
  outer.keccak_layers.Sizes.bit_order_loop1
    { start := 0#usize, «end» := self.lf } self.lu self.lf self.v self.lb
    self.nn self.nb self.na rt out2

/-- [aggregate_verify::outer::keccak_layers::layers]:
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
def _root_.aggregate_verify.outer.keccak_layers.layers
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F) (FrontTxInst :
  outer.keccak_layers.FrontTx T1 F) (tx : T1) (lay : base.Layout) :
  Result ((core.result.Result (outer.keccak_layers.Form F) base.Error) × T1)
  := do
  let r ← outer.keccak_layers.Sizes.of lay
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tx1) ←
      outer.keccak_layers.top_layer subfieldFeInst FrontTxInst tx val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tx2) ←
        outer.keccak_layers.lower_layers subfieldFeInst FrontTxInst tx1 val
          val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val2.carried)
        let s1 ← outer.keccak_layers.scale_carried subfieldFeInst s val2.ks
        let a ← outer.keccak_layers.gam_table subfieldFeInst val2.eta val2.e
        let s2 := alloc.vec.Vec.deref val2.rt
        let v ← outer.keccak_layers.Sizes.bit_order subfieldFeInst val s2
        let v1 := deref_mut_back s1
        ok (core.result.Result.Ok
          {
            gam := a,
            rz := val2.rz,
            rho := v,
            carried := v1,
            claim := val2.claim
          }, tx2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (outer.keccak_layers.Form F) (core.convert.FromSame base.Error)
            residual
        ok (r3, tx2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.keccak_layers.Form F) (core.convert.FromSame base.Error)
          residual
      ok (r2, tx1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.keccak_layers.Form F) (core.convert.FromSame base.Error)
        residual
    ok (r1, tx)

end aggregate_verify
