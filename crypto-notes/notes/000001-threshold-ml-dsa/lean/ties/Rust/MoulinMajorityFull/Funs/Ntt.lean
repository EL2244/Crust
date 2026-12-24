-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Ntt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::ntt::N]
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.ntt.N : Std.Usize := 256#usize

/-- [moulin_majority_full::ntt::scale]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.scale_loop.body
  («by» : Array field.Fp 256#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Array.index_usize «by» i
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let s ← Slice.update x i f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::ntt::scale]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.scale_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  («by» : Array field.Fp 256#usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.scale_loop.body «by» iter1 x1)
    (iter, x)

/-- [moulin_majority_full::ntt::scale]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[reducible]
def _root_.moulin_majority_full.ntt.scale
  (x : Slice field.Fp) («by» : Array field.Fp 256#usize) :
  Result (Slice field.Fp)
  := do
  ntt.scale_loop { start := 0#usize, «end» := ntt.N } x «by»

/-- [moulin_majority_full::ntt::butterflies]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.butterflies_loop.body
  (start : Std.Usize) (len : Std.Usize) (step : Std.Usize)
  (roots : Array field.Fp 128#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let i ← start + j
    let a ← Slice.index_usize x i
    let i1 ← start + len
    let i2 ← i1 + j
    let f ← Slice.index_usize x i2
    let i3 ← j * step
    let f1 ← Array.index_usize roots i3
    let t ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add a t
    let i4 ← start + j
    let x1 ← Slice.update x i4 f2
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub a t
    let i5 ← start + len
    let i6 ← i5 + j
    let s ← Slice.update x1 i6 f3
    ok (cont (iter1, s))

/-- [moulin_majority_full::ntt::butterflies]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.butterflies_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  (start : Std.Usize) (len : Std.Usize) (step : Std.Usize)
  (roots : Array field.Fp 128#usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.butterflies_loop.body start len step roots iter1
      x1)
    (iter, x)

/-- [moulin_majority_full::ntt::butterflies]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[reducible]
def _root_.moulin_majority_full.ntt.butterflies
  (x : Slice field.Fp) (start : Std.Usize) (len : Std.Usize) (step : Std.Usize)
  (roots : Array field.Fp 128#usize) :
  Result (Slice field.Fp)
  := do
  ntt.butterflies_loop { start := 0#usize, «end» := len } x start len step
    roots

/-- [moulin_majority_full::ntt::layer]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.layer_loop.body
  (len : Std.Usize) (roots : Array field.Fp 128#usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let x1 ← ntt.butterflies x i1 len step roots
    ok (cont (iter1, x1))

/-- [moulin_majority_full::ntt::layer]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.layer_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  (len : Std.Usize) (roots : Array field.Fp 128#usize) (step : Std.Usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.layer_loop.body len roots step iter1 x1)
    (iter, x)

/-- [moulin_majority_full::ntt::layer]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.layer
  (x : Slice field.Fp) (len : Std.Usize) (roots : Array field.Fp 128#usize) :
  Result (Slice field.Fp)
  := do
  let i ← 2#usize * len
  let step ← ntt.N / i
  ntt.layer_loop { start := 0#usize, «end» := step } x len roots step

/-- [moulin_majority_full::ntt::reversed]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.reversed (i : Std.Usize) : Result Std.Usize := do
  let i1 ← lift (i &&& 15#usize)
  let i2 ← i1 <<< 4#i32
  let i3 ← i >>> 4#i32
  let j ← lift (i2 ||| i3)
  let i4 ← lift (j &&& 51#usize)
  let i5 ← i4 <<< 2#i32
  let i6 ← j >>> 2#i32
  let i7 ← lift (i6 &&& 51#usize)
  let j1 ← lift (i5 ||| i7)
  let i8 ← lift (j1 &&& 85#usize)
  let i9 ← i8 <<< 1#i32
  let i10 ← j1 >>> 1#i32
  let i11 ← lift (i10 &&& 85#usize)
  ok (i9 ||| i11)

/-- [moulin_majority_full::ntt::permute]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.permute_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let j ← ntt.reversed i
    if i < j
    then let x1 ← core.slice.Slice.swap x i j
         ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [moulin_majority_full::ntt::permute]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.permute_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.permute_loop.body iter1 x1)
    (iter, x)

/-- [moulin_majority_full::ntt::permute]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[reducible]
def _root_.moulin_majority_full.ntt.permute (x : Slice field.Fp) : Result (Slice field.Fp) := do
  ntt.permute_loop { start := 0#usize, «end» := ntt.N } x

/-- [moulin_majority_full::ntt::cyclic]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.cyclic_loop.body
  (roots : Array field.Fp 128#usize) (x : Slice field.Fp) (len : Std.Usize) :
  Result (ControlFlow ((Slice field.Fp) × Std.Usize) (Slice field.Fp))
  := do
  if len < ntt.N
  then
    let x1 ← ntt.layer x len roots
    let len1 ← len * 2#usize
    ok (cont (x1, len1))
  else ok (done x)

/-- [moulin_majority_full::ntt::cyclic]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.cyclic_loop
  (x : Slice field.Fp) (roots : Array field.Fp 128#usize) (len : Std.Usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (x1, len1) => ntt.cyclic_loop.body roots x1 len1)
    (x, len)

/-- [moulin_majority_full::ntt::cyclic]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.cyclic
  (x : Slice field.Fp) (roots : Array field.Fp 128#usize) :
  Result (Slice field.Fp)
  := do
  let x1 ← ntt.permute x
  ntt.cyclic_loop x1 roots 1#usize

/-- [moulin_majority_full::ntt::powers]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.powers_loop.body
  {C : Std.Usize} (x : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : Array field.Fp C) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp C))
    (Array field.Fp C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i - 1#usize
    let f ← Array.index_usize out i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
    let a ← Array.update out i f1
    ok (cont (iter1, a))

/-- [moulin_majority_full::ntt::powers]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.powers_loop
  {C : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : field.Fp)
  (out : Array field.Fp C) :
  Result (Array field.Fp C)
  := do
  loop
    (fun (iter1, out1) => ntt.powers_loop.body x iter1 out1)
    (iter, out)

/-- [moulin_majority_full::ntt::powers]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.powers
  (C : Std.Usize) (x : field.Fp) (first : field.Fp) :
  Result (Array field.Fp C)
  := do
  let out := Array.repeat C first
  ntt.powers_loop { start := 1#usize, «end» := C } x out

/-- [moulin_majority_full::ntt::PSI]
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.ntt.PSI : Std.U64 := 11602859195429#u64

/-- [moulin_majority_full::ntt::roots]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.roots : Result ntt.Roots := do
  let i ← lift (UScalar.hcast .I64 ntt.PSI)
  let psi ← field.Fp.from_i64 i
  let omega ← field.Fp.Insts.CoreOpsArithMulFpFp.mul psi psi
  let a ← ntt.powers 256#usize psi field.Fp.ONE
  let f ← field.Fp.inv psi
  let i1 ← lift (UScalar.hcast .I64 ntt.N)
  let f1 ← field.Fp.from_i64 i1
  let f2 ← field.Fp.inv f1
  let a1 ← ntt.powers 256#usize f f2
  let a2 ← ntt.powers 128#usize omega field.Fp.ONE
  let f3 ← field.Fp.inv omega
  let a3 ← ntt.powers 128#usize f3 field.Fp.ONE
  ok { twist := a, untwist := a1, omega := a2, inverse := a3 }

/-- [moulin_majority_full::ntt::inverse]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.inverse (a : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len a
  massert (i = ntt.N)
  let roots ← ntt.roots
  let a1 ← ntt.cyclic a roots.inverse
  ntt.scale a1 roots.untwist

/-- [moulin_majority_full::ntt::inverse_each]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.inverse_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← ntt.N * b
    let i1 ← b + 1#usize
    let i2 ← ntt.N * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) x
        { start := i, «end» := i2 }
    let s1 ← ntt.inverse s
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_majority_full::ntt::inverse_each]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.inverse_each_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.inverse_each_loop.body iter1 x1)
    (iter, x)

/-- [moulin_majority_full::ntt::inverse_each]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.inverse_each (x : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len x
  let i1 ← i / ntt.N
  ntt.inverse_each_loop { start := 0#usize, «end» := i1 } x

/-- [moulin_majority_full::ntt::forward]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.forward (a : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len a
  massert (i = ntt.N)
  let roots ← ntt.roots
  let a1 ← ntt.scale a roots.twist
  ntt.cyclic a1 roots.omega

/-- [moulin_majority_full::ntt::forward_each]: loop body 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.ntt.forward_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← ntt.N * b
    let i1 ← b + 1#usize
    let i2 ← ntt.N * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) x
        { start := i, «end» := i2 }
    let s1 ← ntt.forward s
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_majority_full::ntt::forward_each]: loop 0:
    Source: 'moulin/majority-full/src/ntt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.ntt.forward_each_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => ntt.forward_each_loop.body iter1 x1)
    (iter, x)

/-- [moulin_majority_full::ntt::forward_each]:
    Source: 'moulin/majority-full/src/ntt.rs' -/
def _root_.moulin_majority_full.ntt.forward_each (x : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len x
  let i1 ← i / ntt.N
  ntt.forward_each_loop { start := 0#usize, «end» := i1 } x

end moulin_majority_full
