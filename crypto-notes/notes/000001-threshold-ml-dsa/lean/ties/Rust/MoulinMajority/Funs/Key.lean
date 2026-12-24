-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Engine
import Rust.MoulinMajority.Funs.Relations
import Rust.MoulinMajority.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::key::{impl core::default::Default for moulin_majority::key::Program}::default]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.Insts.CoreDefaultDefault.default : Result key.Program := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s2 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s3 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let c ← coins.Comparisons.Insts.CoreDefaultDefault.default
  ok { bits := s, squares := s1, pairs := s2, tested := s3, tests := c }

/-- [moulin_majority::key::{impl core::default::Default for moulin_majority::key::Opened}::default]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Opened.Insts.CoreDefaultDefault.default : Result key.Opened := do
  let a ← core.default.DefaultArray.default 2#usize core.default.DefaultUsize
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default moulin_core.field.Fp
  ok { good := a, masked := v }

/-- [moulin_majority::key::TRITS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.TRITS : Result Std.Usize := 2#usize * moulin_core.dist.COORDINATES

/-- [moulin_majority::key::SEEDS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.SEEDS : Std.Usize := 12#usize

/-- [moulin_majority::key::ROWS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.ROWS : Std.Usize := 21#usize

/-- [moulin_majority::key::FIRST_MASK]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.FIRST_MASK : Result Std.Usize := do
  let i ← key.ROWS + key.SEEDS
  let i1 ← key.TRITS
  i + i1

/-- [moulin_majority::key::GRAM]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.GRAM : Result Std.Usize := moulin_core.ntt.N / 2#usize

/-- [moulin_majority::key::TIED]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.TIED : Result Std.Usize := do
  let i ← moulin_core.fips.LEN_K
  moulin_core.dist.COORDINATES + i

/-- [moulin_majority::key::CANDIDATES]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.CANDIDATES : Std.Usize := 6#usize

/-- [moulin_majority::key::QUOTIENT_BITS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.QUOTIENT_BITS : Std.Usize := 20#usize

/-- [moulin_majority::key::WIDE]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.WIDE : Result Std.Usize := do
  let i ← moulin_core.fips.LEN_L
  i + key.ROWS

/-- [moulin_majority::key::SIZES]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.SIZES : Result engine.Sizes := do
  let i ← moulin_core.fips.LEN_K
  let i1 ← key.QUOTIENT_BITS * i
  let i2 ← key.CANDIDATES * moulin_core.dist.CANDIDATE_BITS
  let i3 ← i1 + i2
  let i4 ← key.TRITS
  let i5 ← 519#usize + i4
  let i6 ← key.FIRST_MASK
  let i7 ← key.TIED
  let i8 ← i6 + i7
  let i9 ← key.GRAM
  let i10 ← i8 + i9
  let i11 ← i10 + 2#usize
  let i12 ← key.WIDE
  let i13 ← key.FIRST_MASK
  ok
    {
      signs := i3,
      masks := i5,
      kept := (Array.make 2#usize [ i11, i12 ]),
      first := i13,
      products := 44305#usize
    }

/-- [moulin_majority::key::gram]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.gram_loop.body
  (half : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (all : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← key.GRAM
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let f ← Slice.index_usize half i2
    let all1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all f
    ok (cont (iter1, all1))

/-- [moulin_majority::key::gram]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.gram_loop
  (iter : core.ops.range.Range Std.Usize) (half : Slice moulin_core.field.Fp)
  (all : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, all1) => key.gram_loop.body half iter1 all1)
    (iter, all)

/-- [moulin_majority::key::gram]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.gram
  (half : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone half
  let all ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i := Slice.len half
  let all1 ← key.gram_loop { start := 0#usize, «end» := i } half all
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) all1
  let b ← alloc.vec.Vec.is_empty Global v1
  let all2 ←
    if b
    then ok all1
    else
      do
      let (v2, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) all1
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
      let s1 ← moulin_core.ntt.inverse s
      let v3 := deref_mut_back1 s1
      ok (deref_mut_back v3)
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) all2
  let i1 := Slice.len half
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v2 { «end» := i1 }
  let v3 ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3

/-- [moulin_majority::key::TIE_ROUND]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.TIE_ROUND : Std.Usize := 6#usize

/-- [moulin_majority::key::{moulin_majority::key::Program}::within_cap]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.within_cap
  (self : key.Program) (engine1 : engine.Engine) (n : Std.Usize)
  (o : moulin_core.field.Fp) :
  Result engine.Engine
  := do
  let i ← 2#usize * n
  let low ← coins.Comparisons.segment self.tests i 0#usize
  let i1 ← 2#usize * n
  let i2 ← i1 + 1#usize
  let high ← coins.Comparisons.segment self.tests i2 0#usize
  let f ← Array.index_usize low 1#usize
  let i3 ← 2#usize * n
  let a ← coins.Comparisons.segment self.tests i3 1#usize
  let f1 ← Array.index_usize a 0#usize
  let r ← relations.Relations.product engine1.work.relations f f1
  let f2 ← Array.index_usize high 1#usize
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
  let i4 ← 2#usize * n
  let i5 ← i4 + 1#usize
  let a1 ← coins.Comparisons.segment self.tests i5 1#usize
  let f4 ← Array.index_usize a1 0#usize
  let r1 ← relations.Relations.product r f3 f4
  let f5 ← Array.index_usize low 0#usize
  let f6 ← Array.index_usize high 0#usize
  let f7 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f5 f6
  let i6 ← moulin_core.field.Fp.value o
  let p ← suite.PARAMS
  let i7 ← Array.index_usize p.caps n
  let i8 ← lift (IScalar.cast_fromBool .I64 (i6 < i7))
  let f8 ← moulin_core.field.Fp.from_i64 i8
  let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f7 f8
  engine.Engine.tie
    { engine1 with work := { engine1.work with relations := r1 } } f9

/-- [moulin_majority::key::{moulin_majority::key::Program}::candidate]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.candidate
  (self : key.Program) (c : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← moulin_core.fips.LEN_K
  let i1 ← key.QUOTIENT_BITS * i
  let i2 ← moulin_core.dist.CANDIDATE_BITS * c
  let «at» ← i1 + i2
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
  let i3 ← «at» + moulin_core.dist.CANDIDATE_BITS
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fp) v { start := «at», «end» := i3 }

/-- [moulin_majority::key::{moulin_majority::key::Program}::compare]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.compare
  (self : key.Program) (tests : coins.Comparisons) (c : Std.Usize)
  (bound : Std.U64) :
  Result coins.Comparisons
  := do
  let s ← key.Program.candidate self c
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.pairs
  let i ← 22#usize * c
  let i1 ← c + 1#usize
  let i2 ← 22#usize * i1
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v { start := i, «end» := i2 }
  coins.Comparisons.push tests s s1 bound

/-- [moulin_majority::key::{moulin_majority::key::Program}::comparisons]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.comparisons_loop0.body
  (self : key.Program) (iter : core.ops.range.Range Std.Usize)
  (tests : coins.Comparisons) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Comparisons)
    coins.Comparisons)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tests)
  | some c =>
    let i ← moulin_core.field.P
    let tests1 ← key.Program.compare self tests c i
    ok (cont (iter1, tests1))

/-- [moulin_majority::key::{moulin_majority::key::Program}::comparisons]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.comparisons_loop0
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (tests : coins.Comparisons) :
  Result coins.Comparisons
  := do
  loop
    (fun (iter1, tests1) => key.Program.comparisons_loop0.body self iter1
      tests1)
    (iter, tests)

/-- [moulin_majority::key::{moulin_majority::key::Program}::comparisons]: loop body 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.comparisons_loop1.body
  (self : key.Program) (opened : key.Opened)
  (iter : core.ops.range.Range Std.Usize) (tests : coins.Comparisons) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Comparisons)
    coins.Comparisons)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tests)
  | some n =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) opened.masked n
    let p ← suite.PARAMS
    let i ← Array.index_usize p.caps n
    let i1 ← lift (UScalar.hcast .I64 i)
    let cap ← moulin_core.field.Fp.from_i64 i1
    let i2 ← Array.index_usize opened.good n
    let i3 ← moulin_core.field.Fp.value o1
    let i4 ← i3 + 1#u64
    let tests1 ← key.Program.compare self tests i2 i4
    let i5 ← Array.index_usize opened.good n
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub o1 cap
    let i6 ← moulin_core.field.Fp.value f
    let tests2 ← key.Program.compare self tests1 i5 i6
    ok (cont (iter1, tests2))

/-- [moulin_majority::key::{moulin_majority::key::Program}::comparisons]: loop 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.comparisons_loop1
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (opened : key.Opened) (tests : coins.Comparisons) :
  Result coins.Comparisons
  := do
  loop
    (fun (iter1, tests1) => key.Program.comparisons_loop1.body self opened
      iter1 tests1)
    (iter, tests)

/-- [moulin_majority::key::{moulin_majority::key::Program}::comparisons]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.comparisons
  (self : key.Program) (round : Std.Usize) (opened : key.Opened) :
  Result coins.Comparisons
  := do
  let tests ← coins.Comparisons.Insts.CoreDefaultDefault.default
  if round = 5#usize
  then
    key.Program.comparisons_loop0 { start := 0#usize, «end» := key.CANDIDATES }
      self tests
  else
    key.Program.comparisons_loop1 { start := 0#usize, «end» := 2#usize } self
      opened tests

/-- [moulin_majority::key::{moulin_majority::key::Program}::test_step]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.test_step_loop0.body
  (self : key.Program) (iter : core.ops.range.Range Std.Usize)
  (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    (key.Program × engine.Engine))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, engine1))
  | some c =>
    let a ← coins.Comparisons.segment self.tests c 0#usize
    let f ← Array.index_usize a 0#usize
    let r ←
      relations.Relations.close engine1.work.relations f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1,
      { engine1 with work := { engine1.work with relations := r } }))

/-- [moulin_majority::key::{moulin_majority::key::Program}::test_step]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.test_step_loop0
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (engine1 : engine.Engine) :
  Result (key.Program × engine.Engine)
  := do
  loop
    (fun (iter1, engine2) => key.Program.test_step_loop0.body self iter1
      engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::test_step]: loop body 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.test_step_loop1.body
  (self : key.Program) (opened : key.Opened)
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    (key.Program × engine.Engine))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, engine1))
  | some n =>
    let i ← Array.index_usize opened.good n
    let s ← key.Program.candidate self i
    let mask ← coins.number s moulin_core.dist.CANDIDATE_BITS
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tested
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v n
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f mask
    let r ←
      relations.Relations.close engine1.work.relations f1
        moulin_core.field.Fp.ZERO
    ok (cont (iter1,
      { engine1 with work := { engine1.work with relations := r } }))

/-- [moulin_majority::key::{moulin_majority::key::Program}::test_step]: loop 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.test_step_loop1
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (engine1 : engine.Engine) (opened : key.Opened) :
  Result (key.Program × engine.Engine)
  := do
  loop
    (fun (iter1, engine2) => key.Program.test_step_loop1.body self opened iter1
      engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::test_step]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.test_step
  (self : key.Program) (engine1 : engine.Engine) (round : Std.Usize)
  (opened : key.Opened) (out : Slice moulin_core.field.Fp) :
  Result (key.Program × engine.Engine)
  := do
  let self1 ←
    if round = 5#usize
    then
      do
      let v ←
        alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone out
      let s ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
      ok { self with pairs := s }
    else ok self
  let self2 ←
    if round = 5#usize
    then
      do
      let c ← key.Program.comparisons self1 round opened
      ok { self1 with tests := c }
    else
      if round = 12#usize
      then
        do
        let c ← key.Program.comparisons self1 round opened
        ok { self1 with tests := c }
      else
        if round != 11#usize
        then
          do
          let (_, c) ← coins.Comparisons.join self1.tests out
          ok { self1 with tests := c }
        else ok self1
  match round.val with
  | 10 =>
    key.Program.test_step_loop0 { start := 0#usize, «end» := key.CANDIDATES }
      self2 engine1
  | 11 =>
    key.Program.test_step_loop1 { start := 0#usize, «end» := 2#usize } self2
      engine1 opened
  | 16 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) opened.masked 0#usize
    let engine2 ← key.Program.within_cap self2 engine1 0#usize f
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) opened.masked 1#usize
    let engine3 ← key.Program.within_cap self2 engine2 1#usize f1
    ok (self2, engine3)
  | _ =>
    let w ← coins.Comparisons.open self2.tests engine1.work
    ok (self2, { engine1 with work := w })

/-- [moulin_majority::key::{moulin_majority::key::Program}::sum_squares]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.sum_squares_loop.body
  (gram : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («over» : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done engine1)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) gram
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» f
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) gram
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» f2
    let r ← relations.Relations.product engine1.work.relations f1 f3
    ok (cont (iter1,
      { engine1 with work := { engine1.work with relations := r } }))

/-- [moulin_majority::key::{moulin_majority::key::Program}::sum_squares]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.sum_squares_loop
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine)
  (gram : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («over» : moulin_core.field.Fp) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, engine2) => key.Program.sum_squares_loop.body gram «over» iter1
      engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::sum_squares]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.sum_squares
  (self : key.Program) (engine1 : engine.Engine)
  (half : Slice moulin_core.field.Fp) :
  Result (key.Program × engine.Engine)
  := do
  let gram ← key.gram half
  let p ← suite.PARAMS
  let i ← moulin_core.params.Params.scale p 0#usize
  let p1 ← suite.PARAMS
  let i1 ← moulin_core.params.Params.scale p1 0#usize
  let i2 ← i * i1
  let f ← moulin_core.field.Fp.from_i64 i2
  let «over» ← moulin_core.field.Fp.inv f
  let i3 ← key.GRAM
  let engine2 ←
    key.Program.sum_squares_loop { start := 1#usize, «end» := i3 } engine1 gram
      «over»
  let w ← coins.Work.masked engine2.work moulin_core.field.Fp.ZERO
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) gram
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v 0#usize
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» f1
  let s ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.tested f2
  ok ({ self with tested := s }, { engine2 with work := w })

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.tie_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done engine1)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let engine2 ← engine.Engine.tie engine1 f
    ok (cont (iter1, engine2))

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.tie_loop0
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, engine2) => key.Program.tie_loop0.body s iter1 engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop body 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.tie_loop1.body
  (self : key.Program) (iter : core.ops.range.Range Std.Usize)
  (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done engine1)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let i1 ← key.QUOTIENT_BITS * i
    let i2 ← i + 1#usize
    let i3 ← key.QUOTIENT_BITS * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i1, «end» := i3 }
    let f ← coins.number s key.QUOTIENT_BITS
    let engine2 ← engine.Engine.tie engine1 f
    ok (cont (iter1, engine2))

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.tie_loop1
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (engine1 : engine.Engine) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, engine2) => key.Program.tie_loop1.body self iter1 engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop body 3:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.tie_loop2_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done engine1)
  | some b =>
    let p ← suite.PARAMS
    let i ← moulin_core.params.Params.scale p b
    let p1 ← suite.PARAMS
    let i1 ← moulin_core.params.Params.scale p1 b
    let i2 ← i * i1
    let scale ← moulin_core.field.Fp.from_i64 i2
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i3 ← moulin_core.ntt.N * b
    let i4 ← i3 + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i4
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i5 ← moulin_core.ntt.N * b
    let i6 ← i5 + moulin_core.ntt.N
    let i7 ← i6 - 1#usize
    let i8 ← i7 - k
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i8
    let r ← relations.Relations.product engine1.work.relations f1 f2
    ok (cont (iter1,
      { engine1 with work := { engine1.work with relations := r } }))

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop 3:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.tie_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (k : Std.Usize) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, engine2) => key.Program.tie_loop2_loop0.body s k iter1
      engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop body 2:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.tie_loop2.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Engine)
    engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done engine1)
  | some k =>
    let engine2 ←
      key.Program.tie_loop2_loop0
        { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } engine1 s
        k
    let engine3 ← engine.Engine.tie engine2 moulin_core.field.Fp.ZERO
    ok (cont (iter1, engine3))

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]: loop 2:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.tie_loop2
  (iter : core.ops.range.Range Std.Usize) (engine1 : engine.Engine)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  loop
    (fun (iter1, engine2) => key.Program.tie_loop2.body s iter1 engine2)
    (iter, engine1)

/-- [moulin_majority::key::{moulin_majority::key::Program}::tie]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.tie
  (self : key.Program) (engine1 : engine.Engine)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result engine.Engine
  := do
  let engine2 ←
    key.Program.tie_loop0
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } engine1 s
  let i ← moulin_core.fips.LEN_K
  let engine3 ←
    key.Program.tie_loop1 { start := 0#usize, «end» := i } self engine2
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← moulin_core.ntt.forward_each s1
  let i1 ← key.GRAM
  let v1 := deref_mut_back1 s2
  let s3 := deref_mut_back v1
  key.Program.tie_loop2 { start := 0#usize, «end» := i1 } engine3 s3

/-- [moulin_majority::key::CUBE_ROOT]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key.CUBE_ROOT : Std.U64 := 3661460056747#u64

/-- [moulin_majority::key::OMEGA]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.OMEGA : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.from_i64 15615747618011#i64

/-- [moulin_majority::key::{moulin_majority::key::Program}::key]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.key_loop.body
  (self : key.Program) (a : Slice moulin_core.field.Fp)
  (cubes : Slice moulin_core.field.Fp) (scale : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let f ← Slice.index_usize cubes j
    let f1 ← moulin_core.field.Fp.pow f key.CUBE_ROOT
    let «over» ← moulin_core.field.Fp.inv f1
    let f2 ← Slice.index_usize a j
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 «over»
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.squares
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 «over»
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f5 «over»
    let f7 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f6
    let trit ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f7
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← j / 2#usize
    let f8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let i1 ← j % 2#usize
    let trit1 ←
      if i1 = 0#usize
      then
        do
        let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add trit trit
        moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f9 trit
      else ok trit
    let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 trit1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← j / 2#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i2
    let v3 := index_mut_back f9
    let s1 := deref_mut_back v3
    ok (cont (iter1, s1))

/-- [moulin_majority::key::{moulin_majority::key::Program}::key]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.key_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Program)
  (a : Slice moulin_core.field.Fp) (cubes : Slice moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (scale : moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => key.Program.key_loop.body self a cubes scale iter1 s1)
    (iter, s)

/-- [moulin_majority::key::{moulin_majority::key::Program}::key]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.key
  (self : key.Program) (a : Slice moulin_core.field.Fp)
  (cubes : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO moulin_core.dist.COORDINATES
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let f ← key.OMEGA
  let f1 ← key.OMEGA
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let f3 ← key.OMEGA
  let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f2
  let scale ← moulin_core.field.Fp.inv f4
  let i ← key.TRITS
  key.Program.key_loop { start := 0#usize, «end» := i } self a cubes s scale

/-- [moulin_majority::key::{moulin_majority::key::Program}::key_step]: loop body 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.key_step_loop0.body
  (a : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) a
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) a
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 j
    let w1 ← coins.Work.times w f f1
    ok (cont (iter1, w1))

/-- [moulin_majority::key::{moulin_majority::key::Program}::key_step]: loop 0:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.key_step_loop0
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work)
  (a : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => key.Program.key_step_loop0.body a iter1 w1)
    (iter, w)

/-- [moulin_majority::key::{moulin_majority::key::Program}::key_step]: loop body 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key.Program.key_step_loop1.body
  (out : Slice moulin_core.field.Fp)
  (a : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) a
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let f1 ← Slice.index_usize out j
    let r ← relations.Relations.product w.relations f f1
    let r1 ←
      relations.Relations.close r moulin_core.field.Fp.ZERO
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, { w with relations := r1 }))

/-- [moulin_majority::key::{moulin_majority::key::Program}::key_step]: loop 1:
    Source: 'moulin/majority/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority.key.Program.key_step_loop1
  (iter : core.ops.range.Range Std.Usize) (w : coins.Work)
  (out : Slice moulin_core.field.Fp)
  (a : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result coins.Work
  := do
  loop
    (fun (iter1, w1) => key.Program.key_step_loop1.body out a iter1 w1)
    (iter, w)

/-- [moulin_majority::key::{moulin_majority::key::Program}::key_step]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.key_step
  (self : key.Program) (engine1 : engine.Engine) (round : Std.Usize)
  (opened : Slice moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (key.Program × engine.Engine)
  := do
  let (s, _) := engine1.kept
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let i ← key.ROWS + key.SEEDS
  let i1 ← key.FIRST_MASK
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v { start := i, «end» := i1 }
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
  let a ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  match round.val with
  | 4 =>
    let i2 ← key.TRITS
    let w ←
      key.Program.key_step_loop0 { start := 0#usize, «end» := i2 } engine1.work
        a
    ok (self, { engine1 with work := w })
  | 5 =>
    let i2 ← key.TRITS
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fp) out
        { «end» := i2 }
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let i3 ← key.TRITS
    let w ←
      key.Program.key_step_loop1 { start := 0#usize, «end» := i3 } engine1.work
        out a
    ok ({ self with squares := s3 }, { engine1 with work := w })
  | 6 =>
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) a
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← key.Program.key self s2 opened
    let engine2 ← key.Program.tie self engine1 s3
    ok (self, engine2)
  | 7 =>
    let i2 ← key.TIED
    let i3 ← key.GRAM
    let i4 ← i2 + i3
    let i5 ← key.TIED
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) out { start := i5, «end» := i4 }
    key.Program.sum_squares self engine1 s2
  | 8 =>
    let f ← Slice.index_usize out 0#usize
    let s2 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.tested f
    ok ({ self with tested := s2 }, engine1)
  | _ => ok (self, engine1)

/-- [moulin_majority::key::KEY_STEPS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.KEY_STEPS : Result (Array Std.Usize 13#usize) := do
  let i ← key.TIED
  let i1 ← key.GRAM
  let i2 ← i + i1
  let i3 ← key.TRITS
  let i4 ← key.TRITS
  ok
    (Array.make 13#usize [
      i3, i4, i2, 1#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize,
      0#usize, 0#usize, 0#usize, 0#usize
      ])

/-- [moulin_majority::key::{moulin_majority::key::Program}::step]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.Program.step
  (self : key.Program) (engine1 : engine.Engine) (round : Std.Usize)
  (shown : Slice moulin_core.field.Fp) (out : Slice moulin_core.field.Fp)
  (opened : key.Opened) :
  Result (key.Program × engine.Engine)
  := do
  let self1 ←
    if round = 4#usize
    then do
         let s ← engine.bits out
         ok { self with bits := s }
    else ok self
  let (self2, engine2) ← key.Program.key_step self1 engine1 round shown out
  if round = 4#usize
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self2.bits
    let i ← moulin_core.fips.LEN_K
    let i1 ← key.QUOTIENT_BITS * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v { start := i1 }
    let w ← coins.Work.pairs engine2.work s
    ok (self2, { engine2 with work := w })
  else
    let a ← key.KEY_STEPS
    let i ← round - 5#usize
    let i1 ← Array.index_usize a i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
        out { start := i1 }
    key.Program.test_step self2 engine2 round opened s

/-- [moulin_majority::key::TEST_STEPS]
    Source: 'moulin/majority/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.key.TEST_STEPS : Array Std.Usize 13#usize :=
  Array.make 13#usize [
    132#usize, 126#usize, 60#usize, 30#usize, 12#usize, 6#usize, 6#usize,
    2#usize, 84#usize, 40#usize, 20#usize, 8#usize, 2#usize
    ]

/-- [moulin_majority::key::count]:
    Source: 'moulin/majority/src/key.rs' -/
def _root_.moulin_majority.key.count (round : Std.Usize) : Result Std.Usize := do
  let a ← key.KEY_STEPS
  let i ← round - 4#usize
  let i1 ← Array.index_usize a i
  let i2 ← round - 4#usize
  let i3 ← Array.index_usize key.TEST_STEPS i2
  i1 + i3

/-- Trait implementation: [moulin_majority::key::{impl core::default::Default for moulin_majority::key::Opened}]
    Source: 'moulin/majority/src/key.rs' -/
@[reducible]
def _root_.moulin_majority.key.Opened.Insts.CoreDefaultDefault : core.default.Default key.Opened := {
  default := key.Opened.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [moulin_majority::key::{impl core::default::Default for moulin_majority::key::Program}]
    Source: 'moulin/majority/src/key.rs' -/
@[reducible]
def _root_.moulin_majority.key.Program.Insts.CoreDefaultDefault : core.default.Default key.Program
  := {
  default := key.Program.Insts.CoreDefaultDefault.default
}

end moulin_majority
