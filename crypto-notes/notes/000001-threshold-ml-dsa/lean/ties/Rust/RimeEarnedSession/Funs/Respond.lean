-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedSession.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::respond::below_prime]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.below_prime_loop.body
  (z : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize z i
    let i2 ← Array.index_usize a i1
    let i3 ← prime.PRIME
    ok (cont (iter1, all && (i2 < i3)))

/-- [rime_earned::respond::below_prime]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.below_prime_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => respond.below_prime_loop.body z iter1 all1)
    (iter, all)

/-- [rime_earned::respond::below_prime]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.below_prime
  (z : Slice (Array Std.U32 256#usize)) : Result Bool := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  respond.below_prime_loop { start := 0#usize, «end» := i1 } z true

/-- [rime_earned::respond::values]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.values_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← lift (UScalar.cast .Usize bits)
    let i1 ← 32#usize * i
    let i2 ← i1 * l
    let i3 ← «at» + i2
    let a ← mldsa.encode.unpack b i3 bits
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::respond::values]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.values_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (bits : Std.U32) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => respond.values_loop.body b «at» bits iter1 out1)
    (iter, out)

/-- [rime_earned::respond::values]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.values
  (b : Slice Std.U8) («at» : Std.Usize) (bits : Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) count
  respond.values_loop { start := 0#usize, «end» := count } b «at» bits out

/-- [rime_earned::respond::response_len]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.response_len (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.l1 row
  let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq row.kind params.Kind.Fixed
  let i1 ← if b
           then ok 608#usize
           else ok 640#usize
  i * i1

/-- [rime_earned::respond::framed]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.framed (row : params.Row) (b : Slice Std.U8) : Result Bool := do
  let len ← respond.response_len row
  match row.kind with
  | params.Kind.Fixed =>
    let i := Slice.len b
    let i1 ← 1#usize + len
    if i = i1
    then
      let i2 ← Slice.index_usize b 0#usize
      if i2 = 1#u8
      then ok true
      else
        let i3 := Slice.len b
        if i3 = 1#usize
        then let i4 ← Slice.index_usize b 0#usize
             ok (i4 = 0#u8)
        else ok false
    else
      let i2 := Slice.len b
      if i2 = 1#usize
      then let i3 ← Slice.index_usize b 0#usize
           ok (i3 = 0#u8)
      else ok false
  | params.Kind.Pieces => let i := Slice.len b
                          ok (i = len)
  | params.Kind.Groups =>
    let i := Slice.len b
    if i = len
    then
      let i1 ← params.Row.l1 row
      let v ← respond.values b 0#usize 20#u32 i1
      let s := alloc.vec.Vec.deref v
      respond.below_prime s
    else ok false

/-- [rime_earned::respond::add_mod]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.add_mod_loop.body
  (x : Slice (Array Std.U32 256#usize)) (modulus : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize z i
    let i2 ← Array.index_usize a i1
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let a1 ← Slice.index_usize x i3
    let i5 ← Array.index_usize a1 i4
    let i6 ← i2 + i5
    let i7 ← p / 256#usize
    let i8 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize z i7
    let i9 ← i6 % modulus
    let a3 ← Array.update a2 i8 i9
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::respond::add_mod]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.add_mod_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (modulus : Std.U32) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => respond.add_mod_loop.body x modulus iter1 z1)
    (iter, z)

/-- [rime_earned::respond::add_mod]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.add_mod
  (x : Slice (Array Std.U32 256#usize)) (modulus : Std.U32)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  respond.add_mod_loop { start := 0#usize, «end» := i1 } x modulus z

/-- [rime_earned::respond::masked_sum]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.masked_sum_loop0.body
  (u : file.Offset) (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (file.Offset × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (u, z))
  | some i =>
    let i1 ← Array.index_usize u.u0 i
    let i2 ← lift (UScalar.hcast .I32 modulus)
    let i3 ← 16#i32 * i2
    let i4 ← i1 + i3
    let i5 ← lift (IScalar.hcast .U32 i4)
    let x ← i5 % modulus
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z 0#usize
    let a1 ← Array.update a i x
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::respond::masked_sum]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.masked_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (u : file.Offset) (modulus : Std.U32)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (file.Offset × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => respond.masked_sum_loop0.body u modulus iter1 z1)
    (iter, z)

/-- [rime_earned::respond::masked_sum]: loop body 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.masked_sum_loop1.body
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8))
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let v ← Slice.index_usize replies l
    let s := alloc.vec.Vec.deref v
    let i ← params.Row.l1 row
    let v1 ← respond.values s 0#usize 20#u32 i
    let s1 := alloc.vec.Vec.deref v1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let s3 ← respond.add_mod s1 modulus s2
    let z1 := deref_mut_back s3
    ok (cont (iter1, z1))

/-- [rime_earned::respond::masked_sum]: loop 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.masked_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (replies : Slice (alloc.vec.Vec Std.U8)) (modulus : Std.U32)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => respond.masked_sum_loop1.body row replies modulus iter1
      z1)
    (iter, z)

/-- [rime_earned::respond::masked_sum]: loop body 2:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.masked_sum_loop2.body
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z i
    let i1 ← p % 256#usize
    let x ← Array.index_usize a i1
    let i2 ← core.num.U32.div_ceil modulus 2#u32
    let x1 ← if x < i2
             then ok x
             else do
                  let i3 ← x + mldsa.ring.Q
                  i3 - modulus
    let i3 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z i3
    let i4 ← p % 256#usize
    let a2 ← Array.update a1 i4 x1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::respond::masked_sum]: loop 2:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.masked_sum_loop2
  (iter : core.ops.range.Range Std.Usize) (modulus : Std.U32)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => respond.masked_sum_loop2.body modulus iter1 z1)
    (iter, z)

/-- [rime_earned::respond::masked_sum]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.masked_sum
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8)) (u : file.Offset)
  (modulus : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.l1 row
  let z ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let (u1, z1) ←
    respond.masked_sum_loop0 { start := 0#usize, «end» := 256#usize } u modulus
      z
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U32 256#usize)) z1 1#usize
  let a2 ← Array.update a1 u1.b 1#u32
  let i1 := Slice.len replies
  let v := index_mut_back a2
  let z2 ←
    respond.masked_sum_loop1 { start := 0#usize, «end» := i1 } row replies
      modulus v
  let i2 := alloc.vec.Vec.len z2
  let i3 ← 256#usize * i2
  respond.masked_sum_loop2 { start := 0#usize, «end» := i3 } modulus z2

/-- [rime_earned::respond::clear]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.clear_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i2 + mldsa.ring.Q
    let i4 ← 1#u32 <<< 18#i32
    let i5 ← i3 - i4
    let x ← i5 % mldsa.ring.Q
    let i6 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z i6
    let i7 ← p % 256#usize
    let a2 ← Array.update a1 i7 x
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::respond::clear]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.clear_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => respond.clear_loop.body iter1 z1)
    (iter, z)

/-- [rime_earned::respond::clear]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.clear
  (row : params.Row) (b : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let i ← params.Row.l1 row
  let z ← respond.values b 1#usize 19#u32 i
  let i1 := alloc.vec.Vec.len z
  let i2 ← 256#usize * i1
  respond.clear_loop { start := 0#usize, «end» := i2 } z

/-- [rime_earned::respond::clear_sum]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.clear_sum_loop.body
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × Bool) ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, whole))
  | some l =>
    let v ← Slice.index_usize replies l
    let i := alloc.vec.Vec.len v
    if whole && (i > 1#usize)
    then
      let v1 ← Slice.index_usize replies l
      let s := alloc.vec.Vec.deref v1
      let v2 ← respond.clear row s
      let s1 := alloc.vec.Vec.deref v2
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
      let s3 ← respond.add_mod s1 mldsa.ring.Q s2
      let z1 := deref_mut_back s3
      ok (cont (iter1, z1, true))
    else ok (cont (iter1, z, false))

/-- [rime_earned::respond::clear_sum]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.clear_sum_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (whole : Bool) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, z1, whole1) => respond.clear_sum_loop.body row replies iter1
      z1 whole1)
    (iter, z, whole)

/-- [rime_earned::respond::clear_sum]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.clear_sum
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8)) (u : file.Offset)
  :
  Result (Option (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.l1 row
  let z ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let a1 ← file.lifted u.u0
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U32 256#usize)) z 0#usize
  let z1 := index_mut_back a1
  let (a2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U32 256#usize)) z1 1#usize
  let a3 ← Array.update a2 u.b 1#u32
  let i1 := Slice.len replies
  let v := index_mut_back1 a3
  let (z2, whole) ←
    respond.clear_sum_loop { start := 0#usize, «end» := i1 } row replies v true
  if whole
  then ok (some z2)
  else ok none

/-- [rime_earned::respond::sum]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.sum
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8)) (u : file.Offset)
  :
  Result (Option (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  match row.kind with
  | params.Kind.Fixed => respond.clear_sum row replies u
  | params.Kind.Pieces =>
    let i ← 1#u32 <<< 20#i32
    let v ← respond.masked_sum row replies u i
    ok (some v)
  | params.Kind.Groups =>
    let i ← prime.PRIME
    let v ← respond.masked_sum row replies u i
    ok (some v)

/-- [rime_earned::respond::near]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.near_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) (l : Std.Usize)
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some s =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U32 256#usize))) v l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v1 s
    let a2 ← mldsa.ring.multiply c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let w1 := index_mut_back a3
    ok (cont (iter1, w1))

/-- [rime_earned::respond::near]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.near_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) (l : Std.Usize)
  (c : Array Std.U32 256#usize) (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => respond.near_loop0.body v l c iter1 w1)
    (iter, w)

/-- [rime_earned::respond::near]: loop body 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.near_loop1.body
  (point : Slice Std.U32) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (wide : Std.U32) (other : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← Slice.index_usize point p
    let i4 ← mldsa.ring.sub i2 i3
    let i5 ← mldsa.ring.centre i4
    let size ← mldsa.ring.size i5
    let wide1 ← if p < 256#usize
                then ok wide
                else ok other
    ok (cont (iter1, fine && (size <= wide1)))

/-- [rime_earned::respond::near]: loop 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.near_loop1
  (iter : core.ops.range.Range Std.Usize) (point : Slice Std.U32)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (fine : Bool) (wide : Std.U32)
  (other : Std.U32) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => respond.near_loop1.body point w wide other iter1
      fine1)
    (iter, fine)

/-- [rime_earned::respond::near]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.near
  (g : group.Group) (point : Slice Std.U32) (l : Std.Usize)
  (c : Array Std.U32 256#usize) (z : Slice (Array Std.U32 256#usize)) :
  Result Bool
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.k2 g.row
  let w ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 ← params.Row.terms g.row
  let i2 ← lift (UScalar.cast .U32 i1)
  let i3 ← g.row.nb2 - 10#u32
  let i4 ← i2 <<< i3
  let key ← 1#u32 + i4
  let i5 ← lift (UScalar.cast .U32 g.row.hw)
  let i6 ← params.CELL / g.row.l0
  let i7 ← i5 * i6
  let wide ← i7 + key
  let i8 ← lift (UScalar.cast .U32 g.row.ha)
  let i9 ← params.Row.coarse_step g.row
  let i10 ← i8 * i9
  let other ← i10 + key
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s1 ← mldsa.ring.Matrix.times g.a z s
  let w1 := deref_mut_back s1
  let i11 := alloc.vec.Vec.len w1
  let w2 ←
    respond.near_loop0 { start := 0#usize, «end» := i11 } g.images l c w1
  let i12 := Slice.len point
  respond.near_loop1 { start := 0#usize, «end» := i12 } point w2 true wide
    other

/-- [rime_earned::respond::point]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.point_loop.body
  (j : Std.Usize) (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64)
  (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32)
  (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize)
  (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64)
  (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32)
  (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32)
  (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64)
  (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64)
  (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32)
  (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64)
  (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64)
  (i46 : Std.U64) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (sent : alloc.vec.Vec Std.U16) (low : view.Low) (high : view.High)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i47 ←
      params.Row.places
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        }
    let i48 ← i47 * j
    let «at» ← i48 + p
    let steps ←
      params.Row.steps
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } p
    let v2 := low.pads
    let i49 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        «at»
    let i50 ← lift (core.convert.num.FromU32U8.from i49)
    let v3 := high.top
    let s1 := alloc.vec.Vec.deref v3
    let i51 ← view.nibble s1 «at»
    let i52 ← lift (core.convert.num.FromU32U8.from i51)
    let i53 ← steps * i52
    let pad ← i50 + i53
    let i54 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) sent
        p
    let i55 ← lift (core.convert.num.FromU32U16.from i54)
    let i56 ← 16#u32 * steps
    let i57 ← i55 + i56
    let i58 ← i57 - pad
    let i59 ← 16#u32 * steps
    let i60 ← i58 % i59
    let i61 ← params.CELL / steps
    let i62 ← i60 * i61
    let out1 ← alloc.vec.Vec.push out i62
    ok (cont (iter1, out1))

/-- [rime_earned::respond::point]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.point_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (i : Std.U8)
  (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32)
  (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize)
  (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64)
  (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64)
  (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64)
  (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32)
  (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (sent : alloc.vec.Vec Std.U16)
  (low : view.Low) (high : view.High) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => respond.point_loop.body j i k s i1 i2 i3 i4 i5 i6 i7
      i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26
      i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
      i45 i46 v v1 sent low high iter1 out1)
    (iter, out)

/-- [rime_earned::respond::point]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.point
  (g : group.Group) (commit : Slice Std.U8) (seeds : Slice Std.U8)
  (l : Std.Usize) (j : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let len ← pack.coarse_len g.row
  let i ← g.row.t + l
  let second ← view.SEED * i
  let i1 ← len * j
  let i2 ← view.PAIR + i1
  let i3 ← j + 1#usize
  let i4 ← len * i3
  let i5 ← view.PAIR + i4
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) commit { start := i2, «end» := i5 }
  let r ← pack.take_coarse g.row s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 ← lift (UScalar.cast .U16 l)
    let i7 ← i6 + 1#u16
    let i8 ← view.SEED * l
    let i9 ← l + 1#usize
    let i10 ← view.SEED * i9
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i8, «end» := i10 }
    let r1 ← view.low g i7 s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i11 ← lift (UScalar.cast .U16 l)
      let i12 ← i11 + 1#u16
      let i13 ← second + view.SEED
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := second, «end» := i13 }
      let r2 ← view.high g i12 s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i14 ← params.Row.places g.row
        let out := alloc.vec.Vec.with_capacity Std.U32 i14
        let i15 ← params.Row.places g.row
        let out1 ←
          respond.point_loop { start := 0#usize, «end» := i15 } j g.row.number
            g.row.kind g.row.set g.row.t g.row.n g.row.h g.row.b1 g.row.bw
            g.row.ba g.row.bb g.row.l0 g.row.l g.row.ratio g.row.fine 
            g.row.m g.row.hw g.row.ha g.row.hb g.row.cw g.row.ca g.row.cb
            g.row.d0 g.row.cap g.row.s0 g.row.ng g.row.nk g.row.listed
            g.row.peak g.row.squares g.row.k g.row.price g.row.ceiling 
            g.row.lm g.row.x1 g.row.x2 g.row.p1 g.row.p2 g.row.gam g.row.nb1
            g.row.nb2 g.row.chi g.row.a1 g.row.a2 g.row.nr g.row.fm g.row.fe
            g.row.nc g.row.lv g.row.dl g.row.counts g.row.sizes val val1 val2
            out
        ok (core.result.Result.Ok out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual

/-- [rime_earned::respond::close]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.close
  (g : group.Group) (commit : Slice Std.U8) (seeds : Slice Std.U8)
  (l : Std.Usize) (j : Std.Usize) (c : Array Std.U32 256#usize)
  (reply : Slice Std.U8) :
  Result Bool
  := do
  let r ← respond.point g commit seeds l j
  match r with
  | core.result.Result.Ok x =>
    let s := alloc.vec.Vec.deref x
    let v ← respond.clear g.row reply
    let s1 := alloc.vec.Vec.deref v
    respond.near g s l c s1
  | core.result.Result.Err _ => ok false

/-- [rime_earned::respond::far]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.far_loop.body
  (r : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v4 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (commits : Slice (alloc.vec.Vec Std.U8)) (seeds : Slice Std.U8)
  (j : Std.Usize) (c : Array Std.U32 256#usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some l =>
    if failed = 0#usize
    then
      let v5 ← Slice.index_usize replies l
      let i1 := alloc.vec.Vec.len v5
      if i1 > 1#usize
      then
        let v6 ← Slice.index_usize commits l
        let s := alloc.vec.Vec.deref v6
        let v7 ← Slice.index_usize replies l
        let s1 := alloc.vec.Vec.deref v7
        let b ←
          respond.close
            {
              row := r,
              did := a,
              gid := a1,
              a := m,
              a1 := v,
              pk := v1,
              tr := a2,
              low := v2,
              images := v3,
              «public» := pk,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a3,
              moves := v4,
              «seal» := i
            } s seeds l j c s1
        if b
        then ok (cont (iter1, failed))
        else let failed1 ← l + 1#usize
             ok (cont (iter1, failed1))
      else ok (cont (iter1, failed))
    else ok (cont (iter1, failed))

/-- [rime_earned::respond::far]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.far_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v4 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (commits : Slice (alloc.vec.Vec Std.U8)) (seeds : Slice Std.U8)
  (j : Std.Usize) (c : Array Std.U32 256#usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (failed : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, failed1) => respond.far_loop.body r a a1 m v v1 a2 v2 v3 pk g
      g1 g2 p t a3 v4 i commits seeds j c replies iter1 failed1)
    (iter, failed)

/-- [rime_earned::respond::far]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.far
  (g : group.Group) (commits : Slice (alloc.vec.Vec Std.U8))
  (seeds : Slice Std.U8) (j : Std.Usize) (c : Array Std.U32 256#usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len g.images
  respond.far_loop { start := 0#usize, «end» := i } g.row g.did g.gid 
    g.a g.a1 g.pk g.tr g.low g.images g.public g.wide g.coarse g.fine 
    g.first g.tables g.admit g.moves g.seal commits seeds j c replies 0#usize

/-- [rime_earned::respond::others]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.others
  (s : signer.Signer) (set : Std.U64) : Result (alloc.vec.Vec Std.U16) := do
  let i ← params.Row.first_party s.g.row
  let i1 ← s.i - i
  let i2 ← 1#u64 <<< i1
  let i3 ← lift (~~~ i2)
  let i4 ← lift (set &&& i3)
  view.members s.g.row i4

/-- [rime_earned::respond::still_sound]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.still_sound
  (s : signer.Signer) : Result (core.result.Result Unit Abort) := do
  let b ← signer.Signer.sound s
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::respond::tag]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.tag
  (key : Array Std.U8 32#usize) («from» : Std.U16) («to» : Std.U16)
  (vw : Array Std.U8 64#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 136#usize 0#u8
  let a1 := Array.repeat 1#usize a
  let block ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 1#usize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a1
  let s ← lift (Array.to_slice (Array.make 3#usize [ 116#u8, 97#u8, 103#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice vw)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 «from»
  let f3 ← frame.Framed.word f2 «to»
  let a2 ← frame.Framed.public 64#usize f3
  let (s2, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U8 136#usize)))
      block ()
  let s3 ← capped.hash.f key frame.TAGS 0#u32 a2 s2
  let a3 := index_mut_back s3
  let a4 ← Array.index_usize a3 0#usize
  let s4 ← lift (Array.to_slice a4)
  capped.wipe.cut 32#usize s4 0#usize

/-- [rime_earned::respond::tagged_with]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.tagged_with
  (s : signer.Signer) (set : Std.U64) : Result (alloc.vec.Vec Std.U16) := do
  let b ←
    params.Kind.Insts.CoreCmpPartialEqKind.eq s.g.row.kind params.Kind.Fixed
  if b
  then ok (alloc.vec.Vec.new Std.U16)
  else respond.others s set

/-- [rime_earned::respond::put_tags]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.put_tags_loop.body
  (s : signer.Signer) (vw : Array Std.U8 64#usize)
  («to» : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) «to»
        a
    let w ← signer.Signer.pair s i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) «to»
        a
    let tag ← respond.tag w s.i i1 vw
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tag ()
    ct.open_slice core.marker.CopyU8 s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tag ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1))

/-- [rime_earned::respond::put_tags]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.put_tags_loop
  (iter : core.ops.range.Range Std.Usize) (s : signer.Signer)
  (vw : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8)
  («to» : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => respond.put_tags_loop.body s vw «to» iter1 out1)
    (iter, out)

/-- [rime_earned::respond::put_tags]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.put_tags
  (s : signer.Signer) (set : Std.U64) (vw : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «to» ← respond.tagged_with s set
  let i := alloc.vec.Vec.len «to»
  respond.put_tags_loop { start := 0#usize, «end» := i } s vw out «to»

/-- [rime_earned::respond::tagged]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.tagged_loop.body
  (s : signer.Signer) (vw : Array Std.U8 64#usize)
  («from» : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (want : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        «from» a
    let w ← signer.Signer.pair s i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        «from» a
    let w1 ← respond.tag w i1 s.i vw
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 want s1
    ok (cont (iter1, v))

/-- [rime_earned::respond::tagged]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.tagged_loop
  (iter : core.ops.range.Range Std.Usize) (s : signer.Signer)
  (vw : Array Std.U8 64#usize) («from» : alloc.vec.Vec Std.U16)
  (want : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, want1) => respond.tagged_loop.body s vw «from» iter1 want1)
    (iter, want)

/-- [rime_earned::respond::tagged]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.tagged
  (s : signer.Signer) (set : Std.U64) (vw : Array Std.U8 64#usize)
  (tags : Slice Std.U8) :
  Result Bool
  := do
  let «from» ← respond.tagged_with s set
  let i := alloc.vec.Vec.len «from»
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let want ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := alloc.vec.Vec.len «from»
  let want1 ←
    respond.tagged_loop { start := 0#usize, «end» := i2 } s vw «from» want
  let s1 := alloc.vec.Vec.deref want1
  capped.wipe.same s1 tags

/-- [rime_earned::respond::unmasked]: loop body 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.unmasked_loop0_loop0.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (shift : capped.wipe.Wiped (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.I32))) ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, z))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) w l
    let i1 ← Array.index_usize a i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) shift
        i
    let i3 ← lift (core.num.I32.wrapping_add i1 i2)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let i4 ← lift (IScalar.hcast .U32 i3)
    let a2 ← Array.update a1 i i4
    let v := index_mut_back a2
    ok (cont (iter1, w, v, shift))

/-- [rime_earned::respond::unmasked]: loop 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.unmasked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (l : Std.Usize) (shift : capped.wipe.Wiped (alloc.vec.Vec Std.I32)) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, w1, z1, shift1) => respond.unmasked_loop0_loop0.body l iter1
      w1 z1 shift1)
    (iter, w, z, shift)

/-- [rime_earned::respond::unmasked]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.unmasked_loop0.body
  (share : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (x : session.Ready)
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Ready ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let a ← Slice.index_usize share l
    let a1 ← mldsa.ring.challenge_times x.c a
    let s ← lift (Array.to_slice a1)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneI32 s
    let shift ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) v
    let (w, z1) ←
      respond.unmasked_loop0_loop0 { start := 0#usize, «end» := 256#usize } 
        x.y z l shift
    ok (cont (iter1, { x with y := w }, z1))

/-- [rime_earned::respond::unmasked]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.unmasked_loop0
  (iter : core.ops.range.Range Std.Usize) (x : session.Ready)
  (share : Slice (Array Std.I32 256#usize))
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, x1, z1) => respond.unmasked_loop0.body share iter1 x1 z1)
    (iter, x, z)

/-- [rime_earned::respond::unmasked]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.unmasked
  (x : session.Ready) (share : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len share
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let z ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len share
  respond.unmasked_loop0 { start := 0#usize, «end» := i1 } x share z

/-- [rime_earned::respond::put_values]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.put_values_loop.body
  (z : Slice (Array Std.U32 256#usize)) (bits : Std.U32) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize z l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← len * l
    let i1 ← «at» + i
    let s1 ← mldsa.encode.pack a bits s i1
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [rime_earned::respond::put_values]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => respond.put_values_loop.body z bits «at» len iter1
      out1)
    (iter, out)

/-- [rime_earned::respond::put_values]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.put_values
  (z : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize core.marker.CopyU32) z
  let «at» := alloc.vec.Vec.len out
  let i ← lift (UScalar.cast .Usize bits)
  let len ← 32#usize * i
  let i1 := Slice.len z
  let i2 ← len * i1
  let i3 ← «at» + i2
  let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i3 0#u8
  let i4 := Slice.len z
  respond.put_values_loop { start := 0#usize, «end» := i4 } z bits out1 «at»
    len

/-- [rime_earned::respond::put_clear]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.put_clear_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Std.U32) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, outside))
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← 1#u32 <<< 18#i32
    let lifted ← lift (core.num.U32.wrapping_add i2 i3)
    let i4 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z i4
    let i5 ← p % 256#usize
    let a2 ← Array.update a1 i5 lifted
    let i6 ← lifted >>> 19#i32
    let outside1 ← lift (outside ||| i6)
    let v := index_mut_back a2
    ok (cont (iter1, v, outside1))

/-- [rime_earned::respond::put_clear]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.put_clear_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (outside : Std.U32) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    Std.U32)
  := do
  loop
    (fun (iter1, z1, outside1) => respond.put_clear_loop.body iter1 z1
      outside1)
    (iter, z, outside)

/-- [rime_earned::respond::put_clear]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.put_clear
  (share : Slice (Array Std.I32 256#usize)) (x : session.Ready)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let z ← respond.unmasked x share
  let i := Slice.len share
  let i1 ← 256#usize * i
  let (z1, outside) ←
    respond.put_clear_loop { start := 0#usize, «end» := i1 } z 0#u32
  let fits ← ct.open core.core.marker.CopyBool (outside = 0#u32)
  if fits
  then
    let s := alloc.vec.Vec.deref z1
    let out1 ← respond.put_values s 19#u32 out
    ok (true, out1)
  else ok (false, out)

/-- [rime_earned::respond::mask_values]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.mask_values_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 136#usize))
  (iter : core.ops.range.Range Std.Usize)
  (b : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        136#usize)) v a
    let s ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s
    ok (cont (iter1, v1))

/-- [rime_earned::respond::mask_values]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.mask_values_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 136#usize))
  (b : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, b1) => respond.mask_values_loop0.body v iter1 b1)
    (iter, b)

/-- [rime_earned::respond::mask_values]: loop body 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.mask_values_loop1.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some x =>
    let i ← 5#usize * x
    let «at» ← i / 2#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v «at»
    let i2 ← lift (core.convert.num.FromU32U8.from i1)
    let i3 ← «at» + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i3
    let i5 ← lift (core.convert.num.FromU32U8.from i4)
    let i6 ← i5 <<< 8#i32
    let i7 ← lift (i2 ||| i6)
    let i8 ← «at» + 2#usize
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i8
    let i10 ← lift (core.convert.num.FromU32U8.from i9)
    let i11 ← i10 <<< 16#i32
    let word ← lift (i7 ||| i11)
    let i12 ← x % 2#usize
    let i13 ← 4#usize * i12
    let i14 ← word >>> i13
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 x
    let i15 ← lift (i14 &&& 1048575#u32)
    let v2 := index_mut_back i15
    ok (cont (iter1, v2))

/-- [rime_earned::respond::mask_values]: loop 1:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.mask_values_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v2) => respond.mask_values_loop1.body v iter1 v2)
    (iter, v1)

/-- [rime_earned::respond::mask_values]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.mask_values
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  let a := Array.repeat 136#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      count
  let blocks ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let s1 ← capped.hash.f key frame.MASKS 0#u32 label s
  let i ← 136#usize * count
  let i1 ← i + 1#usize
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let b ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 := deref_mut_back s1
  let b1 ← respond.mask_values_loop0 { start := 0#usize, «end» := count } v2 b
  let v3 ← alloc.vec.Vec.push b1 0#u8
  let i2 ← 136#usize * count
  let i3 ← i2 * 2#usize
  let i4 ← i3 / 5#usize
  let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
  let i5 := alloc.vec.Vec.len out
  let v5 ← respond.mask_values_loop1 { start := 0#usize, «end» := i5 } v3 out
  ok v5

/-- [rime_earned::respond::add_mask]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.add_mask_loop.body
  (up : Bool) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize))
  (m : capped.wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U32))) (Slice (Array
    Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize z i
    let x ← Array.index_usize a i1
    let i2 ←
      if up
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) m
            p
        ok (core.num.U32.wrapping_add x i3)
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) m
            p
        ok (core.num.U32.wrapping_sub x i3)
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize z i3
    let a2 ← Array.update a1 i4 i2
    let s := index_mut_back a2
    ok (cont (iter1, s, m))

/-- [rime_earned::respond::add_mask]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (up : Bool)
  (z : Slice (Array Std.U32 256#usize))
  (m : capped.wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1, m1) => respond.add_mask_loop.body up iter1 z1 m1)
    (iter, z, m)

/-- [rime_earned::respond::add_mask]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.add_mask
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 640#usize * i
  let i2 ← core.num.Usize.div_ceil i1 136#usize
  let m ← respond.mask_values key label i2
  let i3 := Slice.len z
  let i4 ← 256#usize * i3
  respond.add_mask_loop { start := 0#usize, «end» := i4 } up z m

/-- [rime_earned::respond::add_prime_mask]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.add_prime_mask_loop.body
  (up : Bool) (v : alloc.vec.Vec Std.U32) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (p : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Std.Usize) ((Slice (Array Std.U32 256#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, p))
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v x
    let i1 ← prime.PRIME
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let i3 ← i2 >>> 31#i32
    let i4 ← ct.open core.marker.CopyU32 i3
    if i4 = 1#u32
    then
      if p < count
      then
        let i5 ← p / 256#usize
        let i6 ← p % 256#usize
        let a ← Slice.index_usize z i5
        let old ← Array.index_usize a i6
        let i7 ←
          if up
          then
            do
            let i8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) v x
            ok (core.num.U32.wrapping_add old i8)
          else
            do
            let i8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) v x
            ok (core.num.U32.wrapping_sub old i8)
        let i8 ← p / 256#usize
        let i9 ← p % 256#usize
        let (a1, index_mut_back) ← Slice.index_mut_usize z i8
        let a2 ← Array.update a1 i9 i7
        let p1 ← p + 1#usize
        let s := index_mut_back a2
        ok (cont (iter1, s, p1))
      else ok (cont (iter1, z, p))
    else ok (cont (iter1, z, p))

/-- [rime_earned::respond::add_prime_mask]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.add_prime_mask_loop
  (iter : core.ops.range.Range Std.Usize) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) (v : alloc.vec.Vec Std.U32)
  (count : Std.Usize) (p : Std.Usize) :
  Result ((Slice (Array Std.U32 256#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, z1, p1) => respond.add_prime_mask_loop.body up v count iter1
      z1 p1)
    (iter, z, p)

/-- [rime_earned::respond::add_prime_mask]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.add_prime_mask
  (blocks : Std.Usize) (key : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Bool × (Slice (Array Std.U32 256#usize)))
  := do
  let m ← respond.mask_values key label blocks
  let i := Slice.len z
  let count ← 256#usize * i
  let i1 := alloc.vec.Vec.len m
  let (z1, p) ←
    respond.add_prime_mask_loop { start := 0#usize, «end» := i1 } up z m count
      0#usize
  ok (decide (p = count), z1)

/-- [rime_earned::respond::one]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.one (s : signer.Signer) (l : Std.U16) : Result Std.U64 := do
  let i ← params.Row.first_party s.g.row
  let i1 ← l - i
  1#u64 <<< i1

/-- [rime_earned::respond::add_masks]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.add_masks_loop.body
  (g : group.Group) (i : Std.U16) (s : signer.Secret)
  (label : Array Std.U8 64#usize) («with» : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (whole : Bool) (met : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Bool × Std.U64) ((Slice (Array Std.U32 256#usize)) × Bool ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, whole, met))
  | some a =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        «with» a
    let b ←
      params.Kind.Insts.CoreCmpPartialEqKind.eq g.row.kind params.Kind.Groups
    let (z1, whole1) ←
      if b
      then
        do
        let i1 ← rows.mask_blocks g.row
        let w ← signer.Signer.pair { g, i, secret := s } l
        let (b1, z2) ← respond.add_prime_mask i1 w label (i < l) z
        ok (z2, whole && b1)
      else
        do
        let w ← signer.Signer.pair { g, i, secret := s } l
        let z2 ← respond.add_mask w label (i < l) z
        ok (z2, whole)
    let i1 ← respond.one { g, i, secret := s } l
    let met1 ← lift (met ||| i1)
    ok (cont (iter1, z1, whole1, met1))

/-- [rime_earned::respond::add_masks]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.add_masks_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.U16)
  (s : signer.Secret) (label : Array Std.U8 64#usize)
  (z : Slice (Array Std.U32 256#usize)) («with» : alloc.vec.Vec Std.U16)
  (whole : Bool) (met : Std.U64) :
  Result ((Slice (Array Std.U32 256#usize)) × Bool × Std.U64)
  := do
  loop
    (fun (iter1, z1, whole1, met1) => respond.add_masks_loop.body g i s label
      «with» iter1 z1 whole1 met1)
    (iter, z, whole, met)

/-- [rime_earned::respond::add_masks]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.add_masks
  (s : signer.Signer) (set : Std.U64) (label : Array Std.U8 64#usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((Bool × Std.U64) × (Slice (Array Std.U32 256#usize)))
  := do
  let «with» ← respond.others s set
  let met ← respond.one s s.i
  let i := alloc.vec.Vec.len «with»
  let (z1, whole, met1) ←
    respond.add_masks_loop { start := 0#usize, «end» := i } s.g s.i s.secret
      label z «with» true met
  ok ((whole, met1), z1)

/-- [rime_earned::respond::reduce]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.reduce_loop.body
  (kind : params.Kind) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize z i
    let x ← Array.index_usize a i1
    let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq kind params.Kind.Groups
    let i2 ←
      if b
      then
        do
        let i3 ← lift (UScalar.hcast .I32 x)
        let i4 ← lift (core.convert.num.FromI64I32.from i3)
        prime.reduce_signed i4
      else ok (x &&& 1048575#u32)
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize z i3
    let a2 ← Array.update a1 i4 i2
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::respond::reduce]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (kind : params.Kind)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => respond.reduce_loop.body kind iter1 z1)
    (iter, z)

/-- [rime_earned::respond::reduce]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.reduce
  (kind : params.Kind) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  respond.reduce_loop { start := 0#usize, «end» := i1 } kind z

/-- [rime_earned::respond::mask_label]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.mask_label_loop.body
  (x : session.Ready) (iter : core.ops.range.Range Std.Usize)
  (signs : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (session.Ready × (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, signs))
  | some i =>
    let i1 ← Array.index_usize x.c i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.hcast .U8 i2)
    let a ← Array.update signs i i3
    ok (cont (iter1, a))

/-- [rime_earned::respond::mask_label]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.mask_label_loop
  (iter : core.ops.range.Range Std.Usize) (x : session.Ready)
  (signs : Array Std.U8 256#usize) :
  Result (session.Ready × (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, signs1) => respond.mask_label_loop.body x iter1 signs1)
    (iter, signs)

/-- [rime_earned::respond::mask_label]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.mask_label
  (vw : Array Std.U8 64#usize) (j : Std.Usize) (x : session.Ready) :
  Result (Array Std.U8 64#usize)
  := do
  let signs := Array.repeat 256#usize 0#u8
  let (x1, signs1) ←
    respond.mask_label_loop { start := 0#usize, «end» := 256#usize } x signs
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 109#u8, 97#u8, 115#u8, 107#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice vw)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 j)
  let f2 ← frame.Framed.word f1 i
  let s2 := alloc.vec.Vec.deref x1.ctilde
  let f3 ← frame.Framed.part f2 s2
  let s3 ← lift (Array.to_slice signs1)
  let f4 ← frame.Framed.part f3 s3
  frame.Framed.public 64#usize f4

/-- [rime_earned::respond::masked]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.masked
  (s : signer.Signer) (set : Std.U64) (label : Array Std.U8 64#usize)
  (share : Slice (Array Std.I32 256#usize)) (x : session.Ready) :
  Result ((Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) × Std.U64)
  := do
  let z ← respond.unmasked x share
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
  let ((whole, met), s2) ← respond.add_masks s set label s1
  if whole
  then
    let v := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s4 ← respond.reduce s.g.row.kind s3
    let v1 := deref_mut_back1 s4
    ok (some v1, met)
  else ok (none, met)

/-- [rime_earned::respond::all_masked]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.all_masked_loop.body
  (s : signer.Signer) (set : Std.U64) (mirror : Std.U64)
  (vw : Array Std.U8 64#usize) (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (named : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))) × Bool)
    ((alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, named))
  | some a =>
    let i ← Slice.index_usize list a
    let o1 ← Slice.index_usize ready i
    match o1 with
    | none => ok (cont (iter1, out, named))
    | some x =>
      let i1 ← Slice.index_usize list a
      let a1 ← respond.mask_label vw i1 x
      let (z, met) ← respond.masked s set a1 share x
      let i2 ← lift (~~~ mirror)
      match z with
      | none => ok (cont (iter1, out, named && (met = i2)))
      | some z1 =>
        let out1 ← alloc.vec.Vec.push out z1
        ok (cont (iter1, out1, named && (met = i2)))

/-- [rime_earned::respond::all_masked]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.all_masked_loop
  (iter : core.ops.range.Range Std.Usize) (s : signer.Signer) (set : Std.U64)
  (mirror : Std.U64) (vw : Array Std.U8 64#usize)
  (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (out : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (named : Bool) :
  Result ((alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) × Bool)
  := do
  loop
    (fun (iter1, out1, named1) => respond.all_masked_loop.body s set mirror vw
      share ready list iter1 out1 named1)
    (iter, out, named)

/-- [rime_earned::respond::all_masked]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.all_masked
  (s : signer.Signer) (set : Std.U64) (mirror : Std.U64)
  (vw : Array Std.U8 64#usize) (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize) :
  Result ((alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) × Bool)
  := do
  let i := Slice.len list
  let out :=
    alloc.vec.Vec.with_capacity (capped.wipe.Wiped (alloc.vec.Vec (Array
      Std.U32 256#usize))) i
  let i1 := Slice.len list
  respond.all_masked_loop { start := 0#usize, «end» := i1 } s set mirror vw
    share ready list out true

/-- [rime_earned::respond::put_all_clear]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.put_all_clear_loop.body
  (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize list a
    let o1 ← Slice.index_usize ready i
    match o1 with
    | none => ok (cont (iter1, out))
    | some x =>
      let (b, out1) ← respond.put_clear share x out
      let i1 ← lift (core.convert.num.FromU8Bool.from b)
      let i2 ← i1 <<< a
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out1 «at»
      let i4 ← lift (i3 ||| i2)
      let out2 := index_mut_back i4
      ok (cont (iter1, out2))

/-- [rime_earned::respond::put_all_clear]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.put_all_clear_loop
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => respond.put_all_clear_loop.body share ready list «at»
      iter1 out1)
    (iter, out)

/-- [rime_earned::respond::put_all_clear]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.put_all_clear
  (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «at» := alloc.vec.Vec.len out
  let out1 ← alloc.vec.Vec.push out 0#u8
  let i := Slice.len list
  respond.put_all_clear_loop { start := 0#usize, «end» := i } share ready list
    out1 «at»

/-- [rime_earned::respond::room]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.room
  (row : params.Row) (count : Std.Usize) : Result Std.Usize := do
  let i ← respond.response_len row
  let i1 ← i * count
  1#usize + i1

/-- [rime_earned::respond::put_responses]: loop body 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop_body]
def _root_.rime_earned.respond.put_responses_loop.body
  (all : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))) all a
    let s := alloc.vec.Vec.deref w
    let out1 ← respond.put_values s 20#u32 out
    ok (cont (iter1, out1))

/-- [rime_earned::respond::put_responses]: loop 0:
    Source: 'rime-earned/src/respond.rs' -/
@[rust_loop]
def _root_.rime_earned.respond.put_responses_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (all : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => respond.put_responses_loop.body all iter1 out1)
    (iter, out)

/-- [rime_earned::respond::put_responses]:
    Source: 'rime-earned/src/respond.rs' -/
def _root_.rime_earned.respond.put_responses
  (s : signer.Signer) (set : Std.U64) (mirror : Std.U64)
  (vw : Array Std.U8 64#usize) (share : Slice (Array Std.I32 256#usize))
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec Std.U8))
  := do
  let b ←
    params.Kind.Insts.CoreCmpPartialEqKind.eq s.g.row.kind params.Kind.Fixed
  if b
  then
    let r ← respond.still_sound s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let out1 ← respond.put_all_clear share ready list out
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  else
    let (all, named) ← respond.all_masked s set mirror vw share ready list
    let r ← respond.still_sound s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if named
      then
        let i := alloc.vec.Vec.len all
        let i1 := Slice.len list
        if i != i1
        then ok (core.result.Result.Err Abort.Nobody, out)
        else
          let i2 := alloc.vec.Vec.len all
          let out1 ←
            respond.put_responses_loop { start := 0#usize, «end» := i2 } out
              all
          ok (core.result.Result.Ok (), out1)
      else ok (core.result.Result.Err Abort.Fault, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)

end rime_earned
