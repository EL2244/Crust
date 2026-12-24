-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.CoreSrcArrayEquality
import Rust.MoulinMPC.Funs.EngineParams
import Rust.MoulinMPC.Funs.Hash
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::crs::drain]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.drain_loop.body
  (i : Std.U64) (i1 : Std.U32) (width : Std.U32) (lane : Slice Std.U64)
  (held : Std.U128) (bits : Std.U32) (filled : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.U128 × Std.U32 × Std.Usize)
    ((Slice Std.U64) × Std.U128 × Std.U32 × Std.Usize))
  := do
  if bits >= width
  then
    let i2 := Slice.len lane
    if filled < i2
    then
      let i3 ← lift (UScalar.cast .U64 held)
      let i4 ← 64#u32 - i1
      let i5 ← core.num.U64.MAX >>> i4
      let x ← lift (i3 &&& i5)
      let s ← Slice.update lane filled x
      let i6 ← lift (UScalar.cast_fromBool .Usize (x < i))
      let filled1 ← filled + i6
      let held1 ← held >>> width
      let bits1 ← bits - width
      ok (cont (s, held1, bits1, filled1))
    else ok (done (lane, held, bits, filled))
  else ok (done (lane, held, bits, filled))

/-- [moulin_mpc::crs::drain]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.drain_loop
  (i : Std.U64) (i1 : Std.U32) (lane : Slice Std.U64) (held : Std.U128)
  (bits : Std.U32) (filled : Std.Usize) (width : Std.U32) :
  Result ((Slice Std.U64) × Std.U128 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (lane1, held1, bits1, filled1) => crs.drain_loop.body i i1 width lane1
      held1 bits1 filled1)
    (lane, held, bits, filled)

/-- [moulin_mpc::crs::drain]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.drain
  (prime : ring.prime.Prime) (lane : Slice Std.U64) (held : Std.U128)
  (bits : Std.U32) (filled : Std.Usize) :
  Result ((Std.U128 × Std.U32 × Std.Usize) × (Slice Std.U64))
  := do
  let i ← prime.bits + 7#u32
  let i1 ← i / 8#u32
  let width ← i1 * 8#u32
  let (lane1, held1, bits1, filled1) ←
    crs.drain_loop prime.value prime.bits lane held bits filled width
  ok ((held1, bits1, filled1), lane1)

/-- [moulin_mpc::crs::fill]: loop body 1:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.fill_loop0_loop0.body
  (primes : Array Std.Usize 4#usize) (degree : Std.Usize)
  (words : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U64) (filled : Array Std.Usize 4#usize)
  (held : Array Std.U128 4#usize) (bits : Array Std.U32 4#usize)
  (missing : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Array Std.Usize 4#usize) × (Array Std.U128 4#usize) × (Array Std.U32
    4#usize) × Bool) ((Slice Std.U64) × (Array Std.Usize 4#usize) × (Array
    Std.U128 4#usize) × (Array Std.U32 4#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, filled, held, bits, missing))
  | some l =>
    let i ← Array.index_usize primes l
    if i < 4#usize
    then
      let i1 ← Array.index_usize filled l
      if i1 < degree
      then
        let i2 ← degree * l
        let i3 ← l + 1#usize
        let i4 ← degree * i3
        let (lane, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) values
            { start := i2, «end» := i4 }
        let i5 ← Array.index_usize held l
        let i6 ← Array.index_usize words l
        let i7 ← lift (UScalar.cast .U128 i6)
        let i8 ← Array.index_usize bits l
        let i9 ← i7 <<< i8
        let all ← lift (i5 ||| i9)
        let a ← ring.prime.PRIMES
        let i10 ← Array.index_usize primes l
        let p ← Array.index_usize a i10
        let i11 ← Array.index_usize bits l
        let i12 ← i11 + 64#u32
        let i13 ← Array.index_usize filled l
        let ((i14, i15, i16), lane1) ← crs.drain p lane all i12 i13
        let a1 ← Array.update held l i14
        let a2 ← Array.update bits l i15
        let filled1 ← Array.update filled l i16
        let i17 ← Array.index_usize filled1 l
        let values1 := index_mut_back lane1
        ok (cont (iter1, values1, filled1, a1, a2, missing || (i17 < degree)))
      else ok (cont (iter1, values, filled, held, bits, missing))
    else ok (cont (iter1, values, filled, held, bits, missing))

/-- [moulin_mpc::crs::fill]: loop 1:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.fill_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (primes : Array Std.Usize 4#usize)
  (values : Slice Std.U64) (degree : Std.Usize)
  (filled : Array Std.Usize 4#usize) (held : Array Std.U128 4#usize)
  (bits : Array Std.U32 4#usize) (missing : Bool)
  (words : Array Std.U64 4#usize) :
  Result ((Slice Std.U64) × (Array Std.Usize 4#usize) × (Array Std.U128
    4#usize) × (Array Std.U32 4#usize) × Bool)
  := do
  loop
    (fun (iter1, values1, filled1, held1, bits1, missing1) =>
      crs.fill_loop0_loop0.body primes degree words iter1 values1 filled1 held1
      bits1 missing1)
    (iter, values, filled, held, bits, missing)

/-- [moulin_mpc::crs::fill]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.fill_loop0.body
  (primes : Array Std.Usize 4#usize) (degree : Std.Usize)
  (streams : moulin_core.hash.Four) (values : Slice Std.U64)
  (filled : Array Std.Usize 4#usize) (held : Array Std.U128 4#usize)
  (bits : Array Std.U32 4#usize) (missing : Bool) (room : Std.Usize) :
  Result (ControlFlow (moulin_core.hash.Four × (Slice Std.U64) × (Array
    Std.Usize 4#usize) × (Array Std.U128 4#usize) × (Array Std.U32 4#usize) ×
    Bool × Std.Usize) ((Slice Std.U64) × (Array Std.Usize 4#usize)))
  := do
  if missing
  then
    if room > 0#usize
    then
      let (words, streams1) ←
        moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four streams
      let (values1, filled1, held1, bits1, missing1) ←
        crs.fill_loop0_loop0 { start := 0#usize, «end» := 4#usize } primes
          values degree filled held bits false words
      let room1 ← room - 1#usize
      ok (cont (streams1, values1, filled1, held1, bits1, missing1, room1))
    else ok (done (values, filled))
  else ok (done (values, filled))

/-- [moulin_mpc::crs::fill]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.fill_loop0
  (streams : moulin_core.hash.Four) (primes : Array Std.Usize 4#usize)
  (values : Slice Std.U64) (degree : Std.Usize)
  (filled : Array Std.Usize 4#usize) (held : Array Std.U128 4#usize)
  (bits : Array Std.U32 4#usize) (missing : Bool) (room : Std.Usize) :
  Result ((Slice Std.U64) × (Array Std.Usize 4#usize))
  := do
  loop
    (fun (streams1, values1, filled1, held1, bits1, missing1, room1) =>
      crs.fill_loop0.body primes degree streams1 values1 filled1 held1 bits1
      missing1 room1)
    (streams, values, filled, held, bits, missing, room)

/-- [moulin_mpc::crs::fill]: loop body 3:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.fill_loop1_loop0.body
  (degree : Std.Usize) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← degree * l
    let i2 ← i1 + i
    let s ← Slice.update values i2 0#u64
    ok (cont (iter1, s))

/-- [moulin_mpc::crs::fill]: loop 3:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.fill_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (degree : Std.Usize) (l : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, values1) => crs.fill_loop1_loop0.body degree l iter1 values1)
    (iter, values)

/-- [moulin_mpc::crs::fill]: loop body 2:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.fill_loop1.body
  (primes : Array Std.Usize 4#usize) (degree : Std.Usize)
  (filled : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let i ← Array.index_usize primes l
    if i < 4#usize
    then
      let i1 ← Array.index_usize filled l
      let values1 ←
        crs.fill_loop1_loop0 { start := i1, «end» := degree } values degree l
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [moulin_mpc::crs::fill]: loop 2:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.fill_loop1
  (iter : core.ops.range.Range Std.Usize) (primes : Array Std.Usize 4#usize)
  (values : Slice Std.U64) (degree : Std.Usize)
  (filled : Array Std.Usize 4#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, values1) => crs.fill_loop1.body primes degree filled iter1
      values1)
    (iter, values)

/-- [moulin_mpc::crs::fill]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.fill
  (streams : moulin_core.hash.Four) (primes : Array Std.Usize 4#usize)
  (values : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len values
  let degree ← i / 4#usize
  let filled := Array.repeat 4#usize 0#usize
  let held := Array.repeat 4#usize 0#u128
  let bits := Array.repeat 4#usize 0#u32
  let i1 ← 2#usize * degree
  let room ← i1 + ring.prime.TRIES
  let (values1, filled1) ←
    crs.fill_loop0 streams primes values degree filled held bits true room
  crs.fill_loop1 { start := 0#usize, «end» := 4#usize } primes values1 degree
    filled1

/-- [moulin_mpc::crs::stream]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.stream
  («name» : Str) (seed : Option (Array Std.U8 64#usize)) (i : Std.Usize)
  (j : Std.Usize) (prime : Std.Usize) :
  Result moulin_core.hash.Stream
  := do
  let i1 ← 1#usize <<< 16#i32
  massert (i < i1)
  let i2 ← 1#usize <<< 16#i32
  massert (j < i2)
  let i3 ← lift (UScalar.cast .U16 i)
  let i4 ← lift (core.num.U16.to_le_bytes i3)
  let i5 ← lift (UScalar.cast .U16 j)
  let j1 ← lift (core.num.U16.to_le_bytes i5)
  let i6 ← lift (UScalar.cast .U16 prime)
  let prime1 ← lift (core.num.U16.to_le_bytes i6)
  match seed with
  | none =>
    let s ← core.str.Str.as_bytes «name»
    let s1 ← lift (Array.to_slice i4)
    let s2 ← lift (Array.to_slice j1)
    let s3 ← lift (Array.to_slice prime1)
    let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
    moulin_core.hash.g labels.CRS s4
  | some seed1 =>
    let s ← core.str.Str.as_bytes «name»
    let s1 ← lift (Array.to_slice seed1)
    let s2 ← lift (Array.to_slice i4)
    let s3 ← lift (Array.to_slice j1)
    let s4 ← lift (Array.to_slice prime1)
    let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
    moulin_core.hash.g labels.CRS s5

/-- [moulin_mpc::crs::expand]: loop body 1:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.expand_loop0_loop0.body
  (modulus : ring.prime.Modulus) («name» : Str)
  (seed : Option (Array Std.U8 64#usize)) (first : Std.Usize)
  (columns : Std.Usize) (count : Std.Usize) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream)
  (primes : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Stream) × (Array Std.Usize 4#usize)) ((alloc.vec.Vec
    moulin_core.hash.Stream) × (Array Std.Usize 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, primes))
  | some l =>
    let i ← ring.prime.Modulus.first modulus
    let i1 ← 4#usize * group
    let i2 ← i1 + l
    let i3 ← i2 / count
    let prime ← i + i3
    let i4 ← 4#usize * group
    let i5 ← i4 + l
    let e ← i5 % count
    let i6 ← e / columns
    let i7 ← first + i6
    let i8 ← e % columns
    let s ← crs.stream «name» seed i7 i8 prime
    let streams1 ← alloc.vec.Vec.push streams s
    let i9 ← ring.prime.Modulus.end modulus
    let prime1 ← if prime < i9
                 then ok prime
                 else ok 4#usize
    let a ← Array.update primes l prime1
    ok (cont (iter1, streams1, a))

/-- [moulin_mpc::crs::expand]: loop 1:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.expand_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (modulus : ring.prime.Modulus)
  («name» : Str) (seed : Option (Array Std.U8 64#usize)) (first : Std.Usize)
  (columns : Std.Usize) (count : Std.Usize) (group : Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream)
  (primes : Array Std.Usize 4#usize) :
  Result ((alloc.vec.Vec moulin_core.hash.Stream) × (Array Std.Usize 4#usize))
  := do
  loop
    (fun (iter1, streams1, primes1) => crs.expand_loop0_loop0.body modulus
      «name» seed first columns count group iter1 streams1 primes1)
    (iter, streams, primes)

/-- [moulin_mpc::crs::expand]: loop body 2:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.expand_loop0_loop1.body
  (degree : Std.Usize) (count : Std.Usize) (group : Std.Usize)
  (primes : Array Std.Usize 4#usize) (values : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize primes l
    if i < 4#usize
    then
      let i1 ← 4#usize * group
      let i2 ← i1 + l
      let i3 ← i2 % count
      let «at» ← degree * i3
      let i4 ← Array.index_usize primes l
      let (s, row_mut_back) ← ring.residues.Residues.row_mut out i4
      let i5 ← «at» + degree
      let (s1, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) s
          { start := «at», «end» := i5 }
      let i6 ← degree * l
      let i7 ← l + 1#usize
      let i8 ← degree * i7
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) values { start := i6, «end» := i8 }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
      let s4 := index_mut_back s3
      let out1 := row_mut_back s4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_mpc::crs::expand]: loop 2:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.expand_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (count : Std.Usize) (out : ring.residues.Residues) (group : Std.Usize)
  (primes : Array Std.Usize 4#usize) (values : alloc.vec.Vec Std.U64) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => crs.expand_loop0_loop1.body degree count group primes
      values iter1 out1)
    (iter, out)

/-- [moulin_mpc::crs::expand]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.expand_loop0.body
  (modulus : ring.prime.Modulus) (degree : Std.Usize) («name» : Str)
  (seed : Option (Array Std.U8 64#usize)) (first : Std.Usize)
  (columns : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some group =>
    let primes := Array.repeat 4#usize 0#usize
    let i ← 4#usize * degree
    let values ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let (streams, primes1) ←
      crs.expand_loop0_loop0 { start := 0#usize, «end» := 4#usize } modulus
        «name» seed first columns count group (alloc.vec.Vec.new
        moulin_core.hash.Stream) primes
    let f ← moulin_core.hash.Four.of streams
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
    let s1 ← crs.fill f primes1 s
    let values1 := deref_mut_back s1
    let out1 ←
      crs.expand_loop0_loop1 { start := 0#usize, «end» := 4#usize } degree
        count out group primes1 values1
    ok (cont (iter1, out1))

/-- [moulin_mpc::crs::expand]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (modulus : ring.prime.Modulus)
  (degree : Std.Usize) («name» : Str) (seed : Option (Array Std.U8 64#usize))
  (first : Std.Usize) (columns : Std.Usize) (count : Std.Usize)
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => crs.expand_loop0.body modulus degree «name» seed
      first columns count iter1 out1)
    (iter, out)

/-- [moulin_mpc::crs::expand]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.expand
  (modulus : ring.prime.Modulus) (degree : Std.Usize) («name» : Str)
  (seed : Option (Array Std.U8 64#usize)) (first : Std.Usize)
  (rows : Std.Usize) (columns : Std.Usize) :
  Result ring.residues.Residues
  := do
  let count ← rows * columns
  let i ← degree * rows
  let i1 ← i * columns
  let out ← ring.residues.Residues.zero modulus i1
  let i2 ← ring.prime.Modulus.count modulus
  let i3 ← count * i2
  let i4 ← i3 + 3#usize
  let i5 ← i4 / 4#usize
  crs.expand_loop0 { start := 0#usize, «end» := i5 } modulus degree «name» seed
    first columns count out

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::new]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.new : Result crs.Crs := do
  let r ←
    crs.expand ring.prime.Modulus.Q2 ring.N (Rust.toStr "ka") none 0#usize 1#usize
      1#usize
  let r1 ←
    crs.expand ring.prime.Modulus.Q3 ring.N (Rust.toStr "ca") none 0#usize 1#usize
      1#usize
  let r2 ←
    crs.expand ring.prime.Modulus.Q3 ring.N (Rust.toStr "cb") none 0#usize 1#usize
      1#usize
  let r3 ←
    crs.expand ring.prime.Modulus.Q1 ring.N (Rust.toStr "cm") none 0#usize 1#usize
      1#usize
  let r4 ←
    crs.expand ring.prime.Modulus.Q3 ring.ESCROW (Rust.toStr "ae") none 0#usize
      engine.params.RANK engine.params.RANK
  ok
    {
      a := (alloc.vec.Vec.new ring.residues.Residues),
      ka := r,
      ca := r1,
      cb := r2,
      cm := r3,
      ae := r4,
      keys := (alloc.vec.Vec.new crs.Keys)
    }

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::find]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.Crs.find_loop.body
  (v : alloc.vec.Vec crs.Keys) (seed : Option (Array Std.U8 64#usize))
  (number : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice crs.Keys) v k
    if k1.number = number
    then
      let k2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice crs.Keys) v
          k
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          k2.seed seed
      if b
      then ok (cont (iter1, k))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::find]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.Crs.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec crs.Keys)
  (seed : Option (Array Std.U8 64#usize)) (number : Std.U16)
  (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => crs.Crs.find_loop.body v seed number iter1 found1)
    (iter, found)

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::find]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.find
  (self : crs.Crs) (seed : Option (Array Std.U8 64#usize)) (number : Std.U16) :
  Result Std.Usize
  := do
  let found := alloc.vec.Vec.len self.keys
  let i := alloc.vec.Vec.len self.keys
  crs.Crs.find_loop { start := 0#usize, «end» := i } self.keys seed number
    found

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_keys]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.expand_keys
  (self : crs.Crs) (seed : Option (Array Std.U8 64#usize)) (number : Std.U16) :
  Result crs.Crs
  := do
  let i ← crs.Crs.find self seed number
  let i1 := alloc.vec.Vec.len self.keys
  if i = i1
  then
    let i2 ← lift (UScalar.cast .Usize number)
    let i3 ← i2 - 1#usize
    let i4 ← engine.params.ESCROWED
    let i5 ← i4 * i3
    let i6 ← engine.params.ESCROWED
    let escrow ←
      crs.expand ring.prime.Modulus.Q3 ring.ESCROW (Rust.toStr "w") seed i5 i6
        engine.params.RANK
    let v ← alloc.vec.Vec.push self.keys ({ seed, number, escrow } : crs.Keys)
    ok { self with keys := v }
  else ok self

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_ciphertexts]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.Crs.expand_ciphertexts_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let r ←
      crs.expand ring.prime.Modulus.Q1 ring.N (Rust.toStr "ct") none k 1#usize
        1#usize
    let v1 ← alloc.vec.Vec.push v r
    ok (cont (iter1, v1))

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_ciphertexts]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.Crs.expand_ciphertexts_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, v1) => crs.Crs.expand_ciphertexts_loop.body iter1 v1)
    (iter, v)

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_ciphertexts]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.expand_ciphertexts
  (self : crs.Crs) (layout1 : layout.Layout) : Result crs.Crs := do
  let i := alloc.vec.Vec.len self.a
  let i1 ← layout.Layout.impl.ciphertexts layout1
  let v ← crs.Crs.expand_ciphertexts_loop { start := i, «end» := i1 } self.a
  ok { self with a := v }

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_for]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.Crs.expand_for_loop.body
  (seed : Option (Array Std.U8 64#usize)) (signers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : crs.Crs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × crs.Crs) crs.Crs)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let i2 ← lift (UScalar.cast .U16 i1)
    let self1 ← crs.Crs.expand_keys self seed i2
    ok (cont (iter1, self1))

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_for]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.Crs.expand_for_loop
  (iter : core.ops.range.Range Std.Usize) (self : crs.Crs)
  (seed : Option (Array Std.U8 64#usize)) (signers : Slice Std.U8) :
  Result crs.Crs
  := do
  loop
    (fun (iter1, self1) => crs.Crs.expand_for_loop.body seed signers iter1
      self1)
    (iter, self)

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::expand_for]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.expand_for
  (self : crs.Crs) (seed : Option (Array Std.U8 64#usize))
  (signers : Slice Std.U8) (layout1 : layout.Layout) :
  Result crs.Crs
  := do
  let self1 ← crs.Crs.expand_ciphertexts self layout1
  let i := Slice.len signers
  crs.Crs.expand_for_loop { start := 0#usize, «end» := i } self1 seed signers

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::forget_parties]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.forget_parties (self : crs.Crs) : Result crs.Crs := do
  ok { self with keys := (alloc.vec.Vec.new crs.Keys) }

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::holds]: loop body 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.crs.Crs.holds_loop.body
  (v : alloc.vec.Vec ring.residues.Residues) (r : ring.residues.Residues)
  (r1 : ring.residues.Residues) (r2 : ring.residues.Residues)
  (r3 : ring.residues.Residues) (r4 : ring.residues.Residues)
  (v1 : alloc.vec.Vec crs.Keys) (seed : Option (Array Std.U8 64#usize))
  (signers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ←
      crs.Crs.find
        { a := v, ka := r, ca := r1, cb := r2, cm := r3, ae := r4, keys := v1 }
        seed i2
    let i4 := alloc.vec.Vec.len v1
    ok (cont (iter1, holds && (i3 < i4)))

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::holds]: loop 0:
    Source: 'moulin/mpc/src/crs.rs' -/
@[rust_loop]
def _root_.moulin_mpc.crs.Crs.holds_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (r : ring.residues.Residues)
  (r1 : ring.residues.Residues) (r2 : ring.residues.Residues)
  (r3 : ring.residues.Residues) (r4 : ring.residues.Residues)
  (v1 : alloc.vec.Vec crs.Keys) (seed : Option (Array Std.U8 64#usize))
  (signers : Slice Std.U8) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => crs.Crs.holds_loop.body v r r1 r2 r3 r4 v1 seed
      signers iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::holds]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.holds
  (self : crs.Crs) (seed : Option (Array Std.U8 64#usize))
  (signers : Slice Std.U8) (layout1 : layout.Layout) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.a
  let i1 ← layout.Layout.impl.ciphertexts layout1
  let i2 := Slice.len signers
  crs.Crs.holds_loop { start := 0#usize, «end» := i2 } self.a self.ka 
    self.ca self.cb self.cm self.ae self.keys seed signers (i >= i1)

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::a]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.impl.a
  (self : crs.Crs) (k : Std.Usize) : Result ring.residues.Residues := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    ring.residues.Residues) self.a k

/-- [moulin_mpc::crs::{moulin_mpc::crs::Crs}::escrow]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.escrow
  (self : crs.Crs) (seed : Option (Array Std.U8 64#usize)) (index : Std.U8) :
  Result ring.residues.Residues
  := do
  let i ← lift (UScalar.cast .U16 index)
  let i1 ← crs.Crs.find self seed i
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice crs.Keys)
      self.keys i1
  ok k.escrow

/-- [moulin_mpc::crs::{impl core::default::Default for moulin_mpc::crs::Crs}::default]:
    Source: 'moulin/mpc/src/crs.rs' -/
def _root_.moulin_mpc.crs.Crs.Insts.CoreDefaultDefault.default : Result crs.Crs := do
  crs.Crs.new

/-- Trait implementation: [moulin_mpc::crs::{impl core::default::Default for moulin_mpc::crs::Crs}]
    Source: 'moulin/mpc/src/crs.rs' -/
@[reducible]
def _root_.moulin_mpc.crs.Crs.Insts.CoreDefaultDefault : core.default.Default crs.Crs := {
  default := crs.Crs.Insts.CoreDefaultDefault.default
}

end moulin_mpc
