-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeys.Types
import Rust.VarveKeys.Ext
import Rust.VarveKeys.Funs.Ring
import Rust.VarveKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

variable [X : Ext]

/-- [varve_keys::secret::DIGITS]
    Source: 'varve-keys/src/secret.rs' -/
@[global_simps, irreducible] def _root_.varve_keys.secret.DIGITS : Std.Usize := 44#usize

/-- [varve_keys::secret::SQUARES]
    Source: 'varve-keys/src/secret.rs' -/
@[global_simps, irreducible]
def _root_.varve_keys.secret.SQUARES : Result Std.Usize := do
  let i ← 8#usize * ring.VECTOR
  i + 32#usize

/-- [varve_keys::secret::pack]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.pack_loop.body
  (s : Slice Std.U16) (powers : Array Std.U16 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 5#usize
    let old ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) out
        i1
    let i2 ← i % 5#usize
    let i3 ← Array.index_usize powers i2
    let i4 ← Slice.index_usize s i
    let i5 ← varve.field.add i4 2#u16
    let i6 ← varve.field.mul i3 i5
    let i7 ← varve.field.add old i6
    let i8 ← i / 5#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        out i8
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [varve_keys::secret::pack]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.pack_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U16)
  (out : alloc.vec.Vec Std.U16) (powers : Array Std.U16 5#usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => secret.pack_loop.body s powers iter1 out1)
    (iter, out)

/-- [varve_keys::secret::pack]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.pack (s : Slice Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let out ← alloc.vec.from_elem core.clone.CloneU16 0#u16 varve.setup.TAIL
  secret.pack_loop { start := 0#usize, «end» := ring.VECTOR } s out
    (Array.make 5#usize [ 1#u16, 5#u16, 25#u16, 125#u16, 625#u16 ])

/-- [varve_keys::secret::times_p_plus]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.times_p_plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 32#usize)
  (carry : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × Std.U32) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← Array.index_usize x b
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 * varve.field.P
    let sum ← i2 + carry
    let i3 ← lift (UScalar.cast .U8 sum)
    let a ← Array.update x b i3
    let carry1 ← sum >>> 8#i32
    ok (cont (iter1, a, carry1))

/-- [varve_keys::secret::times_p_plus]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.times_p_plus_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U8 32#usize)
  (carry : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, x1, carry1) => secret.times_p_plus_loop.body iter1 x1 carry1)
    (iter, x, carry)

/-- [varve_keys::secret::times_p_plus]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.times_p_plus
  (x : Array Std.U8 32#usize) (digit : Std.U16) :
  Result (Array Std.U8 32#usize)
  := do
  let carry ← lift (UScalar.cast .U32 digit)
  secret.times_p_plus_loop { start := 0#usize, «end» := 32#usize } x carry

/-- [varve_keys::secret::matrix_seed]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.matrix_seed_loop.body
  (digits : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len digits
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let i3 ← Slice.index_usize digits i2
    let out1 ← secret.times_p_plus out i3
    ok (cont (iter1, out1))

/-- [varve_keys::secret::matrix_seed]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.matrix_seed_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.U16)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => secret.matrix_seed_loop.body digits iter1 out1)
    (iter, out)

/-- [varve_keys::secret::matrix_seed]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.matrix_seed
  (digits : Slice Std.U16) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  let i := Slice.len digits
  secret.matrix_seed_loop { start := 0#usize, «end» := i } digits out

/-- [varve_keys::secret::HALF]
    Source: 'varve-keys/src/secret.rs' -/
@[global_simps, irreducible] def _root_.varve_keys.secret.HALF : Std.U16 := 1665#u16

/-- [varve_keys::secret::add_signs]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.add_signs_loop.body
  (a : Slice Std.U16) (squares : Slice Std.U16) (inverse_roots : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
  (used : Std.Usize) (roots : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16) ×
    Std.Usize × Bool) ((Slice Std.U16) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, used, roots))
  | some i =>
    let i1 ← Slice.index_usize squares i
    let i2 ← lift (UScalar.cast .Usize i1)
    let «by» ← Slice.index_usize inverse_roots i2
    let (iter2, roots1) ←
      if roots
      then
        do
        let i3 ← Slice.index_usize squares i
        let b ← if i3 = 0#u16
                then ok true
                else ok («by» != 0#u16)
        ok (iter1, b)
      else ok (iter1, false)
    if «by» != 0#u16
    then
      let i3 ← 8#usize * ring.VECTOR
      if used < i3
      then
        let i4 ← used / 4#usize
        let old ← Slice.index_usize out i4
        let i5 ← Slice.index_usize a i
        let i6 ← varve.field.mul i5 «by»
        let i7 ← varve.field.mul i6 secret.HALF
        let i8 ← varve.field.add old i7
        let i9 ← used / 4#usize
        let s ← Slice.update out i9 i8
        let used1 ← used + 1#usize
        ok (cont (iter2, s, used1, roots1))
      else ok (cont (iter2, out, used, roots1))
    else ok (cont (iter2, out, used, roots1))

/-- [varve_keys::secret::add_signs]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.add_signs_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U16)
  (squares : Slice Std.U16) (inverse_roots : Slice Std.U16)
  (out : Slice Std.U16) (used : Std.Usize) (roots : Bool) :
  Result ((Slice Std.U16) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, out1, used1, roots1) => secret.add_signs_loop.body a squares
      inverse_roots iter1 out1 used1 roots1)
    (iter, out, used, roots)

/-- [varve_keys::secret::add_signs]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.add_signs
  (a : Slice Std.U16) (squares : Slice Std.U16) (inverse_roots : Slice Std.U16)
  (out : Slice Std.U16) :
  Result (Bool × (Slice Std.U16))
  := do
  let i ← secret.SQUARES
  let (out1, used, roots) ←
    secret.add_signs_loop { start := 0#usize, «end» := i } a squares
      inverse_roots out 0#usize true
  if roots
  then let i1 ← 8#usize * ring.VECTOR
       ok (decide (used = i1), out1)
  else ok (false, out1)

/-- [varve_keys::secret::secret]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.secret
  (a : Slice Std.U16) (squares : Slice Std.U16) (inverse_roots : Slice Std.U16)
  :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let i ← 2#usize * ring.VECTOR
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (b, s1) ← secret.add_signs a squares inverse_roots s
  if b
  then
    let v2 := deref_mut_back1 s1
    let out1 := deref_mut_back v2
    ok (some out1)
  else ok none

/-- [varve_keys::secret::inverse_roots]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.inverse_roots_loop.body
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← varve.field.inverse y
    let i1 ← varve.field.mul y y
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        out i2
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [varve_keys::secret::inverse_roots]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.inverse_roots_loop
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => secret.inverse_roots_loop.body iter1 out1)
    (iter, out)

/-- [varve_keys::secret::inverse_roots]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.inverse_roots : Result (alloc.vec.Vec Std.U16) := do
  let i ← lift (UScalar.cast .Usize varve.field.P)
  let out ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  secret.inverse_roots_loop { start := 1#u16, «end» := 1665#u16 } out

/-- [varve_keys::secret::short]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.short_loop.body
  (v : Slice Std.U16) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let i1 ← Slice.index_usize v i
      let i2 ← varve.field.add i1 2#u16
      ok (cont (iter1, i2 <= 4#u16))
    else ok (cont (iter1, false))

/-- [varve_keys::secret::short]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.short_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => secret.short_loop.body v iter1 all1)
    (iter, all)

/-- [varve_keys::secret::short]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.short (v : Slice Std.U16) : Result Bool := do
  let i := Slice.len v
  secret.short_loop { start := 0#usize, «end» := i } v true

/-- [varve_keys::secret::unpack]: loop body 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop_body]
def _root_.varve_keys.secret.unpack_loop.body
  (packed : Slice Std.U16) (powers : Array Std.U16 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16)
  (canonical : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Bool) ((alloc.vec.Vec Std.U16) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, canonical))
  | some i =>
    let canonical1 : Bool ←
      if canonical
      then
        do
        let i1 ← i / 5#usize
        let i2 ← Slice.index_usize packed i1
        ok (i2 < 3125#u16)
      else ok false
    let i1 ← i / 5#usize
    let i2 ← Slice.index_usize packed i1
    let i3 ← i % 5#usize
    let i4 ← Array.index_usize powers i3
    let i5 ← i2 / i4
    let i6 ← i5 % 5#u16
    let i7 ← varve.field.sub i6 2#u16
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1, canonical1))

/-- [varve_keys::secret::unpack]: loop 0:
    Source: 'varve-keys/src/secret.rs' -/
@[rust_loop]
def _root_.varve_keys.secret.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U16)
  (out : alloc.vec.Vec Std.U16) (canonical : Bool)
  (powers : Array Std.U16 5#usize) :
  Result ((alloc.vec.Vec Std.U16) × Bool)
  := do
  loop
    (fun (iter1, out1, canonical1) => secret.unpack_loop.body packed powers
      iter1 out1 canonical1)
    (iter, out, canonical)

/-- [varve_keys::secret::unpack]:
    Source: 'varve-keys/src/secret.rs' -/
def _root_.varve_keys.secret.unpack
  (packed : Slice Std.U16) : Result (Option (alloc.vec.Vec Std.U16)) := do
  let i := Slice.len packed
  if i != varve.setup.TAIL
  then ok none
  else
    let i1 ← varve.setup.TAIL - 1#usize
    let i2 ← Slice.index_usize packed i1
    if i2 >= 625#u16
    then ok none
    else
      let out := alloc.vec.Vec.with_capacity Std.U16 ring.VECTOR
      let (out1, canonical) ←
        secret.unpack_loop { start := 0#usize, «end» := ring.VECTOR } packed
          out true
          (Array.make 5#usize [ 1#u16, 5#u16, 25#u16, 125#u16, 625#u16 ])
      if canonical
      then ok (some out1)
      else ok none

end varve_keys
