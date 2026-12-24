-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::forms::scale_k]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.scale_k_loop.body
  (a : k.K) (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let k1 ← Slice.index_usize x i
    let k2 ← k.K.times k1 a
    let s ← Slice.update x i k2
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::scale_k]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.scale_k_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) (a : k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.scale_k_loop.body a iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::scale_k]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.scale_k
  (x : Slice k.K) (a : k.K) : Result (Slice k.K) := do
  let i := Slice.len x
  firm.account.forms.scale_k_loop { start := 0#usize, «end» := i } x a

/-- [seed_engine::firm::account::forms::scale_f]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.scale_f_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.F)) (Slice
    fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← fq.F.scale f a
    let s ← Slice.update x i f1
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::scale_f]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.scale_f_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (a : Std.U32) :
  Result (Slice fq.F)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.scale_f_loop.body a iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::scale_f]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.scale_f
  (x : Slice fq.F) (a : Std.U32) : Result (Slice fq.F) := do
  let i := Slice.len x
  firm.account.forms.scale_f_loop { start := 0#usize, «end» := i } x a

/-- [seed_engine::firm::account::forms::scale_p]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.scale_p_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fp.P)) (Slice
    fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let p ← Slice.index_usize x i
    let p1 ← fp.P.scale p a
    let s ← Slice.update x i p1
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::scale_p]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.scale_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) (a : Std.U32) :
  Result (Slice fp.P)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.scale_p_loop.body a iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::scale_p]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.scale_p
  (x : Slice fp.P) (a : Std.U32) : Result (Slice fp.P) := do
  let i := Slice.len x
  firm.account.forms.scale_p_loop { start := 0#usize, «end» := i } x a

/-- [seed_engine::firm::account::forms::scale_l]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.scale_l_loop.body
  (w : lam.Lam) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let l ← Slice.index_usize x i
    let l1 ← lam.Lam.times l w n
    let s ← Slice.update x i l1
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::scale_l]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.scale_l_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam) (w : lam.Lam)
  (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.scale_l_loop.body w n iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::scale_l]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.scale_l
  (x : Slice lam.Lam) (w : lam.Lam) (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  let i := Slice.len x
  firm.account.forms.scale_l_loop { start := 0#usize, «end» := i } x w n

/-- [seed_engine::firm::account::forms::scaled]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.scaled
  (terms1 : keys.Terms) (x : store.Data) (a : Std.U32) :
  Result store.Data
  := do
  let out ← firm.mirror.copy x
  match out with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok out
  | store.Data.Residues _ => ok out
  | store.Data.K x1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
    let s1 ← keys.Terms.small terms1
    let i ← lift (UScalar.cast .U8 a)
    let k1 ← k.K.embed s1 i
    let s2 ← firm.account.forms.scale_k s k1
    let x2 := deref_mut_back s2
    ok (store.Data.K x2)
  | store.Data.F x1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
    let s1 ← firm.account.forms.scale_f s a
    let x2 := deref_mut_back s1
    ok (store.Data.F x2)
  | store.Data.Wide _ => ok out
  | store.Data.L _ => ok out
  | store.Data.Six _ => ok out
  | store.Data.P x1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
    let s1 ← firm.account.forms.scale_p s a
    let x2 := deref_mut_back s1
    ok (store.Data.P x2)
  | store.Data.Large _ => ok out

/-- [seed_engine::firm::account::forms::weighed]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.weighed
  (terms1 : keys.Terms) (ring : program.Ring) (x : store.Data)
  (panel : Std.U32) (j : Std.Usize) :
  Result store.Data
  := do
  match ring with
  | program.Ring.Bit =>
    let c ← program.firm.class program.Ring.Bit
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Residue =>
    let c ← program.firm.class program.Ring.Residue
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.K =>
    let c ← program.firm.class program.Ring.K
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.F =>
    let c ← program.firm.class program.Ring.F
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Z _ =>
    let c ← program.firm.class ring
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.L n =>
    match x with
    | store.Data.None =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.Words _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.Residues _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.K _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.F _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.Wide _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.L x1 =>
      let e ← keys.Terms.small terms1
      let out ← alloc.vec.CloneVec.clone lam.Lam.Insts.CoreCloneClone x1
      let v ← lam.Lam.powers e n
      let s := alloc.vec.Vec.deref v
      let i ← keys.Terms.slot terms1 0#usize
      let a ← gr.lagrange e panel j i
      let w ← lam.Lam.embed s a n
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s2 ← firm.account.forms.scale_l s1 w n
      let out1 := deref_mut_back s2
      ok (store.Data.L out1)
    | store.Data.Six _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.P _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
    | store.Data.Large _ =>
      let c ← program.firm.class ring
      let i ← bundle.firm.weight terms1 c panel j 0#usize
      firm.account.forms.scaled terms1 x i
  | program.Ring.P =>
    let c ← program.firm.class program.Ring.P
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Six =>
    let c ← program.firm.class program.Ring.Six
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Short =>
    let c ← program.firm.class program.Ring.Short
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.P26 =>
    let c ← program.firm.class program.Ring.P26
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Large =>
    let c ← program.firm.class program.Ring.Large
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i
  | program.Ring.Large6 =>
    let c ← program.firm.class program.Ring.Large6
    let i ← bundle.firm.weight terms1 c panel j 0#usize
    firm.account.forms.scaled terms1 x i

/-- [seed_engine::firm::account::forms::len]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.len (x : store.Data) : Result Std.Usize := do
  let s ← store.Data.k x
  let i := Slice.len s
  let s1 ← store.Data.f x
  let i1 := Slice.len s1
  let i2 ← i + i1
  let s2 ← store.Data.p x
  let i3 := Slice.len s2
  let i4 ← i2 + i3
  let s3 ← store.Data.l x
  let i5 := Slice.len s3
  let i6 ← i4 + i5
  let s4 ← store.Data.large x
  let i7 := Slice.len s4
  i6 + i7

/-- [seed_engine::firm::account::forms::width]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.width (ring : program.Ring) : Result Std.Usize := do
  match ring with
  | program.Ring.Bit => ok 0#usize
  | program.Ring.Residue => ok 0#usize
  | program.Ring.K => ok 0#usize
  | program.Ring.F => ok 0#usize
  | program.Ring.Z n => ok n
  | program.Ring.L n => ok n
  | program.Ring.P => ok 0#usize
  | program.Ring.Six => ok 0#usize
  | program.Ring.Short => ok 0#usize
  | program.Ring.P26 => ok 0#usize
  | program.Ring.Large => ok 0#usize
  | program.Ring.Large6 => ok 0#usize

/-- [seed_engine::firm::account::forms::mark]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.mark (ring : program.Ring) : Result Std.U8 := do
  let c ← program.firm.class ring
  let i := read_discriminant c
  let i1 ← lift (IScalar.hcast .U8 i)
  let i2 ← firm.account.forms.width ring
  let i3 ← i2 % 32#usize
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← 8#u8 * i4
  i1 + i5

/-- [seed_engine::firm::account::forms::x_zero]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.x_zero (x : store.Data) : Result store.Data := do
  match x with
  | store.Data.None =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | store.Data.Words _ =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | store.Data.Residues _ =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | store.Data.K _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k.K.ZERO ] : Array k.K
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.K ret)
  | store.Data.F _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ fq.F.ZERO ] : Array fq.F
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.F ret)
  | store.Data.Wide _ =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | store.Data.L _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ lam.Lam.ZERO ] : Array
        lam.Lam 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.L ret)
  | store.Data.Six _ =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | store.Data.P _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ fp.P.ZERO ] : Array fp.P
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.P ret)
  | store.Data.Large _ =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)

/-- [seed_engine::firm::account::forms::put_wide]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.put_wide
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U64) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let low ← alloc.slice.Slice.to_vec core.clone.CloneU64 x
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut low)
  let s1 ← lifts.cut s bits
  let low1 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref low1
  let out1 ← wire.put_wide out s2 bits
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) low1
  ok out1

/-- [seed_engine::firm::account::forms::put_l]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.put_l_loop.body
  (x : Slice lam.Lam) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let low ← Slice.index_usize x i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut low)
    let s1 ← lifts.cut s bits
    let a := to_slice_mut_back s1
    let s2 ← lift (Array.to_slice a)
    let out1 ← wire.put_wide out s2 bits
    let _ ←
      zeroize.Zeroize.Blanket.zeroize lam.Lam.Insts.ZeroizeDefaultIsZeroes a
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::forms::put_l]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.put_l_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice lam.Lam) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.forms.put_l_loop.body x bits iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::forms::put_l]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.put_l
  (out : alloc.vec.Vec Std.U8) (x : Slice lam.Lam) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.account.forms.put_l_loop { start := 0#usize, «end» := i } out x bits

/-- [seed_engine::firm::account::forms::put_large]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.put_large
  (out : alloc.vec.Vec Std.U8) (x : Slice large.Six) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  let i1 ← 6#usize * i
  let values := alloc.vec.Vec.with_capacity Std.U64 i1
  let values1 ← firm.fit.flat_large values x
  let s := alloc.vec.Vec.deref values1
  let out1 ← wire.put_wide out s 49#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) values1
  ok out1

/-- [seed_engine::firm::account::forms::put_p]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.put_p
  (out : alloc.vec.Vec Std.U8) (x : Slice fp.P) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  let i1 ← fp.DEGREE * i
  let values := alloc.vec.Vec.with_capacity Std.U32 i1
  let values1 ← firm.fit.flat_p values x
  let s := alloc.vec.Vec.deref values1
  let out1 ← wire.put_values out s 10#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values1
  ok out1

/-- [seed_engine::firm::account::forms::put]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.put
  (out : alloc.vec.Vec Std.U8) (ring : program.Ring) (x : store.Data) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match x with
  | store.Data.None =>
    let s ← store.Data.residues store.Data.None
    wire.put_values out s 10#usize
  | store.Data.Words _ =>
    let s ← store.Data.residues x
    wire.put_values out s 10#usize
  | store.Data.Residues _ =>
    let s ← store.Data.residues x
    wire.put_values out s 10#usize
  | store.Data.K x1 => let s := alloc.vec.Vec.deref x1
                       firm.tally.put_k out s
  | store.Data.F x1 => let s := alloc.vec.Vec.deref x1
                       firm.tally.put_f out s
  | store.Data.Wide x1 =>
    let s := alloc.vec.Vec.deref x1
    let i ← firm.account.forms.width ring
    firm.account.forms.put_wide out s i
  | store.Data.L x1 =>
    let s := alloc.vec.Vec.deref x1
    let i ← firm.account.forms.width ring
    firm.account.forms.put_l out s i
  | store.Data.Six _ =>
    let s ← store.Data.residues x
    wire.put_values out s 10#usize
  | store.Data.P x1 =>
    let s := alloc.vec.Vec.deref x1
    firm.account.forms.put_p out s
  | store.Data.Large x1 =>
    let s := alloc.vec.Vec.deref x1
    firm.account.forms.put_large out s

/-- [seed_engine::firm::account::forms::cut]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.cut
  (x : store.Data) («from» : Std.Usize) (count : Std.Usize) :
  Result store.Data
  := do
  match x with
  | store.Data.None =>
    let s ← store.Data.residues store.Data.None
    let i ← «from» + count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (store.Data.Residues v)
  | store.Data.Words _ =>
    let s ← store.Data.residues x
    let i ← «from» + count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (store.Data.Residues v)
  | store.Data.Residues _ =>
    let s ← store.Data.residues x
    let i ← «from» + count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (store.Data.Residues v)
  | store.Data.K x1 =>
    let i ← «from» + count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice k.K) x1
        { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec k.K.Insts.CoreCloneClone s
    ok (store.Data.K v)
  | store.Data.F x1 =>
    let i ← «from» + count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice fq.F) x1
        { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec fq.F.Insts.CoreCloneClone s
    ok (store.Data.F v)
  | store.Data.Wide _ =>
    let s ← store.Data.residues x
    let i ← «from» + count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (store.Data.Residues v)
  | store.Data.L x1 =>
    let i ← «from» + count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice lam.Lam)
        x1 { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec lam.Lam.Insts.CoreCloneClone s
    ok (store.Data.L v)
  | store.Data.Six _ =>
    let s ← store.Data.residues x
    let i ← «from» + count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (store.Data.Residues v)
  | store.Data.P x1 =>
    let i ← «from» + count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice fp.P) x1
        { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec fp.P.Insts.CoreCloneClone s
    ok (store.Data.P v)
  | store.Data.Large x1 =>
    let i ← «from» + count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        large.Six) x1 { start := «from», «end» := i }
    let v ← alloc.slice.Slice.to_vec large.Six.Insts.CoreCloneClone s
    ok (store.Data.Large v)

/-- [seed_engine::firm::account::forms::minus_wide]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_wide_loop.body
  (b : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_wide]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_wide_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (b : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_wide_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_wide]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_wide
  (x : Slice Std.U64) (b : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  firm.account.forms.minus_wide_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus_l]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_l_loop.body
  (b : Slice lam.Lam) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let l ← Slice.index_usize x i
    let l1 ← Slice.index_usize b i
    let l2 ← lam.Lam.minus l l1 bits
    let s ← Slice.update x i l2
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_l]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_l_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam)
  (b : Slice lam.Lam) (bits : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_l_loop.body b bits iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_l]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_l
  (x : Slice lam.Lam) (b : Slice lam.Lam) (bits : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  let i := Slice.len x
  firm.account.forms.minus_l_loop { start := 0#usize, «end» := i } x b bits

/-- [seed_engine::firm::account::forms::minus_large]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_large_loop.body
  (b : Slice large.Six) (iter : core.ops.range.Range Std.Usize)
  (x : Slice large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice large.Six))
    (Slice large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let s ← Slice.index_usize x i
    let s1 ← Slice.index_usize b i
    let s2 ← large.Six.minus s s1
    let s3 ← Slice.update x i s2
    ok (cont (iter1, s3))

/-- [seed_engine::firm::account::forms::minus_large]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_large_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice large.Six)
  (b : Slice large.Six) :
  Result (Slice large.Six)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_large_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_large]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_large
  (x : Slice large.Six) (b : Slice large.Six) : Result (Slice large.Six) := do
  let i := Slice.len x
  firm.account.forms.minus_large_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus_k]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_k_loop.body
  (b : Slice k.K) (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let k1 ← Slice.index_usize x i
    let k2 ← Slice.index_usize b i
    let k3 ← k.K.plus k1 k2
    let s ← Slice.update x i k3
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_k]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_k_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) (b : Slice k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_k_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_k]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_k
  (x : Slice k.K) (b : Slice k.K) : Result (Slice k.K) := do
  let i := Slice.len x
  firm.account.forms.minus_k_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus_f]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_f_loop.body
  (b : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.F)) (Slice
    fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize b i
    let f2 ← fq.F.minus f f1
    let s ← Slice.update x i f2
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_f]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_f_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (b : Slice fq.F) :
  Result (Slice fq.F)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_f_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_f]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_f
  (x : Slice fq.F) (b : Slice fq.F) : Result (Slice fq.F) := do
  let i := Slice.len x
  firm.account.forms.minus_f_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus_p]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_p_loop.body
  (b : Slice fp.P) (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fp.P)) (Slice
    fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let p ← Slice.index_usize x i
    let p1 ← Slice.index_usize b i
    let p2 ← fp.P.minus p p1
    let s ← Slice.update x i p2
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_p]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) (b : Slice fp.P) :
  Result (Slice fp.P)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_p_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_p]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_p
  (x : Slice fp.P) (b : Slice fp.P) : Result (Slice fp.P) := do
  let i := Slice.len x
  firm.account.forms.minus_p_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus_short]: loop body 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.forms.minus_short_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize b i
    let i3 ← fp.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::forms::minus_short]: loop 0:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.forms.minus_short_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => firm.account.forms.minus_short_loop.body b iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::forms::minus_short]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus_short
  (x : Slice Std.U32) (b : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len x
  firm.account.forms.minus_short_loop { start := 0#usize, «end» := i } x b

/-- [seed_engine::firm::account::forms::minus]:
    Source: 'seed-engine/src/firm/account/forms.rs' -/
def _root_.seed_engine.firm.account.forms.minus
  (ring : program.Ring) (a : store.Data) (b : store.Data) :
  Result store.Data
  := do
  let out ← firm.mirror.copy a
  match out with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok out
  | store.Data.Residues x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.residues b
    let s2 ← firm.account.forms.minus_short s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Residues x1)
  | store.Data.K x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.k b
    let s2 ← firm.account.forms.minus_k s s1
    let x1 := deref_mut_back s2
    ok (store.Data.K x1)
  | store.Data.F x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.f b
    let s2 ← firm.account.forms.minus_f s s1
    let x1 := deref_mut_back s2
    ok (store.Data.F x1)
  | store.Data.Wide x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.wide b
    let s2 ← firm.account.forms.minus_wide s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Wide x1)
  | store.Data.L x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.l b
    let i ← firm.account.forms.width ring
    let s2 ← firm.account.forms.minus_l s s1 i
    let x1 := deref_mut_back s2
    ok (store.Data.L x1)
  | store.Data.Six _ => ok out
  | store.Data.P x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.p b
    let s2 ← firm.account.forms.minus_p s s1
    let x1 := deref_mut_back s2
    ok (store.Data.P x1)
  | store.Data.Large x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.large b
    let s2 ← firm.account.forms.minus_large s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Large x1)

end seed_engine
