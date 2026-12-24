-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
import Rust.GlazeSamples.Funs.Hash
import Rust.GlazeSamples.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.gauss.scan.Scan.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2176#usize)) (Array Std.U64 2176#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some «at» =>
    let a ← Array.update below «at» core.num.U64.MAX
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.gauss.scan.Scan.new_loop
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (Array Std.U64 2176#usize)
  := do
  loop
    (fun (iter1, below1) => gauss.scan.Scan.new_loop.body iter1 below1)
    (iter, below)

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::new]:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
def _root_.glaze_lasting_samples.gauss.scan.Scan.new (streams : hash.Four) : Result gauss.scan.Scan := do
  let _ ← moulin_core.gauss.scan.wide
  let below := Array.repeat 2176#usize 0#u64
  let i ← moulin_core.gauss.scan.PLACES
  let i1 ← 16#usize * i
  let i2 ← moulin_core.gauss.scan.BELOW
  let below1 ← gauss.scan.Scan.new_loop { start := i1, «end» := i2 } below
  let a := Array.repeat 512#usize 0#u64
  let s ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 512#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 2176#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) below1
  ok { streams, room := { bits := s, below := s1 }, «at» := 64#usize }

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::scan]:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
def _root_.glaze_lasting_samples.gauss.scan.Scan.scan
  (self : gauss.scan.Scan) : Result gauss.scan.Scan := do
  let (a, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.bits
  let (a1, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.below
  let (a2, a3) ← moulin_core.gauss.scan.digits a a1
  let t ← moulin_core.gauss.scan.wide
  let s := deref_mut_back1 a3
  let a4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s
  let size ← moulin_core.gauss.scan.sizes t a4
  let s1 := deref_mut_back a2
  let (a5, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s1
  let a6 ← moulin_core.gauss.scan.values a5 size
  let s2 := deref_mut_back2 a6
  ok { self with room := { bits := s2, below := s }, «at» := 0#usize }

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::refill]:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
def _root_.glaze_lasting_samples.gauss.scan.Scan.refill
  (self : gauss.scan.Scan) : Result gauss.scan.Scan := do
  let (a, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.bits
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a ()
  let (f, s1) ← hash.Four.words self.streams s
  let a1 := index_mut_back s1
  let s2 := deref_mut_back a1
  gauss.scan.Scan.scan
    { self with streams := f, room := { self.room with bits := s2 } }

/-- [glaze_lasting_samples::gauss::scan::{glaze_lasting_samples::gauss::scan::Scan}::next]:
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
def _root_.glaze_lasting_samples.gauss.scan.Scan.next
  (self : gauss.scan.Scan) :
  Result ((Array Std.U64 4#usize) × gauss.scan.Scan)
  := do
  let self1 ←
    if self.at = 64#usize
    then gauss.scan.Scan.refill self
    else ok self
  let bits ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self1.room.bits
  let i ← self1.at % 16#usize
  let «at» ← 4#usize * i
  let i1 ← self1.at / 16#usize
  let i2 ← i1 % 4#usize
  let field1 ← i2 * 16#usize
  let i3 ← Array.index_usize bits «at»
  let i4 ← i3 >>> field1
  let i5 ← lift (i4 &&& 511#u64)
  let i6 ← «at» + 1#usize
  let i7 ← Array.index_usize bits i6
  let i8 ← i7 >>> field1
  let i9 ← lift (i8 &&& 511#u64)
  let i10 ← «at» + 2#usize
  let i11 ← Array.index_usize bits i10
  let i12 ← i11 >>> field1
  let i13 ← lift (i12 &&& 511#u64)
  let i14 ← «at» + 3#usize
  let i15 ← Array.index_usize bits i14
  let i16 ← i15 >>> field1
  let i17 ← lift (i16 &&& 511#u64)
  let i18 ← self1.at + 1#usize
  ok (Array.make 4#usize [ i5, i9, i13, i17 ], { self1 with «at» := i18 })

end glaze_lasting_samples
