-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::hash::WORDS]
    Source: 'glaze/lasting-samples/src/hash.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.hash.WORDS : Std.Usize := 17#usize

/-- [glaze_lasting_samples::hash::{glaze_lasting_samples::hash::Four}::words]: loop body 0:
    Source: 'glaze/lasting-samples/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.hash.Four.words_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : hash.Four)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Four × (Slice
    Std.U64)) (hash.Four × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some row =>
    let (s, i) ←
      if self.at = hash.WORDS
      then
        do
        let s1 ← glaze_lasting.lanes.Sponges.next self.sponges
        ok (s1, 0#usize)
      else ok (self.sponges, self.at)
    let i1 ← 4#usize * row
    let i2 ← 4#usize * row
    let i3 ← i2 + 4#usize
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i1, «end» := i3 }
    let a ← Array.index_usize s.state i
    let s2 ← lift (Array.to_slice a)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let i4 ← i + 1#usize
    let out1 := index_mut_back s3
    ok (cont (iter1, { sponges := s, «at» := i4 }, out1))

/-- [glaze_lasting_samples::hash::{glaze_lasting_samples::hash::Four}::words]: loop 0:
    Source: 'glaze/lasting-samples/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.hash.Four.words_loop
  (iter : core.ops.range.Range Std.Usize) (self : hash.Four)
  (out : Slice Std.U64) :
  Result (hash.Four × (Slice Std.U64))
  := do
  loop
    (fun (iter1, self1, out1) => hash.Four.words_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting_samples::hash::{glaze_lasting_samples::hash::Four}::words]:
    Source: 'glaze/lasting-samples/src/hash.rs' -/
def _root_.glaze_lasting_samples.hash.Four.words
  (self : hash.Four) (out : Slice Std.U64) :
  Result (hash.Four × (Slice Std.U64))
  := do
  let i := Slice.len out
  let i1 ← i / 4#usize
  hash.Four.words_loop { start := 0#usize, «end» := i1 } self out

/-- [glaze_lasting_samples::hash::{glaze_lasting_samples::hash::Four}::new]:
    Source: 'glaze/lasting-samples/src/hash.rs' -/
def _root_.glaze_lasting_samples.hash.Four.new
  (label : glaze_lasting.lanes.Prefix) (names : Array Std.U64 4#usize)
  (nodes : Array (Array Std.U64 4#usize) 4#usize) :
  Result hash.Four
  := do
  let sponges ← glaze_lasting.lanes.Sponges.empty 4#usize
  let sponges1 ← glaze_lasting.lanes.Sponges.start sponges label names nodes
  ok { sponges := sponges1, «at» := 0#usize }

end glaze_lasting_samples
