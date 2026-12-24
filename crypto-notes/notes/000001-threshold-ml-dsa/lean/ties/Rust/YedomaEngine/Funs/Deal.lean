-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.CountOnes
import Rust.YedomaEngine.Funs.AllocSrcVecMod
import Rust.YedomaEngine.Funs.Gates
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::deal::read]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.read
  (run : seed_engine.run.Run) (source : seed_engine.program.Wire)
  (values : Bool) :
  Result (Slice Std.U32)
  := do
  if values
  then seed_engine.run.Run.known_residues run source
  else seed_engine.run.Run.residues run source

/-- [yedoma::deal::{yedoma::deal::Lines}::count]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Lines.count (self : deal.Lines) : Result Std.Usize := do
  self.groups * self.each

/-- [yedoma::deal::{yedoma::deal::Dealing}::word]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.word_loop.body
  (self : deal.Dealing) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (w : Std.Usize) (values : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × Std.Usize) (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize × Std.Usize))) v w
    let (entry, «from», len) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) v1 i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.entries entry
    let (out1, iter2) ←
      match e.source with
      | none => ok (out, iter1)
      | some source =>
        do
        let all ← deal.read run source values
        let b ← core.slice.Slice.is_empty all
        let z ←
          if b
          then ok out
          else
            do
            let (v2, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) out
            let i1 ← «at» + len
            let (s, index_mut_back) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v2
                { start := «at», «end» := i1 }
            let i2 ← «from» + len
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) all
                { start := «from», «end» := i2 }
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
            let v3 := index_mut_back s2
            ok (deref_mut_back v3)
        ok (z, iter1)
    let at1 ← «at» + len
    ok (cont (iter2, out1, at1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::word]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.word_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (w : Std.Usize) (values : Bool)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) («at» : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, at1) => deal.Dealing.word_loop.body self run v w values
      iter1 out1 at1)
    (iter, out, «at»)

/-- [yedoma::deal::{yedoma::deal::Dealing}::word]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.word
  (self : deal.Dealing) (run : seed_engine.run.Run) (lines1 : deal.Lines)
  (w : Std.Usize) (values : Bool) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← deal.Lines.count lines1
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Std.Usize × Std.Usize × Std.Usize))) lines1.words w
  let i1 := alloc.vec.Vec.len v1
  deal.Dealing.word_loop { start := 0#usize, «end» := i1 } self run
    lines1.words w values out 0#usize

/-- [yedoma::deal::{yedoma::deal::Dealing}::mixed]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.mixed_loop.body
  (self : deal.Dealing) (run : seed_engine.run.Run) (b : Bool) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some w =>
    let z ←
      deal.Dealing.word self run
        { long := b, groups := i, each := i1, pools := v, words := v1 } w false
    let words1 ← alloc.vec.Vec.push words z
    ok (cont (iter1, words1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::mixed]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.mixed_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (run : seed_engine.run.Run) (b : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (words : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, words1) => deal.Dealing.mixed_loop.body self run b i i1 v v1
      iter1 words1)
    (iter, words)

/-- [yedoma::deal::{yedoma::deal::Dealing}::mixed]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.mixed
  (self : deal.Dealing) (run : seed_engine.run.Run) (lines1 : deal.Lines) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len lines1.words
  let words ←
    deal.Dealing.mixed_loop { start := 0#usize, «end» := i } self run
      lines1.long lines1.groups lines1.each lines1.pools lines1.words
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  let modulus ← if lines1.long
                then ok mldsa.ring.Q
                else ok seed_engine.fp.MOD
  let s := alloc.vec.Vec.deref words
  let v ← lines.mix self.code s modulus
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v

/-- [yedoma::deal::{yedoma::deal::Dealing}::part]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.part
  (self : deal.Dealing) (t : (Std.Usize × Std.Usize × Std.Usize))
  (d : Std.Usize) :
  Result (seed_engine.program.Wire × Std.Usize × Std.Usize)
  := do
  let (entry, «from», len) := t
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
      self.entries entry
  match e.owner with
  | deal.Owner.Dealer _ bin «at» =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
        self.bins bin
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) b.inputs d
    let i ← «at» + «from»
    ok (w, i, len)
  | deal.Owner.Outside _ =>
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.entries entry
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) e1.bits d
    ok (w, «from», len)

/-- [yedoma::deal::{yedoma::deal::Dealing}::digit]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.digit_loop.body
  (self : deal.Dealing) (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let t ← Slice.index_usize word i
    let t1 ← deal.Dealing.part self t d
    let parts1 ← alloc.vec.Vec.push parts t1
    ok (cont (iter1, parts1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::digit]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.digit_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) (d : Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, parts1) => deal.Dealing.digit_loop.body self word d iter1
      parts1)
    (iter, parts)

/-- [yedoma::deal::{yedoma::deal::Dealing}::digit]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.digit
  (self : deal.Dealing) (c : gates.Builder)
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) (d : Std.Usize) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let i := Slice.len word
  let parts ←
    deal.Dealing.digit_loop { start := 0#usize, «end» := i } self word d
      (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize × Std.Usize))
  let i1 := alloc.vec.Vec.len parts
  let whole : Bool ←
    if i1 = 1#usize
    then
      do
      let (_, _, i2) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (seed_engine.program.Wire × Std.Usize × Std.Usize)) parts 0#usize
      let (w, _, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (seed_engine.program.Wire × Std.Usize × Std.Usize)) parts 0#usize
      let i3 ← gates.Builder.Insts.YedomaGatesGatesWirePublic.count c w
      ok (i2 = i3)
    else ok false
  if whole
  then
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.Usize × Std.Usize)) parts 0#usize
    ok (w, c)
  else
    let s := alloc.vec.Vec.deref parts
    gates.Builder.Insts.YedomaGatesGatesWirePublic.concat c s

/-- [yedoma::deal::width]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.width
  (long : Bool) : Result (seed_engine.program.Ring × Std.Usize) := do
  if long
  then ok (seed_engine.program.Ring.Residue, 23#usize)
  else ok (seed_engine.program.Ring.Short, 10#usize)

/-- [yedoma::deal::{yedoma::deal::Dealing}::digits]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.digits_loop.body
  (self : deal.Dealing) (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some d =>
    let (w, c1) ← deal.Dealing.digit self c word d
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, c1, out1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::digits]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.digits_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => deal.Dealing.digits_loop.body self word iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::deal::{yedoma::deal::Dealing}::digits]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.digits
  (self : deal.Dealing) (c : gates.Builder)
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) (long : Bool) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  let (_, i) ← deal.width long
  deal.Dealing.digits_loop { start := 0#usize, «end» := i } self c word
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::deal::{yedoma::deal::Dealing}::words]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.words_loop.body
  (self : deal.Dealing) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) ((alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire)) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some w =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize × Std.Usize))) v w
    let s := alloc.vec.Vec.deref v1
    let (v2, c1) ← deal.Dealing.digits self c s b
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, c1, out1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::words]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.words_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) ×
    gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => deal.Dealing.words_loop.body self b v iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::deal::{yedoma::deal::Dealing}::words]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.words
  (self : deal.Dealing) (c : gates.Builder) (lines1 : deal.Lines) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) ×
    gates.Builder)
  := do
  let i := alloc.vec.Vec.len lines1.words
  deal.Dealing.words_loop { start := 0#usize, «end» := i } self c lines1.long
    lines1.words (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))

/-- [yedoma::deal::{yedoma::deal::Lines}::lane]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Lines.lane
  (self : deal.Lines) (pool1 : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let (first, groups) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize)) self.pools pool1
  let i1 ← i / groups
  let i2 ← i1 * self.groups
  let i3 ← i2 + first
  let i4 ← i % groups
  i3 + i4

/-- [yedoma::deal::STRETCH]
    Source: 'yedoma/src/deal.rs' -/
@[global_simps, irreducible] def _root_.yedoma.deal.STRETCH : Std.Usize := 64#usize

/-- [yedoma::deal::{yedoma::deal::Dealing}::parts]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.parts
  (self : deal.Dealing) (groups : Std.Usize) (named : Bool) :
  Result Std.Usize
  := do
  let i ← core.num.U32.count_ones self.preparers
  let m ← lift (UScalar.cast .Usize i)
  let most ← core.num.Usize.div_ceil groups deal.STRETCH
  if groups > 0#usize
  then
    if named
    then ok 1#usize
    else
      let i1 ← profile.Code.dealers self.code
      if i1 = m
      then ok 1#usize
      else if most < m
           then ok most
           else ok m
  else if most < m
       then ok most
       else ok m

/-- [yedoma::deal::{yedoma::deal::Dealing}::next_turn]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.next_turn
  (self : deal.Dealing) (named : Option Std.Usize) :
  Result (Std.Usize × deal.Dealing)
  := do
  let i ← core.num.U32.count_ones self.preparers
  let m ← lift (UScalar.cast .Usize i)
  match named with
  | none =>
    let i1 ← profile.Code.dealers self.code
    if i1 = m
    then ok (0#usize, self)
    else
      let i2 ← self.turn + 1#usize
      let i3 ← i2 - 1#usize
      let turn ← i3 % m
      ok (turn, { self with turn := i2 })
  | some turn => ok (turn, self)

/-- [yedoma::deal::{yedoma::deal::Dealing}::bin]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.bin_loop.body
  (v : alloc.vec.Vec deal.Bin) (owner : Std.Usize) (slot : Std.Usize)
  (long : Bool) (late : Bool) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin) v i
    if b.owner = owner
    then
      if b.slot = slot
      then
        if b.long = long
        then
          if b.late = late
          then
            let b1 ← alloc.vec.Vec.is_empty Global b.inputs
            if b1
            then ok (cont (iter1, i))
            else ok (cont (iter1, «at»))
          else ok (cont (iter1, «at»))
        else ok (cont (iter1, «at»))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [yedoma::deal::{yedoma::deal::Dealing}::bin]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.bin_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec deal.Bin)
  (owner : Std.Usize) (slot : Std.Usize) (long : Bool) (late : Bool)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => deal.Dealing.bin_loop.body v owner slot long late
      iter1 at1)
    (iter, «at»)

/-- [yedoma::deal::{yedoma::deal::Dealing}::bin]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.bin
  (self : deal.Dealing) (owner : Std.Usize) (slot : Std.Usize) (long : Bool)
  (late : Bool) :
  Result Std.Usize
  := do
  let «at» := alloc.vec.Vec.len self.bins
  let i := alloc.vec.Vec.len self.bins
  deal.Dealing.bin_loop { start := 0#usize, «end» := i } self.bins owner slot
    long late «at»

/-- [yedoma::deal::{yedoma::deal::Dealing}::file]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.file
  (self : deal.Dealing) (owner : Std.Usize) (slot : Std.Usize) (long : Bool)
  (late : Bool) (count1 : Std.Usize) :
  Result (deal.Owner × deal.Dealing)
  := do
  let «at» ← deal.Dealing.bin self owner slot long late
  let i := alloc.vec.Vec.len self.bins
  let v ←
    if «at» = i
    then
      alloc.vec.Vec.push self.bins
        ({
           owner,
           slot,
           long,
           late,
           count := 0#usize,
           entries := (alloc.vec.Vec.new Std.Usize),
           inputs := (alloc.vec.Vec.new seed_engine.program.Wire)
         } : deal.Bin)
    else ok self.bins
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin) v «at»
  let entry := alloc.vec.Vec.len self.entries
  let total ← b.count + count1
  let (b1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice deal.Bin) v
      «at»
  let v1 := index_mut_back { b1 with count := total }
  let (b2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice deal.Bin) v1
      «at»
  let v2 ← alloc.vec.Vec.push b2.entries entry
  let v3 := index_mut_back1 { b2 with entries := v2 }
  ok (deal.Owner.Dealer owner «at» b.count, { self with bins := v3 })

/-- [yedoma::deal::{yedoma::deal::Dealing}::entry]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.entry
  (self : deal.Dealing) (c : gates.Builder)
  (family : seed_engine.program.Family) (e : deal.Entry) (drawn : Bool) :
  Result (Std.Usize × deal.Dealing × gates.Builder)
  := do
  let (i, i1) := e.slots
  let c1 ← gates.Builder.turn_to c i1
  let (c2, o) ←
    if drawn
    then
      do
      let (r, _) ← deal.width e.long
      let (w, p) ←
        seed_engine.program.Program.source c1.program family r e.count
      ok ({ c1 with program := p }, some w)
    else ok (c1, e.source)
  let (self1, o1) ←
    match family with
    | seed_engine.program.Family.All => ok (self, e.owner)
    | seed_engine.program.Family.Known owner _ =>
      do
      let (o2, self2) ← deal.Dealing.file self owner i e.long e.late e.count
      ok (self2, o2)
    | seed_engine.program.Family.One _ => ok (self, e.owner)
  let v ← alloc.vec.Vec.push self1.entries { e with owner := o1, source := o }
  let i2 := alloc.vec.Vec.len v
  let i3 ← i2 - 1#usize
  ok (i3, { self1 with entries := v }, c2)

/-- [yedoma::deal::family]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.family
  (code : profile.Code) (dealers : Slice Std.Usize) (w : Std.Usize)
  (i : Std.Usize) (within : Std.U32) :
  Result (seed_engine.program.Family × Bool)
  := do
  match code with
  | profile.Code.Leaders f =>
    if w < f
    then
      let i1 ← Slice.index_usize dealers w
      ok (seed_engine.program.Family.Known i1 within, false)
    else ok (seed_engine.program.Family.One within, true)
  | profile.Code.Circulant _ =>
    let i1 ← Slice.index_usize dealers i
    ok (seed_engine.program.Family.Known i1 0#u32, decide (w = 0#usize))

/-- [yedoma::deal::{impl core::cmp::PartialEq<yedoma::deal::Late> for yedoma::deal::Late}::eq]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Late.Insts.CoreCmpPartialEqLate.eq
  (self : deal.Late) (other : deal.Late) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [yedoma::deal::{impl core::cmp::PartialEq<yedoma::deal::Late> for yedoma::deal::Late}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
impl_def deal.Late.Insts.CoreCmpPartialEqLate : core.cmp.PartialEq deal.Late
  deal.Late := {
  eq := deal.Late.Insts.CoreCmpPartialEqLate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    deal.Late.Insts.CoreCmpPartialEqLate
}

/-- [yedoma::deal::{yedoma::deal::Dealing}::run]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.run_loop.body
  (count1 : Std.Usize) (slots : (Std.Usize × Std.Usize)) (long : Bool)
  (late : deal.Late) (code : profile.Code) (dealers : alloc.vec.Vec Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : deal.Dealing) (c : gates.Builder) (out : alloc.vec.Vec Std.Usize)
  (within : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Dealing ×
    gates.Builder × (alloc.vec.Vec Std.Usize) × Std.U32) ((alloc.vec.Vec
    Std.Usize) × deal.Dealing × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self, c))
  | some k =>
    let s := alloc.vec.Vec.deref dealers
    let i ← k / each
    let i1 ← k % each
    let (family, first) ← deal.family code s i i1 within
    let b ← deal.Late.Insts.CoreCmpPartialEqLate.eq late deal.Late.All
    let (iter2, waits) ←
      if b
      then ok (iter1, true)
      else
        do
        let b1 ← deal.Late.Insts.CoreCmpPartialEqLate.eq late deal.Late.First
        let b2 ← if b1
                 then ok first
                 else ok false
        ok (iter1, b2)
    let b1 ←
      core.cmp.PartialEq.ne.trait_default deal.Late.Insts.CoreCmpPartialEqLate
        late deal.Late.All
    let (i2, self1, c1) ←
      deal.Dealing.entry self c family
        {
          owner := (deal.Owner.Outside within),
          count := count1,
          slots,
          long,
          late := waits,
          source := none,
          side := none,
          bits := (alloc.vec.Vec.new seed_engine.program.Wire)
        } b1
    let out1 ← alloc.vec.Vec.push out i2
    if each = 1#usize
    then
      let i3 := alloc.vec.Vec.len dealers
      if k < i3
      then
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            dealers k
        let i5 ← 1#u32 <<< i4
        let within1 ← lift (within ||| i5)
        ok (cont (iter2, self1, c1, out1, within1))
      else ok (cont (iter2, self1, c1, out1, within))
    else ok (cont (iter2, self1, c1, out1, within))

/-- [yedoma::deal::{yedoma::deal::Dealing}::run]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.run_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (count1 : Std.Usize) (slots : (Std.Usize × Std.Usize))
  (long : Bool) (late : deal.Late) (code : profile.Code)
  (out : alloc.vec.Vec Std.Usize) (within : Std.U32)
  (dealers : alloc.vec.Vec Std.Usize) (each : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × deal.Dealing × gates.Builder)
  := do
  loop
    (fun (iter1, self1, c1, out1, within1) => deal.Dealing.run_loop.body count1
      slots long late code dealers each iter1 self1 c1 out1 within1)
    (iter, self, c, out, within)

/-- [yedoma::deal::{yedoma::deal::Dealing}::run]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.run
  (self : deal.Dealing) (c : gates.Builder) (turn : Std.Usize)
  (like : (Std.Usize × (Std.Usize × Std.Usize) × Bool)) (late : deal.Late) :
  Result ((alloc.vec.Vec Std.Usize) × deal.Dealing × gates.Builder)
  := do
  let i ← profile.Code.dealers self.code
  let dealers ← profile.in_turn self.preparers turn i
  let each ← profile.Code.lines self.code
  let (count1, slots, long) := like
  let i1 ← profile.Code.words self.code
  let i2 ← i1 * each
  deal.Dealing.run_loop { start := 0#usize, «end» := i2 } self c count1 slots
    long late self.code (alloc.vec.Vec.new Std.Usize) 0#u32 dealers each

/-- [yedoma::deal::{yedoma::deal::Dealing}::pool]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.pool_loop.body
  (slot : Std.Usize) (long : Bool) (late : deal.Late) (i : Std.Usize)
  (o : Option Std.Usize) (here : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Dealing ×
    gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)))
    (deal.Dealing × gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) ×
    Std.Usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (self, c, runs))
  | some k =>
    let i1 ← k + 1#usize
    let i2 ← here * i1
    let i3 ← i2 / parts
    let i4 ← here * k
    let i5 ← i4 / parts
    let count1 ← i3 - i5
    let (turn, self1) ← deal.Dealing.next_turn self o
    let (entries, self2, c1) ←
      deal.Dealing.run self1 c turn (count1, (slot, i), long) late
    let runs1 ← alloc.vec.Vec.push runs (entries, count1)
    ok (cont (iter1, self2, c1, runs1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::pool]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.pool_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (slot : Std.Usize) (long : Bool) (late : deal.Late)
  (i : Std.Usize) (o : Option Std.Usize)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (here : Std.Usize) (parts : Std.Usize) :
  Result (deal.Dealing × gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec
    Std.Usize) × Std.Usize)))
  := do
  loop
    (fun (iter1, self1, c1, runs1) => deal.Dealing.pool_loop.body slot long
      late i o here parts iter1 self1 c1 runs1)
    (iter, self, c, runs)

/-- [yedoma::deal::{yedoma::deal::Dealing}::pool]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.pool
  (self : deal.Dealing) (c : gates.Builder)
  (like : (Std.Usize × Bool × deal.Late)) (pool1 : deal.Pool)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) :
  Result (Std.Usize × deal.Dealing × gates.Builder × (alloc.vec.Vec
    ((alloc.vec.Vec Std.Usize) × Std.Usize)))
  := do
  let i ← profile.Code.lines self.code
  let here ← core.num.Usize.div_ceil pool1.lines i
  let (slot, long, late) := like
  let b := core.option.Option.is_some pool1.turn
  let parts ← deal.Dealing.parts self here b
  let (self1, c1, runs1) ←
    deal.Dealing.pool_loop { start := 0#usize, «end» := parts } self c slot
      long late pool1.slot pool1.turn runs here parts
  ok (here, self1, c1, runs1)

/-- [yedoma::deal::word_of]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.word_of_loop.body
  (runs : Slice ((alloc.vec.Vec Std.Usize) × Std.Usize)) (each : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len runs
    let i1 ← k / i
    let i2 := Slice.len runs
    let r ← k % i2
    let (v, _) ← Slice.index_usize runs r
    let i3 ← w * each
    let i4 ← i3 + i1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i4
    let (_, i6) ← Slice.index_usize runs r
    let out1 ← alloc.vec.Vec.push out (i5, 0#usize, i6)
    ok (cont (iter1, out1))

/-- [yedoma::deal::word_of]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.word_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (runs : Slice ((alloc.vec.Vec Std.Usize) × Std.Usize)) (each : Std.Usize)
  (w : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => deal.word_of_loop.body runs each w iter1 out1)
    (iter, out)

/-- [yedoma::deal::word_of]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.word_of
  (runs : Slice ((alloc.vec.Vec Std.Usize) × Std.Usize)) (each : Std.Usize)
  (w : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  let i := Slice.len runs
  let i1 ← each * i
  deal.word_of_loop { start := 0#usize, «end» := i1 } runs each w
    (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize))

/-- [yedoma::deal::{yedoma::deal::Dealing}::lines]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.lines_loop0.body
  (slot : Std.Usize) (long : Bool) (pools : Slice deal.Pool) (late : deal.Late)
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize)) (groups : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Dealing ×
    gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize) (deal.Dealing ×
    gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c, runs, spans, groups))
  | some i =>
    let p ← Slice.index_usize pools i
    let (here, self1, c1, runs1) ←
      deal.Dealing.pool self c (slot, long, late) p runs
    let spans1 ← alloc.vec.Vec.push spans (groups, here)
    let groups1 ← groups + here
    ok (cont (iter1, self1, c1, runs1, spans1, groups1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::lines]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.lines_loop0
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (slot : Std.Usize) (long : Bool)
  (pools : Slice deal.Pool) (late : deal.Late)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize)) (groups : Std.Usize) :
  Result (deal.Dealing × gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec
    Std.Usize) × Std.Usize)) × (alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, self1, c1, runs1, spans1, groups1) =>
      deal.Dealing.lines_loop0.body slot long pools late iter1 self1 c1 runs1
      spans1 groups1)
    (iter, self, c, runs, spans, groups)

/-- [yedoma::deal::{yedoma::deal::Dealing}::lines]: loop body 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.lines_loop1.body
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some w =>
    let s := alloc.vec.Vec.deref runs
    let v ← deal.word_of s each w
    let words1 ← alloc.vec.Vec.push words v
    ok (cont (iter1, words1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::lines]: loop 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.lines_loop1
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (each : Std.Usize)
  (words : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, words1) => deal.Dealing.lines_loop1.body runs each iter1
      words1)
    (iter, words)

/-- [yedoma::deal::{yedoma::deal::Dealing}::lines]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.lines
  (self : deal.Dealing) (c : gates.Builder) (slot : Std.Usize) (long : Bool)
  (pools : Slice deal.Pool) (late : deal.Late) :
  Result (deal.Lines × deal.Dealing × gates.Builder)
  := do
  let i := Slice.len pools
  let (self1, c1, runs, spans, groups) ←
    deal.Dealing.lines_loop0 { start := 0#usize, «end» := i } self c slot long
      pools late (alloc.vec.Vec.new ((alloc.vec.Vec Std.Usize) × Std.Usize))
      (alloc.vec.Vec.new (Std.Usize × Std.Usize)) 0#usize
  let each ← profile.Code.lines self1.code
  let i1 ← profile.Code.words self1.code
  let words ←
    deal.Dealing.lines_loop1 { start := 0#usize, «end» := i1 } runs each
      (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  ok ({ long, groups, each, pools := spans, words }, self1, c1)

/-- [yedoma::deal::cover]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.cover_loop.body
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) («from» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) («at» : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize) (alloc.vec.Vec (Std.Usize
    × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (entry, first, count1) ← Slice.index_usize word i
    let start ← if «from» > «at»
                then ok «from»
                else ok «at»
    let i1 ← «from» + len
    let i2 ← «at» + count1
    let «end» ← if i1 < i2
                then «from» + len
                else «at» + count1
    let out1 ←
      if start < «end»
      then
        do
        let i3 ← first + start
        let i4 ← i3 - «at»
        let i5 ← «end» - start
        alloc.vec.Vec.push out (entry, i4, i5)
      else ok out
    let at1 ← «at» + count1
    ok (cont (iter1, out1, at1))

/-- [yedoma::deal::cover]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.cover_loop
  (iter : core.ops.range.Range Std.Usize)
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) («from» : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1, at1) => deal.cover_loop.body word «from» len iter1 out1
      at1)
    (iter, out, «at»)

/-- [yedoma::deal::cover]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.cover
  (word : Slice (Std.Usize × Std.Usize × Std.Usize)) («from» : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  let i := Slice.len word
  deal.cover_loop { start := 0#usize, «end» := i } word «from» len out 0#usize

/-- [yedoma::deal::reordered]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.reordered_loop.body
  (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (i, _) ← Slice.index_usize runs r
    let (_, i1) ← Slice.index_usize runs r
    let out1 ← deal.cover word i i1 out
    ok (cont (iter1, out1))

/-- [yedoma::deal::reordered]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.reordered_loop
  (iter : core.ops.range.Range Std.Usize)
  (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (runs : Slice (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => deal.reordered_loop.body word runs iter1 out1)
    (iter, out)

/-- [yedoma::deal::reordered]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.reordered
  (word : Slice (Std.Usize × Std.Usize × Std.Usize))
  (runs : Slice (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  let i := Slice.len runs
  deal.reordered_loop { start := 0#usize, «end» := i } word runs
    (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize))

/-- [yedoma::deal::{yedoma::deal::Lines}::reorder]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Lines.reorder_loop.body
  (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some w =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize × Std.Usize))) v w
    let s := alloc.vec.Vec.deref v1
    let v2 ← deal.reordered s runs
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))) v w
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [yedoma::deal::{yedoma::deal::Lines}::reorder]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Lines.reorder_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (runs : Slice (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, v1) => deal.Lines.reorder_loop.body runs iter1 v1)
    (iter, v)

/-- [yedoma::deal::{yedoma::deal::Lines}::reorder]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Lines.reorder
  (self : deal.Lines) (runs : Slice (Std.Usize × Std.Usize)) :
  Result deal.Lines
  := do
  let i := alloc.vec.Vec.len self.words
  let v ←
    deal.Lines.reorder_loop { start := 0#usize, «end» := i } self.words runs
  ok { self with words := v }

/-- [yedoma::deal::weighed]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.weighed_loop.body
  (digits : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let w ← Slice.index_usize digits d
    let i ← 1#u32 <<< d
    let out1 ← alloc.vec.Vec.push out (w, i)
    ok (cont (iter1, out1))

/-- [yedoma::deal::weighed]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (digits : Slice seed_engine.program.Wire)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, out1) => deal.weighed_loop.body digits iter1 out1)
    (iter, out)

/-- [yedoma::deal::weighed]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.weighed
  (digits : Slice seed_engine.program.Wire) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  let i := Slice.len digits
  let out := alloc.vec.Vec.with_capacity (seed_engine.program.Wire × Std.U32) i
  let i1 := Slice.len digits
  deal.weighed_loop { start := 0#usize, «end» := i1 } digits out

/-- [yedoma::deal::{yedoma::deal::Dealing}::sides]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.sides_loop.body
  (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.program.Wire)) (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry) v
        i
    match e.side with
    | none => ok (cont (iter1, out))
    | some side =>
      let out1 ← alloc.vec.Vec.push out side
      ok (cont (iter1, out1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::sides]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.sides_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec deal.Entry)
  (v1 : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec seed_engine.program.Wire)
  :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  loop
    (fun (iter1, out1) => deal.Dealing.sides_loop.body v v1 iter1 out1)
    (iter, out)

/-- [yedoma::deal::{yedoma::deal::Dealing}::sides]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.sides
  (self : deal.Dealing) (bin : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
      self.bins bin
  let i := alloc.vec.Vec.len b.entries
  deal.Dealing.sides_loop { start := 0#usize, «end» := i } self.entries
    b.entries (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_bin]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.open_bin_loop.body
  (round : Std.Usize) (owner : Std.Usize) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, inputs))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.input c.program owner
        seed_engine.program.Ring.Bit count1 round
    let inputs1 ← alloc.vec.Vec.push inputs w
    ok (cont (iter1, { c with program := p }, inputs1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_bin]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.open_bin_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (round : Std.Usize) (owner : Std.Usize) (count1 : Std.Usize)
  (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, inputs1) => deal.Dealing.open_bin_loop.body round owner
      count1 iter1 c1 inputs1)
    (iter, c, inputs)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_bin]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.open_bin
  (self : deal.Dealing) (c : gates.Builder) (i : Std.Usize) (round : Std.Usize)
  :
  Result (deal.Dealing × gates.Builder)
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
      self.bins i
  let (_, digits) ← deal.width b.long
  let c1 ← gates.Builder.turn_to c b.slot
  let (c2, inputs) ←
    deal.Dealing.open_bin_loop { start := 0#usize, «end» := digits } c1 round
      b.owner b.count (alloc.vec.Vec.new seed_engine.program.Wire)
  let v ← deal.Dealing.sides self i
  let s := alloc.vec.Vec.deref v
  let (tie, p) ← seed_engine.program.Program.tie_parts c2.program s
  let s1 := alloc.vec.Vec.deref inputs
  let v1 ← deal.weighed s1
  let s2 := alloc.vec.Vec.deref v1
  let p1 ←
    seed_engine.program.Program.numbers p b.owner s2
      (seed_engine.program.Factors.Direct tie 1#u32)
  let (b1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice deal.Bin)
      self.bins i
  let v2 := index_mut_back { b1 with inputs }
  ok ({ self with bins := v2 }, { c2 with program := p1 })

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_entry]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.open_entry_loop.body
  (round : Std.Usize) (set : Std.U32) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (bits : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, bits))
  | some _ =>
    let i ← round - 1#usize
    let (w, p) ← seed_engine.program.Program.of_set c.program set count1 i
    let bits1 ← alloc.vec.Vec.push bits w
    ok (cont (iter1, { c with program := p }, bits1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_entry]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.open_entry_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (round : Std.Usize) (set : Std.U32) (count1 : Std.Usize)
  (bits : alloc.vec.Vec seed_engine.program.Wire) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, bits1) => deal.Dealing.open_entry_loop.body round set
      count1 iter1 c1 bits1)
    (iter, c, bits)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open_entry]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.open_entry
  (self : deal.Dealing) (c : gates.Builder) (i : Std.Usize) (round : Std.Usize)
  :
  Result (deal.Dealing × gates.Builder)
  := do
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
      self.entries i
  let (ring, digits) ← deal.width e.long
  match e.owner with
  | deal.Owner.Dealer _ _ _ =>
    if e.late
    then
      let (_, i1) := e.slots
      let c1 ← gates.Builder.turn_to c i1
      let i2 ← round - 1#usize
      let (w, p) ←
        seed_engine.program.Program.given c1.program ring e.count i2 0#u32
      let (e1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          deal.Entry) self.entries i
      let v := index_mut_back { e1 with side := (some w) }
      ok ({ self with entries := v }, { c1 with program := p })
    else
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
          self.entries i
      let (e2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          deal.Entry) self.entries i
      let v := index_mut_back { e2 with side := e1.source }
      ok ({ self with entries := v }, c)
  | deal.Owner.Outside set =>
    let bits := alloc.vec.Vec.with_capacity seed_engine.program.Wire digits
    let (i1, _) := e.slots
    let c1 ← gates.Builder.turn_to c i1
    let (c2, bits1) ←
      deal.Dealing.open_entry_loop { start := 0#usize, «end» := digits } c1
        round set e.count bits
    let (e1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        deal.Entry) self.entries i
    let v := index_mut_back { e1 with bits := bits1 }
    ok ({ self with entries := v }, c2)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.open_loop0.body
  (late : Bool) (round : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : deal.Dealing) (c : gates.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Dealing ×
    gates.Builder) (deal.Dealing × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c))
  | some i =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.entries i
    if e.late = late
    then
      let b := core.option.Option.is_none e.side
      if b
      then
        let b1 ← alloc.vec.Vec.is_empty Global e.bits
        if b1
        then
          let (self1, c1) ← deal.Dealing.open_entry self c i round
          ok (cont (iter1, self1, c1))
        else ok (cont (iter1, self, c))
      else ok (cont (iter1, self, c))
    else ok (cont (iter1, self, c))

/-- [yedoma::deal::{yedoma::deal::Dealing}::open]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.open_loop0
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (late : Bool) (round : Std.Usize) :
  Result (deal.Dealing × gates.Builder)
  := do
  loop
    (fun (iter1, self1, c1) => deal.Dealing.open_loop0.body late round iter1
      self1 c1)
    (iter, self, c)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open]: loop body 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.open_loop1.body
  (late : Bool) (round : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : deal.Dealing) (c : gates.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Dealing ×
    gates.Builder) (deal.Dealing × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c))
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
        self.bins i
    if b.late = late
    then
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
          self.bins i
      let b2 ← alloc.vec.Vec.is_empty Global b1.inputs
      if b2
      then
        let (self1, c1) ← deal.Dealing.open_bin self c i round
        ok (cont (iter1, self1, c1))
      else ok (cont (iter1, self, c))
    else ok (cont (iter1, self, c))

/-- [yedoma::deal::{yedoma::deal::Dealing}::open]: loop 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.open_loop1
  (iter : core.ops.range.Range Std.Usize) (self : deal.Dealing)
  (c : gates.Builder) (late : Bool) (round : Std.Usize) :
  Result (deal.Dealing × gates.Builder)
  := do
  loop
    (fun (iter1, self1, c1) => deal.Dealing.open_loop1.body late round iter1
      self1 c1)
    (iter, self, c)

/-- [yedoma::deal::{yedoma::deal::Dealing}::open]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.open
  (self : deal.Dealing) (c : gates.Builder) (late : Bool) (round : Std.Usize) :
  Result (deal.Dealing × gates.Builder)
  := do
  let i := alloc.vec.Vec.len self.entries
  let (self1, c1) ←
    deal.Dealing.open_loop0 { start := 0#usize, «end» := i } self c late round
  let i1 := alloc.vec.Vec.len self1.bins
  deal.Dealing.open_loop1 { start := 0#usize, «end» := i1 } self1 c1 late round

/-- [yedoma::deal::{yedoma::deal::Dealing}::new]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.new
  (code : profile.Code) (preparers : Std.U32) : Result deal.Dealing := do
  ok
    {
      code,
      preparers,
      turn := 0#usize,
      entries := (alloc.vec.Vec.new deal.Entry),
      bins := (alloc.vec.Vec.new deal.Bin)
    }

/-- [yedoma::deal::{yedoma::deal::Dealing}::append]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.append
  (self : deal.Dealing) (run : seed_engine.run.Run) (entry : Std.Usize)
  (late : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
      self.entries entry
  match e.source with
  | none =>
    let z ← Slice.index_usize late entry
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
  | some source =>
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.entries entry
    if e1.late
    then
      let z ← Slice.index_usize late entry
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    else
      let s ← seed_engine.run.Run.known_residues run source
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s

/-- [yedoma::deal::{yedoma::deal::Dealing}::joined]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.joined_loop.body
  (c : profile.Code) (i : Std.U32) (i1 : Std.Usize)
  (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin)
  (run : seed_engine.run.Run)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        k
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) all
    let v4 ←
      deal.Dealing.append
        { code := c, preparers := i, turn := i1, entries := v, bins := v1 } run
        i2 numbers v3
    let all1 := deref_mut_back v4
    ok (cont (iter1, all1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::joined]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.joined_loop
  (iter : core.ops.range.Range Std.Usize) (c : profile.Code) (i : Std.U32)
  (i1 : Std.Usize) (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin)
  (run : seed_engine.run.Run)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => deal.Dealing.joined_loop.body c i i1 v v1 run numbers
      v2 iter1 all1)
    (iter, all)

/-- [yedoma::deal::{yedoma::deal::Dealing}::joined]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.joined
  (self : deal.Dealing) (run : seed_engine.run.Run) (bin : Std.Usize)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
      self.bins bin
  let v := alloc.vec.Vec.with_capacity Std.U32 b.count
  let all ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i := alloc.vec.Vec.len b.entries
  deal.Dealing.joined_loop { start := 0#usize, «end» := i } self.code
    self.preparers self.turn self.entries self.bins run numbers b.entries all

/-- [yedoma::deal::{yedoma::deal::Dealing}::knows]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.knows
  (self : deal.Dealing) (entry : Std.Usize) (me : Std.Usize) :
  Result Bool
  := do
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
      self.entries entry
  match e.owner with
  | deal.Owner.Dealer owner _ _ => ok (owner = me)
  | deal.Owner.Outside set =>
    let i ← set >>> me
    let i1 ← lift (i &&& 1#u32)
    ok (i1 = 0#u32)

/-- [yedoma::deal::swap]: loop body 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.swap_loop0_loop0.body
  (step : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← i1 >>> step
    let i3 ← i + step
    let i4 ← Array.index_usize x i3
    let i5 ← lift (i2 ^^^ i4)
    let t ← lift (i5 &&& mask)
    let i6 ← t <<< step
    let i7 ← Array.index_usize x i
    let i8 ← lift (i7 ^^^ i6)
    let x1 ← Array.update x i i8
    let i9 ← i + step
    let i10 ← Array.index_usize x1 i9
    let i11 ← lift (i10 ^^^ t)
    let a ← Array.update x1 i9 i11
    ok (cont (iter1, a))

/-- [yedoma::deal::swap]: loop 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.swap_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => deal.swap_loop0_loop0.body step mask iter1 x1)
    (iter, x)

/-- [yedoma::deal::swap]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.swap_loop0.body
  (step : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some block =>
    let i ← 2#usize * step
    let i1 ← i * block
    let i2 ← 2#usize * step
    let i3 ← i2 * block
    let i4 ← i3 + step
    let x1 ← deal.swap_loop0_loop0 { start := i1, «end» := i4 } x step mask
    ok (cont (iter1, x1))

/-- [yedoma::deal::swap]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.swap_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => deal.swap_loop0.body step mask iter1 x1)
    (iter, x)

/-- [yedoma::deal::swap]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.swap
  (x : Array Std.U64 32#usize) (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  let i ← 16#usize / step
  deal.swap_loop0 { start := 0#usize, «end» := i } x step mask

/-- [yedoma::deal::turn]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.turn
  (x : Array Std.U64 32#usize) : Result (Array Std.U64 32#usize) := do
  let x1 ← deal.swap x 16#usize 281470681808895#u64
  let x2 ← deal.swap x1 8#usize 71777214294589695#u64
  let x3 ← deal.swap x2 4#usize 1085102592571150095#u64
  let x4 ← deal.swap x3 2#usize 3689348814741910323#u64
  deal.swap x4 1#usize 6148914691236517205#u64

/-- [yedoma::deal::square]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.square_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (i &&& 32#usize)
    let i4 ← i2 <<< i3
    let i5 ← i % 32#usize
    let i6 ← Array.index_usize x i5
    let i7 ← lift (i6 ||| i4)
    let a ← Array.update x i5 i7
    ok (cont (iter1, a))

/-- [yedoma::deal::square]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.square_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (x : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => deal.square_loop.body values iter1 x1)
    (iter, x)

/-- [yedoma::deal::square]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.square
  (values : Slice Std.U32) (w : Std.Usize) (x : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  let i := Slice.len values
  let i1 ← w + 1#usize
  let i2 ← 64#usize * i1
  let «end» ←
    if i < i2
    then ok (Slice.len values)
    else do
         let i3 ← w + 1#usize
         64#usize * i3
  let x1 := Array.repeat 32#usize 0#u64
  let i3 ← 64#usize * w
  let x2 ← deal.square_loop { start := i3, «end» } values x1
  deal.turn x2

/-- [yedoma::deal::planes]: loop body 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.planes_loop0_loop0.body
  (x : Array Std.U64 32#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Array.index_usize x b
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) out b
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        w
    let v1 := index_mut_back1 i
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [yedoma::deal::planes]: loop 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => deal.planes_loop0_loop0.body x w iter1 out1)
    (iter, out)

/-- [yedoma::deal::planes]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.planes_loop0.body
  (values : Slice Std.U32) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((Array Std.U64
    32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some w =>
    let x1 ← deal.square values w x
    let out1 ←
      deal.planes_loop0_loop0 { start := 0#usize, «end» := count1 } x1 out w
    ok (cont (iter1, x1, out1))

/-- [yedoma::deal::planes]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (count1 : Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((Array Std.U64 32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, x1, out1) => deal.planes_loop0.body values count1 iter1 x1
      out1)
    (iter, x, out)

/-- [yedoma::deal::planes]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.planes
  (values : Slice Std.U32) (count1 : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len values
  let words ← core.num.Usize.div_ceil i 64#usize
  let x := Array.repeat 32#usize 0#u64
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      count1
  let (x1, out1) ←
    deal.planes_loop0 { start := 0#usize, «end» := words } values count1 x out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) x1
  ok out1

/-- [yedoma::deal::enter_digits]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.enter_digits_loop.body
  (digits : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some d =>
    let w ← Slice.index_usize digits d
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) planes d
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v
    let run1 ← seed_engine.run.Run.enter_bits run w v1
    let planes1 := index_mut_back v2
    ok (cont (iter1, run1, planes1))

/-- [yedoma::deal::enter_digits]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.enter_digits_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (digits : Slice seed_engine.program.Wire)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, planes1) => deal.enter_digits_loop.body digits iter1
      run1 planes1)
    (iter, run, planes)

/-- [yedoma::deal::enter_digits]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.enter_digits
  (run : seed_engine.run.Run) (digits : Slice seed_engine.program.Wire)
  (numbers : Slice Std.U32) :
  Result seed_engine.run.Run
  := do
  let i := Slice.len digits
  let planes ← deal.planes numbers i
  let i1 := Slice.len digits
  deal.enter_digits_loop { start := 0#usize, «end» := i1 } run digits planes

/-- [yedoma::deal::{yedoma::deal::Dealing}::enter]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.enter_loop0.body
  (c : profile.Code) (i : Std.U32) (i1 : Std.Usize)
  (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin) (me : Std.Usize)
  (late : Bool) (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i2 =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin) v1
        i2
    if b.owner = me
    then
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin) v1
          i2
      if b1.late = late
      then
        let all ←
          deal.Dealing.joined
            { code := c, preparers := i, turn := i1, entries := v, bins := v1 }
            run i2 numbers
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Bin)
            v1 i2
        let s := alloc.vec.Vec.deref b2.inputs
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) all
        let s1 := alloc.vec.Vec.deref v2
        let run1 ← deal.enter_digits run s s1
        ok (cont (iter1, run1))
      else ok (cont (iter1, run))
    else ok (cont (iter1, run))

/-- [yedoma::deal::{yedoma::deal::Dealing}::enter]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.enter_loop0
  (iter : core.ops.range.Range Std.Usize) (c : profile.Code) (i : Std.U32)
  (i1 : Std.Usize) (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin)
  (run : seed_engine.run.Run) (me : Std.Usize) (late : Bool)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => deal.Dealing.enter_loop0.body c i i1 v v1 me late
      numbers iter1 run1)
    (iter, run)

/-- [yedoma::deal::{yedoma::deal::Dealing}::enter]: loop body 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.enter_loop1.body
  (c : profile.Code) (i : Std.U32) (i1 : Std.Usize)
  (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin) (me : Std.Usize)
  (late : Bool) (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i2 =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry) v
        i2
    if e.late = late
    then
      let b ← alloc.vec.Vec.is_empty Global e.bits
      if b
      then ok (cont (iter1, run))
      else
        let b1 ←
          deal.Dealing.knows
            { code := c, preparers := i, turn := i1, entries := v, bins := v1 }
            i2 me
        if b1
        then
          let v2 := alloc.vec.Vec.with_capacity Std.U32 e.count
          let all ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
          let (v3, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) all
          let v4 ←
            deal.Dealing.append
              { code := c, preparers := i, turn := i1, entries := v, bins := v1
              } run i2 numbers v3
          let s := alloc.vec.Vec.deref e.bits
          let all1 := deref_mut_back v4
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) all1
          let s1 := alloc.vec.Vec.deref v5
          let run1 ← deal.enter_digits run s s1
          ok (cont (iter1, run1))
        else ok (cont (iter1, run))
    else ok (cont (iter1, run))

/-- [yedoma::deal::{yedoma::deal::Dealing}::enter]: loop 1:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.enter_loop1
  (iter : core.ops.range.Range Std.Usize) (c : profile.Code) (i : Std.U32)
  (i1 : Std.Usize) (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin)
  (run : seed_engine.run.Run) (me : Std.Usize) (late : Bool)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => deal.Dealing.enter_loop1.body c i i1 v v1 me late
      numbers iter1 run1)
    (iter, run)

/-- [yedoma::deal::{yedoma::deal::Dealing}::enter]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.enter
  (self : deal.Dealing) (run : seed_engine.run.Run) (me : Std.Usize)
  (late : Bool) (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result seed_engine.run.Run
  := do
  let i := alloc.vec.Vec.len self.bins
  let run1 ←
    deal.Dealing.enter_loop0 { start := 0#usize, «end» := i } self.code
      self.preparers self.turn self.entries self.bins run me late numbers
  let i1 := alloc.vec.Vec.len self.entries
  deal.Dealing.enter_loop1 { start := 0#usize, «end» := i1 } self.code
    self.preparers self.turn self.entries self.bins run1 me late numbers

/-- [yedoma::deal::{yedoma::deal::Dealing}::blank]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.blank_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U32)
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::blank]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.blank_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, out1) => deal.Dealing.blank_loop.body iter1 out1)
    (iter, out)

/-- [yedoma::deal::{yedoma::deal::Dealing}::blank]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.blank
  (self : deal.Dealing) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let i := alloc.vec.Vec.len self.entries
  deal.Dealing.blank_loop { start := 0#usize, «end» := i } (alloc.vec.Vec.new
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))

/-- [yedoma::deal::moved]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.moved_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [yedoma::deal::moved]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.moved_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => deal.moved_loop.body b iter1 out1)
    (iter, out)

/-- [yedoma::deal::moved]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.moved
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 a
  let i := alloc.vec.Vec.len out
  deal.moved_loop { start := 0#usize, «end» := i } b out

/-- [yedoma::deal::{yedoma::deal::Dealing}::shift]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.shift
  (self : deal.Dealing) (run : seed_engine.run.Run) (me : Std.Usize)
  (entry : Std.Usize) (here : Slice Std.U32)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (seed_engine.run.Run × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))))
  := do
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
      self.entries entry
  match e.source with
  | none => ok (run, numbers)
  | some source =>
    let b ← deal.Dealing.knows self entry me
    let numbers1 ←
      if b
      then
        do
        let s ← seed_engine.run.Run.known_residues run source
        let v ← deal.moved s here
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
        let (z1, index_mut_back) ← Slice.index_mut_usize numbers entry
        let numbers2 := index_mut_back z1
        Slice.update numbers2 entry z
      else ok numbers
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.entries entry
    match e1.side with
    | none => ok (run, numbers1)
    | some side =>
      let s ← seed_engine.run.Run.residues run source
      let points ← deal.moved s here
      let run1 ← seed_engine.run.Run.give_residues run side points
      ok (run1, numbers1)

/-- [yedoma::deal::{yedoma::deal::Dealing}::absorb]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.Dealing.absorb_loop.body
  (c : profile.Code) (i : Std.U32) (i1 : Std.Usize)
  (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin) (me : Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (shift : Slice Std.U32) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × Std.Usize)
    (seed_engine.run.Run × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, numbers))
  | some i2 =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize × Std.Usize))) v2 w
    let (entry, _, len) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) v3 i2
    let i3 ← «at» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) shift { start := «at», «end» := i3 }
    let (run1, numbers1) ←
      deal.Dealing.shift
        { code := c, preparers := i, turn := i1, entries := v, bins := v1 } run
        me entry s numbers
    let at1 ← «at» + len
    ok (cont (iter1, run1, numbers1, at1))

/-- [yedoma::deal::{yedoma::deal::Dealing}::absorb]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.Dealing.absorb_loop
  (iter : core.ops.range.Range Std.Usize) (c : profile.Code) (i : Std.U32)
  (i1 : Std.Usize) (v : alloc.vec.Vec deal.Entry) (v1 : alloc.vec.Vec deal.Bin)
  (run : seed_engine.run.Run) (me : Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (shift : Slice Std.U32)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (w : Std.Usize)
  («at» : Std.Usize) :
  Result (seed_engine.run.Run × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))))
  := do
  loop
    (fun (iter1, run1, numbers1, at1) => deal.Dealing.absorb_loop.body c i i1 v
      v1 me v2 shift w iter1 run1 numbers1 at1)
    (iter, run, numbers, «at»)

/-- [yedoma::deal::{yedoma::deal::Dealing}::absorb]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Dealing.absorb
  (self : deal.Dealing) (run : seed_engine.run.Run) (me : Std.Usize)
  (lines1 : deal.Lines) (shift : Slice Std.U32)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (seed_engine.run.Run × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))))
  := do
  let (c, w) ←
    match self.code with
    | profile.Code.Leaders f => ok (self.code, f)
    | profile.Code.Circulant _ => ok (self.code, 0#usize)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Std.Usize × Std.Usize × Std.Usize))) lines1.words w
  let i := alloc.vec.Vec.len v
  deal.Dealing.absorb_loop { start := 0#usize, «end» := i } c self.preparers
    self.turn self.entries self.bins run me lines1.words shift numbers w
    0#usize

/-- [yedoma::deal::add_half]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.add_half_loop.body
  (half : Std.U32) (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (part : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let i1 ← Slice.index_usize part i
    let i2 ← half >>> i
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← core.num.U32.wrapping_neg i3
    let i5 ← lift (weight &&& i4)
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let s ← Slice.update part i i6
    ok (cont (iter1, s))

/-- [yedoma::deal::add_half]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.add_half_loop
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U32)
  (half : Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, part1) => deal.add_half_loop.body half weight iter1 part1)
    (iter, part)

/-- [yedoma::deal::add_half]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.add_half
  (part : Slice Std.U32) (half : Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len part
  let i1 ← if i < 32#usize
           then ok (Slice.len part)
           else ok 32#usize
  deal.add_half_loop { start := 0#usize, «end» := i1 } part half weight

/-- [yedoma::deal::add_plane]: loop body 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop_body]
def _root_.yedoma.deal.add_plane_loop.body
  (bits : Slice Std.U64) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some h =>
    let i ← 32#usize * h
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := i }
    let i1 ← h / 2#usize
    let i2 ← Slice.index_usize bits i1
    let i3 ← h % 2#usize
    let i4 ← 32#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let s1 ← deal.add_half s i6 weight
    let values1 := index_mut_back s1
    ok (cont (iter1, values1))

/-- [yedoma::deal::add_plane]: loop 0:
    Source: 'yedoma/src/deal.rs' -/
@[rust_loop]
def _root_.yedoma.deal.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (bits : Slice Std.U64) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => deal.add_plane_loop.body bits weight iter1
      values1)
    (iter, values)

/-- [yedoma::deal::add_plane]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.add_plane
  (values : Slice Std.U32) (bits : Slice Std.U64) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len values
  let i1 ← core.num.Usize.div_ceil i 32#usize
  deal.add_plane_loop { start := 0#usize, «end» := i1 } values bits weight

/-- [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Owner}::clone]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Owner.Insts.CoreCloneClone.clone
  (self : deal.Owner) : Result deal.Owner := do
  ok self

/-- Trait implementation: [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Owner}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Owner.Insts.CoreCloneClone : core.clone.Clone deal.Owner := {
  clone := deal.Owner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::deal::{impl core::marker::Copy for yedoma::deal::Owner}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Owner.Insts.CoreMarkerCopy : core.marker.Copy deal.Owner := {
  cloneInst := deal.Owner.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::deal::{impl core::marker::StructuralPartialEq for yedoma::deal::Owner}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Owner.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq deal.Owner := {
}

/-- [yedoma::deal::{impl core::cmp::PartialEq<yedoma::deal::Owner> for yedoma::deal::Owner}::eq]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Owner.Insts.CoreCmpPartialEqOwner.eq
  (self : deal.Owner) (other : deal.Owner) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | deal.Owner.Dealer __self_0 __self_1 __self_2 =>
      match other with
      | deal.Owner.Dealer __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | deal.Owner.Outside _ => fail panic
    | deal.Owner.Outside __self_0 =>
      match other with
      | deal.Owner.Dealer _ _ _ => fail panic
      | deal.Owner.Outside __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [yedoma::deal::{impl core::cmp::PartialEq<yedoma::deal::Owner> for yedoma::deal::Owner}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
impl_def deal.Owner.Insts.CoreCmpPartialEqOwner : core.cmp.PartialEq deal.Owner
  deal.Owner := {
  eq := deal.Owner.Insts.CoreCmpPartialEqOwner.eq
  ne := core.cmp.PartialEq.ne.trait_default
    deal.Owner.Insts.CoreCmpPartialEqOwner
}

/-- [yedoma::deal::{impl core::cmp::Eq for yedoma::deal::Owner}::assert_fields_are_eq]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Owner.Insts.CoreCmpEq.assert_fields_are_eq
  (self : deal.Owner) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::deal::{impl core::cmp::Eq for yedoma::deal::Owner}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Owner.Insts.CoreCmpEq : core.cmp.Eq deal.Owner := {
  partialEqInst := deal.Owner.Insts.CoreCmpPartialEqOwner
  assert_fields_are_eq := deal.Owner.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Late}::clone]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Late.Insts.CoreCloneClone.clone
  (self : deal.Late) : Result deal.Late := do
  ok self

/-- Trait implementation: [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Late}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Late.Insts.CoreCloneClone : core.clone.Clone deal.Late := {
  clone := deal.Late.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::deal::{impl core::marker::Copy for yedoma::deal::Late}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Late.Insts.CoreMarkerCopy : core.marker.Copy deal.Late := {
  cloneInst := deal.Late.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::deal::{impl core::marker::StructuralPartialEq for yedoma::deal::Late}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Late.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq deal.Late := {
}

/-- [yedoma::deal::{impl core::cmp::Eq for yedoma::deal::Late}::assert_fields_are_eq]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Late.Insts.CoreCmpEq.assert_fields_are_eq
  (self : deal.Late) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::deal::{impl core::cmp::Eq for yedoma::deal::Late}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Late.Insts.CoreCmpEq : core.cmp.Eq deal.Late := {
  partialEqInst := deal.Late.Insts.CoreCmpPartialEqLate
  assert_fields_are_eq := deal.Late.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Pool}::clone]:
    Source: 'yedoma/src/deal.rs' -/
def _root_.yedoma.deal.Pool.Insts.CoreCloneClone.clone
  (self : deal.Pool) : Result deal.Pool := do
  ok self

/-- Trait implementation: [yedoma::deal::{impl core::clone::Clone for yedoma::deal::Pool}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Pool.Insts.CoreCloneClone : core.clone.Clone deal.Pool := {
  clone := deal.Pool.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::deal::{impl core::marker::Copy for yedoma::deal::Pool}]
    Source: 'yedoma/src/deal.rs' -/
@[reducible]
def _root_.yedoma.deal.Pool.Insts.CoreMarkerCopy : core.marker.Copy deal.Pool := {
  cloneInst := deal.Pool.Insts.CoreCloneClone
}

end yedoma
