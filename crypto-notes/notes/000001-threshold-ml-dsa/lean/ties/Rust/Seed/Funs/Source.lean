-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::source::{varve::source::Source}::key]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.key
  (self : source.Source) (purpose : Std.U8) (index : Std.U16) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seed
  let i ← lift (UScalar.cast .U8 self.owner)
  let a1 ← hash.draw_key a i self.context purpose index
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1

/-- [varve::source::{varve::source::Source}::wide]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.wide
  (self : source.Source) (purpose : Std.U8) (index : Std.U16) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seed
  let i ← lift (UScalar.cast .U8 self.owner)
  let a1 ← hash.draw_wide a i self.context purpose index
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1

/-- [varve::source::{varve::source::Source}::values]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.values
  (self : source.Source) (purpose : Std.U8) (index : Std.U16) (n : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seed
  let i ← lift (UScalar.cast .U8 self.owner)
  let v ← hash.draw_values a i self.context purpose index n
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v

/-- [varve::source::{varve::source::Source}::new]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.new
  (seed : Array Std.U8 32#usize) (owner : Std.U16)
  (context : Array Std.U8 48#usize) :
  Result source.Source
  := do
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  ok { seed := z, owner, context }

/-- [varve::source::{varve::source::Source}::spent]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.spent : Result source.Source := do
  let a := Array.repeat 48#usize 0#u8
  let a1 := Array.repeat 32#usize 0#u8
  source.Source.new a1 0#u16 a

/-- [varve::source::{varve::source::Source}::is_spent]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.is_spent (self : source.Source) : Result Bool := do
  ok (self.owner = 0#u16)

/-- [varve::source::{varve::source::Source}::under]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.under
  (self : source.Source) (context : Array Std.U8 48#usize) :
  Result source.Source
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seed
  source.Source.new a self.owner context

/-- [varve::source::{varve::source::Source}::owner]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.impl.owner (self : source.Source) : Result Std.U16 := do
  ok self.owner

/-- [varve::source::{varve::source::Source}::seed]:
    Source: 'varve/src/source.rs' -/
def _root_.varve.source.Source.impl.seed
  (self : source.Source) : Result (Array Std.U8 32#usize) := do
  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
    32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.seed

end varve
