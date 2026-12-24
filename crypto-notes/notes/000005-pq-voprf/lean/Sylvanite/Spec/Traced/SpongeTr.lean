import Meta.Num
import Sylvanite.TCB.Traces.Core
import Sylvanite.Spec.Hash
/-! The events of code/core/src/sponge.rs, for a hash layer whose state is the string so far. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Leak

def noughts {α : Type} (x : α) (s : Slice α) : Slice α := .from (s.val.map fun _ => x) (by simp)
def position (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩
def absorbing (m : List Byte) : sponge.Shake256 := ⟨.repeat _ 0#u64, position (m.length % 136)⟩
def squeezing (r : List Byte) : sponge.Shake256Reader := ⟨.repeat _ 0#u64, position (136 - r.length)⟩

/-- Each method shows what the code's SHAKE256 shows on zeros of the same lengths, at the same
position in the block. -/
noncomputable def spongeTr :=
  let d := Of.shake.tr
  (d.1,
   fun (m : List Byte) (x : Slice U8) => d.2.1 (absorbing m) (noughts 0#u8 x),
   fun (m : List Byte) (_ : U64) => d.2.2.1 (absorbing m) 0#u64,
   fun m : List Byte => d.2.2.2.1 (absorbing m),
   fun m : List Byte => d.2.2.2.2.1 (absorbing m),
   fun (r : List Byte) (o : Slice U8) => d.2.2.2.2.2.1 (squeezing r) (noughts 0#u8 o),
   fun (_ : U64) (a b : Slice U64) => d.2.2.2.2.2.2.1 0#u64 (noughts 0#u64 a) (noughts 0#u64 b),
   fun (_ : Array U64 4#usize) (m : Slice (Array U64 4#usize)) =>
     d.2.2.2.2.2.2.2.1 (.repeat _ 0#u64) (noughts (.repeat _ 0#u64) m),
   fun (_ : U64) (_ : Array U64 num(digestWords)#usize) (_ _ : Array U64 4#usize) =>
     d.2.2.2.2.2.2.2.2.1 0#u64 (.repeat _ 0#u64) (.repeat _ 0#u64) (.repeat _ 0#u64),
   ())

end Sylvanite.Leak
