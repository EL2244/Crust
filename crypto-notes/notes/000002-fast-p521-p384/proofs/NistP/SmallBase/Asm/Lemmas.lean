import Isa.Contract
import NistP.SmallBase.Check.Blocks
import Mathlib.Data.Nat.ModEq
import Isa.ReachLemmas
import Isa.Sym.Sound
import Isa.Sym.ValidLemmas
import NistP.Word.NormSound
/-! # A lemma on the helpers -/
namespace NistP.SmallBase.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

theorem noAsserts_pre {f : Fn} (h : noAsserts f = true) (F : Calls) (x : List W) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | cases this

def Hold (env : Env) (β : Nat → W) (l : List (Loc × Val)) (s : State) : Prop := ∀ e ∈ l, e.2.Is env β [] [] (s.reg e.1)

end NistP.SmallBase.Asm
