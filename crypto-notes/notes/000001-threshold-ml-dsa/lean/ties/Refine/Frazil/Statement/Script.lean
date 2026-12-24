import Rust.SeedEngineProgram.Funs
/-! # Scripts of calls on a program

A script runs calls of the engine's builder in turn, on numbers and lists. It returns where these calls return. -/
noncomputable section
namespace Refine.Frazil.Script
open Aeneas Aeneas.Std seed_engine seed_engine.program

/-- A number as a word or a set, and a list as a vector. -/
def word (n : ℕ) : Usize := ⟨.ofNat _ n⟩
def set (n : ℕ) : U32 := ⟨.ofNat _ n⟩
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
abbrev Calls := StateT Program Result
/-- A source over all sets, and a wire that the caller gives after round ready. -/
def source (ring : program.Ring) (count : ℕ) : Calls Wire := fun c => Program.source c .All ring (word count)
def given (ring : program.Ring) (count ready : ℕ) : Calls Wire := fun c => Program.given c ring (word count) (word ready) 0#u32
/-- A kept place, and an open place after round after. -/
def keep (f : Form) (panel : ℕ) : Calls Wire := fun c => Program.keep c f (set panel) 0#usize
def opens (f : Form) (panel : ℕ) (after : ℕ := 0) : Calls Public := fun c => Program.open c f (set panel) (word after)
/-- The low bits of values modulo 2^n, and the reply of a place that is kept under them. -/
def low (w : Wire) : Calls Wire := fun c => Program.low c w
def keepUnder (f : Form) (panel : ℕ) (w : Wire) : Calls Public := fun c => (fun x => (x.1.2, x.2)) <$> Program.keep_under c f (set panel) 0#usize w
/-- The round after which a reply stands. -/
def readyAt (u : Public) : Calls ℕ := fun c => (fun r => (r.val, c)) <$> Program.ready_public c u
/-- Turns to a slot, and marks bits that the caller reads. -/
def turnTo (s : ℕ) : Calls _root_.Unit := fun c => ((), ·) <$> Program.turn_to c (word s)
def output (w : Wire) : Calls _root_.Unit := fun c => ((), ·) <$> Program.output c w
/-- The forms a b + c, a, and the star of x on s plus c. -/
def product (a b : Wire) (c : Option Wire := none) : Form := ⟨vec [(a, b)], c, none⟩
def linear (a : Wire) : Form := ⟨vec [], some a, none⟩
def star (x s c : Wire) : Form := ⟨vec [], some c, some (x, s)⟩

end Refine.Frazil.Script
