import Refine.SeedEngine.Statement.Name
import Rust.Yedoma.Funs
/-! # Steps, words and the form of the claims

The specification of specs/yedoma.md is written as steps on a state. A step gives none where a call below it panics or does
not return, where a number passes its cap, or where the text would read what is not there. Each part has two claims. The code
*follows* the step: wherever the step returns, the code returns the same. And the step *returns* on all bytes, under named laws. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical

/-- A step on a state of type σ. -/
abbrev Does (σ : Type) := StateT σ Option
/-- The value of a call that returns. -/
def returns {α : Type} (r : Result α) : Option α := if h : ∃ a, r = .ok a then some h.choose else none
/-- The step goes on only if p holds. -/
def need {σ : Type} (p : Prop) : Does σ Unit := fun s => if p then some ((), s) else none
/-- Entry i of a list, if it has one. -/
def entry {σ α : Type} (l : List α) (i : ℕ) : Does σ α := fun s => l[i]?.map (·, s)
/-- The caps on lanes and lengths of lists, on rounds, and on the size of one program. -/
def lanes : ℕ := 2 ^ 24
def late : ℕ := 2 ^ 28
def room : ℕ := 2 ^ 30 - 64

/-- A number as a word, and a list as a vector or slice. -/
def word (n : ℕ) : Usize := ⟨.ofNat _ n⟩
def signed (z : ℤ) : Isize := ⟨.ofInt _ z⟩
def word32 (n : ℕ) : U32 := ⟨.ofNat _ n⟩
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
def slice {α : Type} (l : List α) : Slice α := if h : l.length ≤ Usize.max then .from l h else .from [] (by simp)
/-- The n words of 64 bits whose bit i is f i. -/
def packed (n : ℕ) (f : ℕ → Bool) : List U64 :=
  (List.range n).map fun w => ⟨.ofNat _ (∑ i ∈ Finset.range 64, (f (64 * w + i)).toNat * 2 ^ i)⟩
/-- The members of a set, rising, and their number. -/
def listed (U : U32) : List ℕ := (List.range 32).filter U.val.testBit
def card (U : U32) : ℕ := (listed U).length
/-- The set with these members. -/
def setOf (l : List ℕ) : U32 := word32 (l.foldr (fun j U => 2 ^ j ||| U) 0)
/-- The size members of a set from member number turn on, in a circle, and the panel that they form. -/
def inTurn (U : U32) (turn size : ℕ) : List ℕ := (List.range size).map fun i => (listed U)[(turn + i) % card U]!
def panel (U : U32) (turn size : ℕ) : U32 := setOf (inTurn U turn size)

/-- Wherever the step x returns, the call returns with a result that stands in rel and a state that stands in R. -/
def Follows {α β σ τ : Type} (call : Result (α × σ)) (x : Option (β × τ)) (rel : α → β → Prop) (R : σ → τ → Prop) : Prop :=
  ∀ b t, x = some (b, t) → call ⦃ a s => rel a b ∧ R s t ⦄
/-- The same for a call that gives a state alone, and for one that gives a value alone. -/
def Moves {σ τ : Type} (call : Result σ) (x : Option (Unit × τ)) (R : σ → τ → Prop) : Prop := ∀ t, x = some ((), t) → call ⦃ s => R s t ⦄
def Tells {α β : Type} (call : Result α) (x : Option β) (rel : α → β → Prop) : Prop := ∀ b, x = some b → call ⦃ a => rel a b ⦄

end Refine.Yedoma
