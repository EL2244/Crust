import Block.Engine.Statement.Program
/-! # Key sessions at the two sizes of the engine

Moulin.Engine counts up to 176 ciphertexts and 192 pairs, and MoulinBlock.Engine up to 656 and 728. A key session stays
within the smaller counts, so its values at the larger counts narrow to values at the smaller ones. -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open _root_.MoulinBlock.Engine
variable {G : Setup}

/-- A ciphertext, a pair and a slot keep their numbers. -/
def upCt (k : Fin 176) : Fin 656 := k.castLE (by decide)
def upPair (p : Fin 192) : Fin 728 := p.castLE (by decide)
def upSpot (x : Moulin.Engine.Spot) : Spot := (upCt x.1, x.2)
def upVar : Moulin.Engine.Var → Var := Sum.map upSpot fun x => (upPair x.1, x.2)
/-- A form on the smaller range of slots, and a task. -/
def narrowForm (f : Form) : Moulin.Engine.Form := (f.1 ∘ upVar, f.2)
def narrowTask (t : Task G) : Moulin.Engine.Task G := match t.kind with
  | .make ρ => ⟨.make ρ⟩ | .batch S home no K => ⟨.batch S home no K⟩ | .hand S home no ρ => ⟨.hand S home no ρ⟩
/-- The layout L takes the constants of shorter sessions, and has the ciphertexts, the pairs, the dealt slots and the slots
opened at once of L₀. -/
structure Alike (L : Layout G) (L₀ : Moulin.Engine.Layout G) : Prop where
  short : L.block = false
  cts : L.cts = L₀.cts ∧ L₀.cts ≤ 176
  pairs : L.pairs = L₀.pairs.map (Prod.map upCt upCt) ∧ L₀.pairs.length ≤ 192
  base : L.base = upSpot ∘ L₀.base
  shown : ∀ p c, L.shown p c ↔ ∃ p₀, upPair p₀ = p ∧ L₀.shown p₀ c
end Refine.MoulinBlock.Shorter
