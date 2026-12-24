import Refine.NunatakCores.Statement.Profile
import MoulinCores.Statement.Lift
/-! # The chains are those of the model of cores

MoulinCores.Engine models the adders of a batch on values. Lemma 3 of proofs/cores.md (InRange) is proved there for four top digits under
Engine.Ok, which the blocks of the coarse form meet. For nonces and for blocks of the exact form the code tests with a lower range
that is 16 smaller. Refine.NunatakCores.Modelled carries the ranges to the line of each place. -/
namespace Refine.NunatakCores
open _root_.MoulinCores (Engine)

/-- The engine e adds along the chain c. -/
def ReadsAs (e : Engine) (c : Adds) : Prop :=
  e.dealers = c.D ∧ e.inner = c.inner.map (·.map term) ∧ List.ofFn e.last = c.lines.map (·.map term)

/-- **The matrix, n_c and the ranges of a profile are those of the model, and E keeps its rank modulo q after any f columns are removed.** The
model's lower range holds the 16 of the coarse form. -/
def Modelled : Prop := ∀ p, Cores p → ∀ e : Engine, ReadsAs e (chain p) → e.f = p.f.val →
  (∀ bad : Finset (Fin e.dealers), bad.card ≤ e.f → ∃ c, e.Spans bad c) ∧ ∀ l : Fin e.lines,
    List.ofFn (e.matrix l) = (chain p).row l ∧ e.lost l = (chain p).lost l ∧
    (Row p ∧ e.b = p.nonce_digits.val ∨ e.b = p.block_digits.val →
      (e.below l : ℤ) = ((chain p).kappas l e.b).1 + 16 ∧ (e.above l : ℤ) = ((chain p).kappas l e.b).2)

/-- **Blocks of the coarse form meet the premises of Lemma 3 of proofs/cores.md**, with the ranges that the code tests. -/
def CoarseOk : Prop := ∀ p, Row p → p.form = .Coarse → ∀ e : Engine, ReadsAs e (chain p) → e.f = p.f.val → e.b = p.block_digits.val →
  e.cuts.sum = p.middle.val → e.Ok p.cell_bits.val (p.middle.val + 4) ∧
    ∀ l : Fin e.lines, (e.below l : ℤ) = (onLine p l).block.1 ∧ (e.above l : ℤ) = (onLine p l).block.2

end Refine.NunatakCores
