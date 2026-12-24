import Refine.GlazeLevers.Statement.Program
import Refine.GlazeLasting.Statement.Modelled
/-! # What the program means

Atoms and opened values are free here. Statement/Whole joins them to start, next, take and the record. No chance is claimed. -/
noncomputable section
namespace Refine.GlazeLevers.Program
open Glaze (F)
open _root_.Glaze.Lasting (root)

/-- All values that a coin opens, in their order. -/
def run (L : Layout) (far : ℕ) (a q t : ℕ → F) : List F := (List.range (L.rounds + 1)).flatMap (L.opens far a q t)
/-- **The formulas are those of the program.** Let all parties read the same opened values q and t. The shares that they open in a round sum to what the program
opens on the sums of their atoms, and on any atoms the program opens the values of the formulas. -/
def Linear : Prop := ∀ (L : Layout) far (q t : ℕ → F), L.Fits → L.Real →
  (∀ n (a : Fin n → ℕ → F) r j, ∑ i, (L.opens far (a i) q t r).getD j 0 = (L.opens far (∑ i, a i) q t r).getD j 0) ∧
  ∀ a : ℕ → F, run L far a q t = (L.formulas far q t).map fun f => ∑ i ∈ Finset.range L.atoms, f i * a i
/-- **The program computes the score of the lasting key.** Let the atoms hold 1, the true squares of the masks and the true crosses, let q be the true squares of
the sources, none zero, and let t be the values that the run opens. The last of them is E - u, where the bit of a source is 1 just if the source is the least
root of its square. -/
def Honest : Prop := ∀ (L : Layout) far (a q t : ℕ → F), L.Fits → L.Real → a L.one = 1 → (∀ m < L.masks, a (L.one + 1 + m) = a (L.sources + m) ^ 2) →
  (∀ x < L.crosses.length, a (L.crossed + x) = a L.crosses[x]!.1 * a L.crosses[x]!.2.1) → (∀ i < L.sources, a i ≠ 0 ∧ q i = a i ^ 2) →
  (∀ j ≤ L.masks, t j = (run L far a q t)[j]!) →
  t L.masks = GlazeLasting.Layout.score ⟨L.per, L.blocks, L.groups, L.chain, L.index, L.tree⟩ far (fun i => root (q i) = a i) - a L.squares

end Refine.GlazeLevers.Program
