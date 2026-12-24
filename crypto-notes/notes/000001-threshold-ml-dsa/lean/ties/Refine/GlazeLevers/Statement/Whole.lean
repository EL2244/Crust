import Refine.GlazeLevers.Statement.Honest
import Refine.GlazeLevers.Statement.Weighed
/-! # The rounds of honest parties reach the record, and two facts under the chance of a lane

All claims are on the text. That products are true is a premise, pads are left out, and no chance is claimed. -/
noncomputable section
namespace Refine.GlazeLevers
open Finset
open Glaze (F Four Hash)
open _root_.Glaze.Lasting (root)

/-- The sum of the shares of n parties at place i. -/
def summed {n : ℕ} (x : Fin n → List F) (i : ℕ) : F := ∑ p, (x p)[i]!
/-- Each product holds, slot number by slot number, the product of its two samples. -/
def Layout.Multiplied (L : Layout) (x y : ℕ → F) : Prop :=
  ∀ p < L.products.length, ∀ i < 256, y (256 * p + i) = x (256 * L.products[p]!.1 + i) * x (256 * L.products[p]!.2 + i)
abbrev Layout.score (L : Layout) := GlazeLasting.Layout.score ⟨L.per, L.blocks, L.groups, L.chain, L.index, L.tree⟩
namespace Program
/-- One round: each party takes the sums of what all parties open. -/
def together {n : ℕ} (p : Fin n → Program) (i : Fin n) : Program :=
  (p i).take ((List.range ((p i).L.openings (p i).round)).map (summed fun j => (p j).next.getD []))
/-- **Start and R + 1 rounds end with E - u in the record.** The shares of n parties sum to true products, one party o adds the constants, and all start on the
sums of the squares. -/
def Joined : Prop := ∀ (L : Layout) far b n (x y : Fin n → List F) (o : Fin n) (p : Fin n → Program), L.Fits → L.Real → b < L.blocks →
  L.Multiplied (summed x) (summed y) → (∀ i, start L far b (x i) (y i) (i = o) ((L.squarePlaces b).map (summed y)) = .ok (p i)) →
  ∀ i, ∀ w < L.per, let k := b * L.per + w; let a (s : ℕ) := summed x (L.source k s)
    (together^[L.rounds + 1] p i).record.last L k = L.score far (fun s => root (a s ^ 2) = a s) - a L.squares
/-- **The spare sums are true** on such shares. -/
def Spared : Prop := ∀ (L : Layout) n (x y : Fin n → List F), L.Fits → L.Real → L.Multiplied (summed x) (summed y) → ∀ g < L.groups, ∀ l < 5,
  summed (fun i => L.spareSums (x i) (y i)) (5 * g + l) = ∑ i ∈ range L.squares, L.weight i * summed x (L.spare g l i) ^ 2 - summed x (L.spare g l L.squares)
/-- **With no error the record holds E - u.** No opened square is zero, and the errors of squares and openings that Lanes.Weighed names are zero. -/
def Errorless : Prop := ∀ (L : Layout) far (ρ : Record) k (a : ℕ → F), L.Fits → L.Real → (∀ s < L.sources, ρ.q L k s ≠ 0 ∧ ρ.q L k s - a s ^ 2 = 0) →
  (∀ j ≤ L.masks, ρ.t L k j - ∑ i ∈ range L.atoms, (L.formulas far (ρ.q L k) (ρ.t L k))[j]! i * L.truth a i = 0) →
  ρ.last L k = L.score far (fun i => root (ρ.q L k i) = L.truth a i) - a L.squares
end Program

namespace Lanes
/-- **True values pass each lane**: true squares, openings, differences and spare sums give the gap 0. -/
def Complete : Prop := ∀ (H : Hash) (L : Layout) far (ρ : Record) k group view y (x spare : List F) (lambda link : Four), L.Fits → L.Real →
  Lanes.of H L far ρ k group view = some y → (∀ s < L.sources, ρ.q L k s = x[L.source k s]! ^ 2) →
  (∀ j ≤ L.masks, ρ.t L k j = (Program.run L far (L.truth fun s => x[L.source k s]!) (ρ.q L k) (ρ.t L k))[j]!) →
  (∀ l < 5, spare[5 * group + l]! = ∑ i ∈ range L.squares, L.weight i * x[L.spare group l i]! ^ 2 - x[L.spare group l L.squares]!) →
  ∀ l < 5, ((y.claims L spare (y.shares L x) lambda link).map (·.gap x))[5 * L.squares + 4 + l]! = 0
/-- **psi'_s is w_s omega_s^2 plus a term that reads no word omega from s on**, and psi'_r for r < s reads none. This is a step of Lemma Y2 (c) in proofs/glaze-lasting-levers.md. psi'_s may be zero. -/
def Fixed : Prop := ∀ (L : Layout) (g w omega omega' : ℕ → F) s, (∀ r < s, omega r = omega' r) →
  L.reduced g w omega s - w s * omega s ^ 2 = L.reduced g w omega' s - w s * omega' s ^ 2 ∧ ∀ r < s, L.reduced g w omega r = L.reduced g w omega' r
/-- **pl is one to one**, so no two values of a lane have one number. On any df, the gap of a claim on a difference is the true difference less df. -/
def Fresh : Prop := (∀ (L : Layout) odd, ∀ s < L.squares, ∀ t < L.squares, L.place odd s = L.place odd t → s = t) ∧
  ∀ (y : Lanes) L (x spare df : List F) lambda link, ∀ i < (y.differences L).length, ((y.claims L spare df lambda link).map (·.gap x))[i]! = (y.shares L x)[i]! - df[i]!
end Lanes

end Refine.GlazeLevers
