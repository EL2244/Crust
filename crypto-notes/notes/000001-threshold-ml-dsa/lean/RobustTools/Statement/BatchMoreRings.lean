import RobustTools.Statement.BatchFigures
import SeedEngine.MoreRings.Statement
/-! # Tools for robust signers on seeds: the bound at size with several further rings -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting

/-- **Batches at size,** as in `BatchesAtSize`, with up to eight further rings of `2²⁵⁶` residues or more, and also with no modulus. -/
def BatchesMoreRings : Prop := ∀ (G : Setting) [G.Chosen] [Subsingleton G.Entry] [Subsingleton G.Read] (E : Extra G), G.Ok →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → (∀ x y, X.parse x = some y → Extra.Robust y.prog) →
  ∀ l, G.Measured l → G.FewRings l univ → Fintype.card E.Salt = 2 ^ 256 → Fintype.card E.Seed = 2 ^ 256 → E.least = q ^ 11 →
  ∀ (α : Type) (A : Prog E.Call (Extra.Call.Ans E) α) (N : Extra.Counts), N.Bound A →
  let n : Committing.Counts := ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩
  (N.engine G).Capped X → N.roots ≤ 2 ^ 80 → E.commits.tries n ≤ 2 ^ 128 → E.commits.all n ≤ 2 ^ 161 →
  N.latches + Fintype.card G.H * N.readies ≤ 2 ^ 128 → statDist (E.real X A) (E.ideal X M A) < 1 / 2 ^ 120

end RobustTools
