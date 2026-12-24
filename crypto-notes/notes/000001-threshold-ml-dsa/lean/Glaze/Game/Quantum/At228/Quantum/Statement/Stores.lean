import Glaze.Game.Quantum.At228.Quantum.Statement.Argument

/-! # Glaze's argument: what the reduction asks of its database, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/Stores`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal extractions)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum
open Common hiding Vec
open Common.Threshold _root_.Quantum

/-- **The queries and measurements of the reduction**, on all branches, for at most `2⁷²` attempts. A move costs at most `2²⁷` classical queries of the database, nearly all
for the trees of a pool. This is more than `digestReads`, which holds on answers in the support and pays for each attempt once. -/
def Stores : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (Z : Type) (V : Z → Type) (𝒜 : Quantal (scheme₃ Γ) V) (q d h M : ℕ),
  Γ.ρ ∈ rows → Qa ≤ 2 ^ 72 → 𝒜.Counts q d h M → ∀ x,
    Extract.Fits (Sum.elim Move.isOracle fun _ => true) 1 q d (h + 2 ^ 27 * M) (extractions (2 ^ 5 * M)) (probing C Qa Qs Qr 𝒜 x)

end Glaze.Game.At228.Quantum
