import Refine.LargeEngine.Statement.Check
/-! # Further claims on the check

The table of the polynomial of x is bound, and the premises of the check can be met. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

/-- **The table in poly.rs is the polynomial of x over the points.** The coordinates of an element give it back. -/
def Splits : Prop := ∀ ρ : Ring, ρ ≠ .Huge → ∀ y, joinOf ρ (tensor ρ (splitOf ρ y)) = y

/-- **The premises of the check can be met.** For each finished plan some points stand. Streams run dry on residues alone. -/
def CanCheck : Prop := Words64 → ∀ P, Formed P → (∃ (d : Slice base.Data) (pts : List Vector), AreData d.val pts ∧ Stands P pts) ∧
  ∀ pts me g, ((∀ T ∈ P.tests.val, T.ring ≠ .Q) → (Proving.start P pts me g).isSome ∧ (formPoints P pts me g).isSome) ∧
    ∀ (c : Proving) l v, (∀ r ∈ c, r.ring ≠ .Q) → (c.takeLevel P pts me l g v).isSome

end Refine.LargeEngine
