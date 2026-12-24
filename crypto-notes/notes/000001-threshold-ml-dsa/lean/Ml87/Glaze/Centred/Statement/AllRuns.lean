import Ml87.Glaze.Centred.Statement.Joined
-- A copy of `Glaze.Centred.Statement.AllRuns` at the constants of ML-DSA-87.
/-! # The centred row under a generated key: the bound in numbers with no clause on runs

The win of `Statement/Rounds` counts only if the coins of at most `R` lists of round 1 opened, and `InNumbers` is read at this `R`. Here `R` is any number, however large, and the bound is read at
the cap `R₀` on the runs of one honest party. All else is `InNumbers`, with its limits. -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Named

/-- **The bound in numbers at `R₀`**, for each cap `R` in the win. At `R₀ = 2²⁰` the first term is `2⁻⁴³`. -/
def AllRuns : Prop := AtLists fun Γ D test => ∀ Qa Qs k qM, let n := Numbers.proved 1 Qa Qs k qM
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (keyed n).unnamed.total ≤ 2 ^ 128 → ∀ (π : Coined) [Inhabited π.sig.Sig] C (U : PieceSet Γ.ρ) Qr R R₀ [NeZero R₀] j cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → Counted A → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A' := unseeded₀ C (reduce r A)
  forgery r A ≤ R₀ / 2 ^ 63 + advantages r A m q + 1.0003 * (primitiveTerms C (client R₀ C n Qr R₀ A') +
    2 ^ (0.5 : ℝ) * R₀ * max (2⁻¹ ^ 192) (lattices U (forging C U n Qr R₀ R₀ j A') + 2⁻¹ ^ 199))

end Glaze.Game.Generated.Engined
