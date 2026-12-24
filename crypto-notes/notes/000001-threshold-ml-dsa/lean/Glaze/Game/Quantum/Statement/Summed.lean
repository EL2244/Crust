import Glaze.Game.Quantum.Statement.OnNetwork

/-! # The figures of the joined bound: one sum with the heavy draws inside, and the edges

The sums in `InFigures` leave out the remainder `spill` of the heavy draws. Here it is capped at `2⁻²⁷²`, the value of the written sampler, and added to the sum, for classical calls
of the engine's oracle `G` and for the engine's own network. `Statement/ShortCounts` has the sum for calls of `G` in superposition. The cross term stays in view. The witnesses for `Statement/Joined` and `Statement/OnNetwork` meet this cap. All limits and costs that these files list hold here, and the dealer, the sampler of heavy draws and `R` stay premises. The other claims are
arithmetic, and they show where the figures at 192 bits have no content. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine

/-- The root of the advantage `x` at the end, with its factor. -/
def advantageRoot (n : Numbers) (x : ℝ) : ℝ := √(2 ^ (0.56 : ℝ) * n.R * x)
/-- A bound on `p`: the advantages `s` against the engine, the square of the root `z`, its cross term with the root `c`, and the sum `e + 2⁻¹⁰⁰` of all terms that hold no advantage. -/
def Summed (p s z c e : ℝ) : Prop := p ≤ s + 1.0003 * (z ^ 2 + 2 * c * z) + (e + 2⁻¹ ^ 100)
/-- **On real messages**, up to `2⁹⁶` queries in `2⁶⁴` layers, with classical calls of `G`. -/
def SecureSummed : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => k = 256 → P.Meets (2⁻¹ ^ 44) →
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → n.spill ≤ 2⁻¹ ^ 272 → q ≤ 2 ^ 96 → let A := 𝒜.plays ν
  Summed (OnWire.forgery r A) (engineAdvantages r A m g)
    (advantageRoot n (hardness U (wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (𝒜.bared r ν) (2 * l)))) (1.32 / 2 ^ 15) (2 ^ (-29.2 : ℝ))
/-- **On the engine's own network**, at the same counts. -/
def NetSummed : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => k = 256 → P.Meets (2⁻¹ ^ 44) → NetSized Γ n Qr r d h l →
  n.spill ≤ 2⁻¹ ^ 272 → q ≤ 2 ^ 96 → let A := 𝒜.plays ν
  Summed (OnEngine.forgery r A) (netAdvantages r A)
    (advantageRoot n (hardness U (wholeForger n Qr C U j (𝒜.baredLaw r ν) (𝒜.bared r ν) (2 * l)))) (1.32 / 2 ^ 15) (2 ^ (-29.2 : ℝ))

/-- **A remainder of `2⁻⁷²` voids the figures** at `2⁷²` attempts. `Sized` allows it. -/
def SpillVoid : Prop := ∀ (n : Numbers) (x : ℝ), 0 ≤ x → 1 ≤ n.R → n.Qa = 2 ^ 72 → 2⁻¹ ^ 72 ≤ n.spill → 1 ≤ keyRoot n x
/-- **From `2¹²⁵` queries on, the three lines of `InFigures` say no more than `p ≤ s + 1`.** -/
def FiguresEmpty : Prop := ∀ (n : Numbers) (N q d h l : ℕ) (p s y : ℝ), 0 ≤ y → 2 ^ 125 ≤ q → p ≤ s + 1 → InFigures q d h p s y (argumentRoot n N q d h l)
/-- **The void starts before the two lines of `JoinedVoid`.** The argument's roots pass 1 at `2¹²⁴` queries in `2⁶⁴` layers, and at `3 · 2¹²³` classical calls with no query. -/
def EarlyVoid : Prop := ∀ m cap : ℕ, 1 ≤ proofRoot (2 ^ 124) (2 ^ 64) 0 m cap + √(proofPlain (2 ^ 124) (2 ^ 64) 0 m cap) ∧ 1 ≤ proofPlain 0 0 (3 * 2 ^ 123) m cap
/-- **The split has a cross term.** At the caps of the second line of `InFigures` it is at least `2⁻²⁵`, at each advantage. -/
def SplitCross : Prop := ∀ (n : Numbers) (N h l : ℕ) (y : ℝ), 0 ≤ y → 1 / 2 ^ 25 ≤ 2 * (77 / 2 ^ 32) * (y + argumentRoot n N (2 ^ 128) (2 ^ 64) h l)
/-- **With no deal the bound is void.** The control that wins the joined game has no deal. -/
def NoDealVoid : Prop := ∀ (Γ : Setting) C n Qr e q d h l x, 1 ≤ joinedBound Γ C n Qr 0 e q d h l x

end Glaze.Game.Quantum
