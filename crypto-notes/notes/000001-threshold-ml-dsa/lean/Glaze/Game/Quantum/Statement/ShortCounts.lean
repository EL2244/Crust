import Glaze.Game.Quantum.Statement.ShortAnswers
import Glaze.Game.Quantum.Statement.Stores
import Glaze.Game.Quantum.Statement.Summed

/-! # `G` in superposition: one sum, and the databases of the circuits on points

The game, the adversary and the circuits are those of `Statement/ShortAnswers`, with all its limits. `ShortSummed` adds the remainder `spill` of the heavy draws to the sum, as
`Statement/Summed` does for classical calls of `G`. The other claims are `Measures`, `Stores` and `ClerkCosts` for the adversary on points, at `h + 520 l` classical calls and `2 l` moves. These
three take one call a slot. Here a slot makes one query of a database or at most two other calls.

The circuits that `ShortSolvers` names run `stacked` once. It is `probing` with the database of the argument inside (`measuring`), and then `atDesk` with that of the pool. The two equations
on trees say so, and they hold by definition. The counts hold on all branches. They count queries and measurements, and not their time, memory or depth. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine

/-- **One sum on real messages**, up to `2⁹⁶` queries in `2⁶⁴` layers and `h + 520 l ≤ 2⁹⁶`, where calls of `G` count in `q` and `h`. The figure is the one at the cap, and it
stands for each `q` below it. The claim folds the third line of `InFigures` alone, and not the first, which follows the counts. -/
def ShortSummed : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => k = 256 → P.Meets (2⁻¹ ^ 44) →
  Sized Γ n (Fintype.card Φ.Tag) Qr r d (h + 520 * l) l m 0 → n.spill ≤ 2⁻¹ ^ 272 → q ≤ 2 ^ 96 → let A := 𝒜.plays ν
  Summed (OnWire.forgery r A) (allAdvantages r A)
    (advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (1.32 / 2 ^ 15) (2 ^ (-29.2 : ℝ))
/-- **The measurements of the argument's database**, at most `2³⁴ l`. -/
def ShortMeasures : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr _ r _ _ _ _ ν 𝒜 q d _ l _ => Γ.ρ ∈ rows → ∀ x,
  let t := probing C n.Qa n.Qs Qr (strippedShort r 𝒜 ν) x
  (measuring C n.Qa n.Qs Qr (strippedShort r 𝒜 ν)).tree x = Extract.compress mark t ∅ ∧
    t.Caps (· matches .extract _) (Extract.Slot (Sum.elim Move.isOracle fun _ => true) 2) q d (extractions (2 ^ 6 * l))
/-- **Its classical queries too**, for at most `2⁷²` attempts. -/
def ShortStores : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr _ r _ _ _ _ ν 𝒜 q d h l _ => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 → ∀ x,
  Extract.Fits (Sum.elim Move.isOracle fun _ => true) 2 q d (h + 520 * l + 2 ^ 28 * l) (extractions (2 ^ 6 * l)) (probing C n.Qa n.Qs Qr (strippedShort r 𝒜 ν) x)
/-- **The clerk and the pool's database**, around an adversary with `h'` classical calls and `M` moves over the board. The count of classical calls that slots may also make is doubled, and all
other counts are those of `ClerkCosts`. -/
def ShortClerk : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr _ r _ _ _ _ ν 𝒜 q d h l _ => Γ.ρ ∈ rows →
  let 𝒞 := measuring C n.Qa n.Qs Qr (strippedShort r 𝒜 ν); let ℬ := stacked n Qr C (strippedShort r 𝒜 ν); let h' := h + 520 * l + 2 ^ 22 * l; let M := 2 ^ 6 * l
  ℬ.Caps slotCall 2 q d (2 * poolReads h' M) ∧ ∀ x, Law.Calls deskCall (ℬ.tree x).skel (2 ^ 25 * M) ∧
    Law.Calls (Sum.elim (!·.isOracle) fun _ => false) (ℬ.tree x).skel M ∧ ℬ.tree x = Extract.compress mark₂ (atDesk C 𝒞 x) ∅ ∧
    Extract.Fits slotCall 2 q d (h' + 20 * (M + 1)) (40 * (M + 1)) (atDesk C 𝒞 x)

end Glaze.Game.Quantum.Tossing
