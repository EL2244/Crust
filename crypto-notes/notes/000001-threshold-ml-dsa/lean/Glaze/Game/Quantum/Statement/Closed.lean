import Glaze.Game.Quantum.Statement.ShortCounts
import Glaze.Game.Statement.ClosedCode

/-! # `G` in superposition: the sum with a named dealer, a written sampler and the programs of the code

`ShortSummed` in the setting of `Glaze/Game/Statement/Closed`: the rotation and the steering of the specification, the dealer of `Statement/KeyRate` on any list of signer sets, the sampler of
`Statement/Heavy`, and the printed programs with their series. Beside the caps, the counts and `C ⊆ U`, the one premise is `Starts`. The dealer is not the specification's, and all limits
and uncounted costs of `Statement/ShortAnswers` stay. The figure is no level of security. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine
open MoulinUnaided.EngineWire (Suite)

/-- **All choices made.** At `2⁹⁶` queries in `2⁶⁴` layers, `h + 520 l ≤ 2⁹⁶` for `h` classical calls and `l` other moves, `2⁷²` attempts, moves and messages, `2⁶⁴` answered blocks,
runs and first steps of pools, 256 deals and tags of 256 bits. The root of the lattice terms reads `2^0.56 · 1.55`, which is under `2^1.2`. -/
def ClosedSummed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs 0 0; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
    (𝒜 : Networked (All.model P.draws oneKey 256 n Qr) Φ V) q d h l m, C ⊆ U.1 → AllCounts 𝒜 q d h l → Mailed (Networked.plays 𝒜 ν) m →
  q ≤ 2 ^ 96 → d ≤ 2 ^ 64 → h + 520 * l ≤ 2 ^ 96 → l ≤ 2 ^ 72 → m ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A := Networked.plays 𝒜 ν
  Summed (OnWire.forgery r A) (allAdvantages r A)
    (advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (1.32 / 2 ^ 15) (2 ^ (-29.2 : ℝ))

end Glaze.Game.Quantum.Tossing
