import Glaze.Game.Statement.Streams
import Glaze.Game.Quantum.At228.Statement.Closed
import Glaze.Game.Quantum.At228.Statement.Fixed
import Glaze.Game.Statement.InNumbers

/-! # Glaze: the bound in numbers, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/InNumbers`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. `Statement/Parted` has no form at this set. So each solver draws about `2³³` entries for a call of `G`, and the lattice terms have content only at fewer calls of `G` than the cap, under about `2¹⁶⁰` by estimate. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (root setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- **The bound in numbers.** At `q + 2²³ (qM + 1) + 2¹⁷ Qa ≤ 2¹²⁸` for `q` calls of Glaze's oracles and `qM` other moves, `2⁷²` attempts and messages, `2⁶⁴` answered blocks, runs and first steps of pools, `2¹⁸⁰` calls of `G`, 256 deals
and tags of 256 bits. The factor is under `2^1.2`. -/
def InNumbers : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let D : Draws Γ.ρ Γ.R := (programs ρ (.printed ρ reciprocal root)).draws
  ∀ oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model D oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := solver C n Qr U j ((Draws.recast D) (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ 2⁻¹ ^ 65 + engineAdvantages r A m q + 1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (2 ^ 128 + 2 ^ 94)

end Glaze.Game.At228
