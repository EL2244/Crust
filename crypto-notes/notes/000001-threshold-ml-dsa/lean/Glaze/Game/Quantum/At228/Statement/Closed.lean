import Glaze.Game.Quantum.At228.Statement.All
import Glaze.Game.Statement.Heavy
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Statement.KeyRate
import Glaze.Game.Statement.Closed

/-! # Glaze with a named dealer and a written sampler, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Closed`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. `Statement/Parted` has no form at this set. So each solver draws about `2³³` entries for a call of `G`, and the lattice terms have content only at fewer calls of `G` than the cap, under about `2¹⁶⁰` by estimate. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- **Over ideal coins, with exact draws.** The factor `2^0.47 · 1.55` is under `2^1.11`. -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ Numbers.inPrint n Qr (hardness U (solver C n Qr U j A)) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)
/-- **At `T < N` the same bound ends at MLWE with continuous errors.** -/
def ClosedContinuous : Prop := AtCounts fun Γ n => Γ.ρ.T < Γ.ρ.N → ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ Numbers.inPrint n Qr (hardnessContinuous U (solver C n Qr U j A))
/-- **On the engine with real messages, with seeds and samplers.** The routine meets the table of precisions at `2^-44.25`, where Table 9 of proofs/glaze.md has `2⁻⁴⁴`. The printed
programs meet it if their series are sharp (`ProgramsMeet`). The samplers raise the factor on the lattice terms to at most `2^1.2`. The numbers `d` of deals and `r` of runs are free. The
term for deals falls under `2⁻⁶⁴` at `d = 43` and under `2⁻¹²⁸` at `d = 86`. `Statement/InNumbers` caps all counts. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey d n Qr) Φ) m q, P.Meets (2 ^ (-44.25 : ℝ)) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.25 : ℝ)))
    (Numbers.inPrint n Qr (hardness U (solver C n Qr U j ((Draws.recast P.draws) (All.unseeded C (OnWire.reduce r A)))))))
/-- **The same in print**, at the precision of Table 9 and 256 deals. The factor `2^0.56 · 1.55` is under `2^1.2`. `All.Figure` puts the terms outside the maximum that are no
advantages under `2⁻⁶⁵` at its caps, with `2¹²⁸` calls. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j ((Draws.recast P.draws) (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)

end Glaze.Game.At228
