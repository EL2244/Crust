import Glaze.Game.Statement.All
import Glaze.Game.Statement.Heavy
import Glaze.Game.Statement.KeyRate

/-! # Glaze: the bound for a named dealer and a written sampler of heavy draws

The claims of `Statement/Whole` and `Statement/All` for one setting on each row: the rotation and the steering of the specification, the dealer of
`Statement/KeyRate` on any list of signer sets, and the sampler of `Statement/Heavy`. No premise on the dealer, on heavy draws or on a figure is left.
The claims on the engine still ask that the signers' programs meet the table of precisions, which the programs of the code do if their starting values have 21 bits (`CodeMeets`).

What these files keep ideal stays ideal. Dealer and sampler compute with exact reals, and `Statement/Line` puts a program in the place of the sampler. The dealer
tries the specification's rule first and then further rules, and it makes none of the other refusals of section 5. Its weights differ from the specification's by up to 39% and leave nearly the same
variance. So no key of the crate is covered. At `T = N`, `Statement/KeyRateJoined` covers the specification's rule in real arithmetic, over ideal coins. The end problems are those that
`Statement/All` lists, with grid MLWE at deviations down to 7.1982 and 1.4666 on the eight rows with `T < N`. `Witness/WireSigns` shows a run on real messages that signs with a positive chance,
at exact draws. No run with the samplers is shown to sign. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- The setting of a row, for the list `L` of signer sets. -/
def Row.written (ρ : Row) (L : Finset (Party ρ) → Prop) : Setting :=
  ⟨ρ, .spec, ρ.dealer L, .spec ρ.T ρ.dev₂, Heavy.sampler ρ (2 ^ 19)⟩
/-- The proved figures with `1.55` in the place of `R`, a loop of `2¹⁶ - 2` rounds, and the counts. -/
def Numbers.proved (Qa Qs q qM : ℕ) : Numbers :=
  ⟨1.55, 1 + 0.274 / 2 ^ 72, 2⁻¹ ^ 212, 2⁻¹ ^ 165, 2⁻¹ ^ 185, 5975, Qa, Qs, 2 ^ 16 - 2, q, qM, 2⁻¹ ^ 272⟩
/-- A claim for each row, list of sets and counts within the caps. -/
def AtCounts (claim : Setting → Numbers → Prop) : Prop := ∀ ρ ∈ rows, ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 180 → claim (ρ.written L) (.proved Qa Qs q qM)

/-- **Over ideal coins, with exact draws.** The factor `2^0.47 · 1.55` is under `2^1.11`. -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j A)) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)
/-- **At `T < N` the same bound ends at MLWE with continuous errors.** -/
def ClosedContinuous : Prop := AtCounts fun Γ n => Γ.ρ.T < Γ.ρ.N → ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U (solver C n Qr U j A))
/-- **On the engine with real messages, with seeds and samplers.** The routine meets the table of precisions at `2^-44.25`, where Table 9 has `2⁻⁴⁴`. The printed
programs meet it if their series are sharp (`ProgramsMeet`). The samplers raise the factor on the lattice terms to at most `2^1.2`. The numbers `d` of deals and `r` of runs are free. The
term for deals falls under `2⁻⁶⁴` at `d = 43` and under `2⁻¹²⁸` at `d = 86`. `Statement/InNumbers` caps all counts. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey d n Qr) Φ) m q, P.Meets (2 ^ (-44.25 : ℝ)) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.25 : ℝ)))
    (n.inPrint Qr (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))
/-- **The same in print**, at the precision of Table 9 and 256 deals. The factor `2^0.56 · 1.55` is under `2^1.2`. `All.Figure` puts the terms outside the maximum that are no
advantages under `2⁻⁶³` at its caps, with `2¹²⁸` calls. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)

end Glaze.Game
