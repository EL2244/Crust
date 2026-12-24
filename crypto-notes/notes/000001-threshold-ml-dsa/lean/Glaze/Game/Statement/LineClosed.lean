import Glaze.Game.Statement.Line
import Glaze.Game.Statement.InNumbers

/-! # Glaze: the closed bounds, with heavy draws by a program

The four claims of `Statement/Closed` are written here for any setting and numbers (`Copied`), beside the bound of `Statement/InNumbers` for all routines that meet
Table 9. They hold at the program of `Statement/Line` with the same numbers. They use its cover alone, and no claim puts steps on a solver.
The limits of both files hold here, the paragraph on work in `Statement/InNumbers` among them. -/
noncomputable section
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

section
variable (Γ : Setting) (n : Numbers)
def OverCoins : Prop := ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j A)) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j A o k) (n.total + 2 ^ 22 * n.Qa)
def ContinuousEnd : Prop := Γ.ρ.T < Γ.ρ.N → ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U (solver C n Qr U j A))
def AllParts : Prop := ∀ (P : Routine Γ.ρ Γ.R) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey d n Qr) Φ) m q, P.Meets (2 ^ (-44.25 : ℝ)) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.25 : ℝ)))
    (n.inPrint Qr (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))))))
def AllPrinted : Prop := ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  let B := solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n 256 Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)
def AllInNumbers : Prop := ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q + 1.0003 * (2 ^ (0.56 : ℝ) * 1.55 *
    max (2⁻¹ ^ 192) (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))) + 2⁻¹ ^ 199))
end
/-- An equality of true propositions states nothing by its type. The evidence that the words agree is its proof, which is by unfolding alone. -/
def Copied : Prop := Closed = AtCounts OverCoins ∧ ClosedContinuous = AtCounts ContinuousEnd ∧ ClosedAll = AtCounts AllParts ∧
  ClosedPrinted = AtCounts AllPrinted

/-- The setting with the program `M` is specified, and the bounds hold for it. -/
def Serving (E : Cost.Library) (ρ : Row) (M : Cost.Code) : Prop :=
  ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → let Γ := coded E ρ L M; let n := Numbers.proved Qa Qs q qM
    n.total ≤ 2 ^ 180 → (∃ r ≤ 1.55, Γ.Specified { n with R := r }) ∧
      OverCoins Γ n ∧ ContinuousEnd Γ n ∧ AllParts Γ n ∧ AllPrinted Γ n ∧ AllInNumbers Γ n
/-- **The closed bounds hold with heavy draws by a program.** -/
def Closes : Prop := ∀ ρ ∈ rows, ∃ M, IsSampler ρ M ∧ Serving coins ρ M

end Glaze.Game.Line
