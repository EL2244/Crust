import Glaze.Game.Statement.LineBits
import Glaze.Game.Statement.Capped

/-! # Glaze: at most 36 heavy draws, each by a program

The bounds over ideal coins and in numbers, for the solver of `Statement/Capped` with the programs of `Statement/Line` and `LineBits`. A run makes at most 36 heavy draws
(`Capped.AtMost`), and `EachDraw` bounds the steps of each in the bits of its input. At entries under `2⁴³`, which a run meets by reading and by no claim, they take at most
`36 (2⁸⁰ + 2⁵⁷) < 2^85.2` steps in sum with exact draws below a bound, and `2^95.2` on fair bits.

These figures are not the overhead of the reductions, whose other work is not counted and is larger at the caps. There a solver makes up to `2⁹⁴` further calls of the hash, and it draws
`2²¹³` entries for the calls of `G`, where the lattice terms have no content. The limits of `Statement/Closed` and `InNumbers` hold here. At `T < N` these bounds end at MLWE on a grid. -/
noncomputable section
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
open Finset hiding image

section
variable (Γ : Setting) (n : Numbers)
def CappedOverCoins : Prop := ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A → let B := Capped.solver 36 C n Qr U j A
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U B + 2⁻¹ ^ 210) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)
def CappedInNumbers : Prop := ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
  MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := Capped.solver 36 C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199 + 2⁻¹ ^ 210)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)
end
variable (E : Cost.Library) (ρ : Row) (M : Cost.Code)
/-- On each heavy draw of the forger with the cap, the program takes at most `T` steps beside `2³⁸` for each bit of the input. -/
def EachDraw (T : ℕ) : Prop := ∀ L K n C (U : PieceSet ρ) j A o k, Only (fun x => ∀ w, x = .inr w → let S := w.1.1.1
  ∀ r ∈ (ran E M (S ∩ U.1) w.2.1 w.2.2 #(S \ U.1)).support, r.2 ≤ T + 2 ^ 38 * (input (S ∩ U.1) w.2.1 w.2.2 #(S \ U.1)).size)
  (Capped.counted (Γ := coded E ρ L M) K n C U j A o k)
def WithCap : Prop := ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := coded E ρ L M; let n := Numbers.proved Qa Qs q qM; n.total ≤ 2 ^ 180 → CappedOverCoins Γ n ∧ CappedInNumbers Γ n
/-- **The cap costs `2⁻²¹⁰` beside the lattice problems**, at each program of `Programs`. -/
def ClosesCapped : Prop := ∀ ρ ∈ rows, ∀ M, IsSampler ρ M → EachDraw coins ρ M (2 ^ 80) ∧ WithCap coins ρ M
/-- **The same on fair bits**, for some program. -/
def BitsCapped : Prop := ∀ ρ ∈ rows, ∃ M, TakesOnBits ρ (Drawn ρ) M (2 ^ 90) (2 ^ 38) ∧ EachDraw bits ρ M (2 ^ 90) ∧ WithCap bits ρ M

end Glaze.Game.Line
