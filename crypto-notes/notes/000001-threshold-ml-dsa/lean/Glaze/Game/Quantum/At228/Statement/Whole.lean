import Glaze.Game.Quantum.At228.Statement.Seeded
import Glaze.Game.Statement.Figures
import Glaze.Game.Statement.Whole

/-! # Glaze: the three layers and the figures, joined, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Whole`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- **Unforgeability.** `Q` bounds the calls of the hash and of the oracles of sessions in the whole run. -/
def Unforgeable : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **The bound in print.** The first term is that of the argument, the second that of the check of links, and the third that of failed
honest proofs. At `Qr = 2⁶⁴` and `Qa = 2⁷²` the second and third are `2^-66.7` and `2⁻⁹⁰`. -/
def Printed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- The same bound, where `x` stands for the advantages at the end. -/
def Numbers.inPrint (n : Numbers) (Qr : ℕ) (x : ℝ) : ℝ := n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 +
  2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **At `T < N` the bound also ends at MLWE with continuous errors.** -/
def PrintedContinuous : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  advantage₃ C n Qr A ≤ Numbers.inPrint n Qr (hardnessContinuous U
    (forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))))
/-- **With the dealer's seeds**, at the rotation and the rules of the specification. -/
def PrintedSeeded : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) heavy, let Γ : Setting := ⟨ρ, .spec, Δ, .spec ρ.T ρ.dev₂, heavy⟩
  ∀ oneKey D (C : Finset (Party ρ)) (n : Numbers) Qr (U : PieceSet ρ) j (A : Adversary (scheme₄ Γ oneKey D) _),
  Δ.Sound n.R → CoversUpTo n.Z n.spill heavy → n.extracted.realized.AtCaps → C ⊆ U.1 → Counted₄ n A → n.total ≤ 2 ^ 180 →
  advantage₄ C n Qr A ≤ seedLoss n D ρ.N + Numbers.inPrint n Qr (hardness (Γ := Γ) U
    (forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (unseeded C A)))))

end Glaze.Game.At228
