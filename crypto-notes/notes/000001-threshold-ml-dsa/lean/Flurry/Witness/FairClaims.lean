import Flurry.Witness.Live
import Common.Tools.GaussPair
import Common.Tools.Given
/-! # An honest run in a setting that meets the premises of the bound

The setting of `Honest` has widths 0. Here pieces and nonces are Gaussians of widths (64, 13) and (16,000, 1,700), drawn again until
they lie in the boxes (1,000, 150) and (200,000, 20,000). The cut raises no mass by more than a factor `1 + 2^-77`, so the setting
meets `Fit`, `Keeps` and `Wide`, and the honest coordinator's session still signs with certainty (the limit of 55 hints apart).
The widths are not those of the specification's rows, and the peak and the budget are 2,402, so the key signs once. The run is
in the game with ideal set-up. -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
open scoped ENNReal

/-- A pair inside the box `b1`, `b2`. -/
def InBox (b1 b2 : ℕ) (x : Pair) : Prop := size x.1 ≤ b1 ∧ size x.2 ≤ b2
/-- The Gaussian pair of widths `s1`, `s2`, drawn again until it lies in the box. -/
def cut (s1 s2 : ℝ) (b1 b2 : ℕ) : PMF Pair := given (gauss₂ s1 s2) (InBox b1 b2)
/-- Two of three, with cut Gaussian pieces and nonces, 11 bits for a commitment, and peak and budget 2,402. -/
abbrev fair : Setting := group 2402 64 13 (cut 64 13 1000 150) fun _ => ⟨11, 2402, 50205, 16000, 1700, cut 16000 1700 200000 20000⟩
/-- The honest coordinator of `honest`, in any group of two of three. -/
def honestIn {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row} :
    Player (group P π1 π2 piece row) (Forgery (group P π1 π2 piece row)) := fun rho A =>
  let ask (x : Call (group P π1 π2 piece row)) : OptionT (Prog _ Call.Reply) x.Value := OptionT.mk (call x)
  (·.getD ⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], [], 0, fun _ => false⟩) <$> OptionT.run do
    let k ← keyRun ask rho A; ask (.vouch 0); ask (.vouch 1)
    pure ⟨k.r, ⟨rho, A, high k.t⟩, [0], ← signRun ask A k [0]⟩
/-- **An honest run in a setting that meets the premises.** The setting meets `Fit` at `2^-77`, `Keeps` at (25, 6) and `Wide`, and
the honest coordinator's run ends with certainty in a signature that passes `verify`, which both signers approved. -/
def FairRun : Prop := fair.Fit (1 / 2 ^ 77) ∧ fair.Keeps 25 6 ∧ fair.Wide ∧ odds (G := fair) honestIn Signed = 1
end Flurry.Wit
