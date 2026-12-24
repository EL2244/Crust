import MoulinTracked.Signer.Statement
/-! # The kit for up to 128 signers

Lines in 18 directions at the scales 6 and 24. The nonce and the thresholds of the noise are those of `MoulinTracked.Signer.lines18`, the window
follows the larger scales, and the lifts and dithers are those of the standard key's row for 41 to 128 signers. -/
noncomputable section
namespace Block
open Moulin MoulinTracked.Signer

@[reducible] def wide18 : Kit :=
  { lines18 with size := .large, lo := 1616696263796, hi := 10192341052131, d₁ := Row.large.d₁, d₂ := Row.large.d₂ }
/-- **The ideal signer at this kit**, when the drawn blocks hold at most `2^60` or `2^64` attempts, of which at most `2^60` are opened. -/
def WideSigner : Prop := letI := wide18
  Holds (Within (2 ^ 60)) (fun _ => ⟨1424, 1.071, 1 / 2 ^ 128⟩) ∧ Holds (Within (2 ^ 64)) fun _ => ⟨480, 1.339, 1 / 2 ^ 130⟩
end Block
