import Rime.Mldsa87.Masked.Proof.NumCertHigh
import Rime.Mldsa87.Proof.HashBytes.GameSpec
/-! # Rime at ML-DSA-87: the wire of the option of fewer attempts

The claims on forgery of suites 3, 4 and 6 at the rows of the table stand at each row of allowed and for each wire. A row is allowed if it is a listed row whose
K is kept or lowered to a K' above T (Rime.Mldsa87.Model.FewerAttempts). This file defines the wire of the option and holds no claim, so it does not say that
this wire meets the premises on wires, or that two such descriptions differ if their K differ. K' is fixed with the row before the game starts, as T and N are.
An adversary that picks K' later costs a sum over its choices, which no claim states. One seed under two values of K serves two descriptions and is
outside the games. No premise ties the suite byte, the number in the description and the row. Suites 8 and 12, and the rows of suite 4 above five parties, have no claim. -/
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Fewer
open Shared.Games Rime.Mldsa87.Encoding
/-- The wire of the option at a row: 32 more in the suite's byte, and the row's K in the description. -/
def option {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) : Wire (Masked.setting ρ W) :=
  { w with suite := w.suite + 32, attempts := some ρ.K }
end Rime.Mldsa87.MaskedForm.Fewer
