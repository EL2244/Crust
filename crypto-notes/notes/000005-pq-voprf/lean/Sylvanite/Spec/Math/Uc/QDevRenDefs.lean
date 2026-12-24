import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.Q1
import Sylvanite.Spec.Math.Quantum.Phys
/-! A decidable equality on `S.H.R1`, for renaming the inputs of H2 under the keys' ids. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf.Dev
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}

noncomputable instance : DecidableEq S.H.R1 := Classical.decEq _
end Sylvanite.Suite.QPrf.Dev
