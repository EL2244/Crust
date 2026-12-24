import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Math.Nizk.RomZkDefs
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Bridge
/-! Strings and typed queries of a seeding, as independent oracles. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Bridge
variable {S : Suite} (Z : Seeding S) {Bq A : Type}

/-- Strings and typed queries, as independent oracles. -/
abbrev BR (Bq A : Type) : Bq ⊕ Z.Q → Type := SumR (RB Bq A) Z.R

end Sylvanite.Seeding
