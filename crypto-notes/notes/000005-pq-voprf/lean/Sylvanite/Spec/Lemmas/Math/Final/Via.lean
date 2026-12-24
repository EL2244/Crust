import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Math.Protocol.Bytes.Strings
/-! One random oracle on strings from which typed queries are read. -/
namespace Sylvanite.Final
open Bridge _root_.Sylvanite.Comp

variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R)
/-- One random oracle on strings; typed queries are read from it and count one each. -/
noncomputable abbrev romT : Model (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) :=
  (rom Bytes (RB Bytes Block)).via β.lower

end Sylvanite.Final
