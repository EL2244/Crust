import Sylvanite.Spec.Traced.Final.Traced
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Leak.Final.Dict
/-! The traces of the API over an oracle `O`, shown through the dictionary `δ`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Code
open Final Bridge Leak Leak.Of.sylvanite_core

variable [δ : Dict]

/-! The hash functions ask `O` and show `δ.d`. -/
noncomputable abbrev apiTraces (O : Bytes → Block) := tracesOn (.oracle O) δ.d
end Sylvanite.Impl.Code
