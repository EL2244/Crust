import Graupel.Proof.WholeSplitPlan
noncomputable section
namespace Graupel.Proof
namespace Whole
namespace Routed
open Classical Function Common Graupel.Proof.Up
open Common (Game Layer)
open Common.Hop (val play)
open Graupel.Proof.Sign (Engine Caps)
open scoped ENNReal

abbrev Named := Unit × (Keyed' ⊕ Offsets.Cell 128)

abbrev Logged := List (Unit × Keyed' × Offsets.Cell 128)
end Routed
end Whole
end Graupel.Proof
