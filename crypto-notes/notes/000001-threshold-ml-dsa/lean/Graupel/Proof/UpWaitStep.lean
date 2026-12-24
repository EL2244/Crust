import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Up.Wait
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal
variable {E : Engine} {C : Caps}

abbrev lowCell (c : Cell (seals C E)) : Prog _ (Low (seals C E)) (Value (seals C E)) :=
  (factored _ c).via fun z => call (Sum.inr z)
abbrev Streams (C : Caps) (E : Engine) := Handle (seals C E) → Option (Dig × Rounded)

theorem handle_kind {k r} {h : Handle (seals C E)} (e : handle k r = some h) : h.1 = k := by
  unfold handle at e; split_ifs at e; cases e; rfl
end Graupel.Proof.Up.Wait
