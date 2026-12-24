import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Engine Top Caps)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal

theorem either {γ : Type} (P : γ → Prop) {c : Prop} [Decidable c] {a b : γ} (x : c → P a) (y : P b) : P (if c then a else b) := by
  split; exacts [x ‹_›, y]
end Graupel.Proof.Up.Held
