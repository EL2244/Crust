import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelped.Statement.HandOff
/-! # The circuit that prepares attempts

The program `Attempts` asks, on any opened lanes, the shows of the model's circuit at the point of its view, pair by pair, and leaves the
values that the hand-off reads. `Many` runs several of them side by side as the model's `groups`. `Statement/Outputs` says that the
outputs leave once, that false results void their lanes, and how a batch leads to a sender.

What the claims leave open:
- The cap of a batch admits 61 groups, or 70 at one lane (`AsInGame`). Above it `Implements` asks for the counts alone, and the helper refuses.
- The caller owes each helper the view of its own row, and all helpers of a batch one number of groups. In the model the task is that
  number. In the crate `rid` hashes the task and not the counts, and no claim covers honest helpers that run different numbers.
- `Prepares` reads results of the right count, kind and range, as a helper gives them. `Many::take` panics before any `ask` and on too few
  results. `Attempts::new` and `mask` are bound only as `for_key` and `ready` use them.
- `HonestPasses` keeps honest batches of up to 2, 17 and 48 groups at 32, 4 and 1 lanes within the crate's cap of `2^28` pairs. No claim shows this for more groups.
- Lists grow by the model of `make_room`. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable {κ : ℕ}
/-- What a group leaves at a helper, as the hand-off reads it. -/
def readyOf (o : Circuit.Out κ Fq) : Ready κ :=
  ⟨o.xi, o.x, o.e, fun i => (o.m i).value, fun s => (o.void s, fun k => o.d k s)⟩
/-- The program gives out its outputs under the name of its key, and a second call gives no point and only void lanes. Later calls are
bound by `Once`. -/
def GivesOut (kid : Bytes) (a : circuit.Attempts) (o : Circuit.Out κ Fq) : Prop :=
  a.ready ⦃ r a' => IsReady r (readyOf o) ∧ bytes r.kid.val = kid ∧
    a'.ready ⦃ r' _ => [r'.xi.val, r'.x.val, r'.e.val, r'.m.val] = [[], [], [], []] ∧ r'.void.val = List.replicate κ true ⦄ ⦄
/-- The counts of `B` groups. -/
def sizes (κ B : ℕ) : Sizes :=
  ⟨B * Circuit.freshList.length, B * (Circuit.keptList κ).length, B * (Circuit.shows κ - (Circuit.keptList κ).length)⟩

/-- **The circuit**, at any point `t` and for 1 to 128 lanes, alone and in a batch of groups. -/
def Prepares : Prop := Wide → ∀ (P : Setting) p, IsPublic p P → ∀ κ t w, 1 ≤ κ → κ ≤ 128 → IsView κ w t →
  circuit.Attempts.for_key w p ⦃ a =>
    Implements (At κ t) circuit.Attempts.Insts.Gyre_helpedShowsProgram (sizes κ 1) (GivesOut P.kid) a (Circuit.prepare (At κ t) P.a.2) ∧
    ∀ (B : ℕ) (parts : alloc.vec.Vec circuit.Attempts), B < 2 ^ 32 → parts.val = List.replicate B a →
      shows.Many.of circuit.Attempts.Insts.Gyre_helpedShowsProgram parts ⦃ x =>
        Implements (At κ t) (shows.Many.Insts.Gyre_helpedShowsProgram circuit.Attempts.Insts.Gyre_helpedShowsProgram) (sizes κ B)
          (fun x o => List.Forall₂ (GivesOut P.kid) x.parts.val (ofFn o)) x (Circuit.groups (At κ t) B P.a.2) ⦄ ⦄
end Refine.GyreHelpedBatch
