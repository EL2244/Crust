import Graupel.Proof.TwoSignPlan
import Graupel.Proof.UpFresh
import Graupel.Statement.Reductions.RealSums
open Common.Hop Graupel.Proof.Sign.Table
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Table masking multipliers total)
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (once play)
open Graupel.Proof.Sign (Top Caps Output)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Sign.Table (via_via via_call via_sample via_each via_digest via_verify)
variable {I Q Q' Z Z' α Y : Type} {R : Q → Type} {R' : Q' → Type}

variable (r : (x : Q) → Prog Q' R' (R x)) {E : Engine} (S : Setup E) (T : Table E)
variable (up : (z : Sign.Top) → Prog Q R (z.Ans E))
theorem via_real (sh : Party → S.Share) (draw : (c : Draws) → Prog Q R c.Ans) :
    (real S T sh up draw).via r = real S T sh (fun z => (up z).via r) fun c => (draw c).via r := by
  simp only [Up.Code.via, real, total, multipliers, masking, Hop.via_bind, Hop.via_map, Hop.via_pure, Sign.Table.via_sample, Sign.Table.via_each]
end Graupel.Proof.Two.Up
