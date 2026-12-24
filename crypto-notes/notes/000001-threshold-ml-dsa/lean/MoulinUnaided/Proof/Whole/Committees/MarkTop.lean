import MoulinUnaided.Proof.Whole.Channels.LateMarkKeys
import MoulinUnaided.Proof.Whole.Committees.Mark
import MoulinUnaided.Whole.Committee
noncomputable section
namespace MoulinUnaided.Whole.Committees.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Piece Move World advance)
open MoulinUnaided.Whole.CrsLayer (Cell2 oracles)
open Moulin.Proof.Mark (calls_coined Starts starts_drawn dithers_keyed plain enter coined outside)
open MoulinUnaided.Whole.Parts.Mark (Face around)
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ ι Z Z' : Type}

variable (k : Kit G) (last : α → State G → X Bool)

omit k last in
theorem of_members {c : Party G → Option ι} {z j n} (h : n ∈ members c z j) : n ∈ c j := by
  cases z <;> first | cases h | exact (Option.ite_none_right_eq_some.1 h).2
omit k in
theorem starts_keyed (c : ι) (c' e) {p : Moulin.Engine.PartyProg (eng G) β} (h : Starts p) (f : _ → Coin.Prog _ _ γ) (z) :
    ¬ Law.Calls (outside ∅) (coined (some c) (fun z => around last (some c) (members c' z) z) (advance (F := Face G) e p >>= f) z) 0 := by
  cases h <;> exact fun u => absurd u.1 (by simp [outside])
end MoulinUnaided.Whole.Committees.Mark
