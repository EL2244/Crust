import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Plan
import MoulinMajority.Sessions.Proof.World
/-! # Records that differ in the inputs of the network alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

section Logs
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {w w' : Log S}
/-- The two records hold the same public value, corruptions, commands and notes. -/
structure Equal (w w' : Log S) : Prop where
  (pub : w.pub = w'.pub) (bad : w.Corrupt = w'.Corrupt) (started : w.Started = w'.Started) (noted : w.Noted = w'.Noted)
theorem Equal.approved (h : Equal w w') : w.Approved = w'.Approved := by funext c r; simp only [Log.Approved, Log.Party, h.pub, h.started]
end Logs

variable {D : Form G V}
def blankEvent : Event (layered D) → Event (layered D)
  | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i
/-- The state with the inputs of the network struck from its record. -/
def blank (c : Config (layered D)) : Config (layered D) := ⟨⟨c.log.pub, c.log.events.map blankEvent⟩, c.state, c.shared⟩
theorem blank_equal (c : Config (layered D)) : Equal (blank c).log c.log := by
  refine ⟨rfl, funext fun i => propext ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩,
    funext fun i => funext fun run => funext fun t => propext ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩,
    funext fun i => funext fun run => funext fun y => propext ⟨fun ⟨x, o, n, u, v⟩ => ?_, fun ⟨x, o, n, u, v⟩ => ⟨_, o, n, List.mem_map.2 ⟨_, u, rfl⟩, v⟩⟩⟩
  · obtain ⟨e, m, q⟩ := List.mem_map.1 u
    cases e <;> cases q; exact m
  · obtain ⟨e, m, q⟩ := List.mem_map.1 u
    rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
  · obtain ⟨e, m, q⟩ := List.mem_map.1 u
    cases e <;> cases q; exact ⟨_, _, _, m, v⟩
theorem blank_ages (c : Config (layered D)) : ages (blank c).log = ages c.log := by
  funext j rid
  simp only [ages, blank, List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun e => ?_)
  rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
theorem blank_budget {c : Config (layered D)} (h : Budget (blank c).log) : Budget c.log :=
  ⟨by simpa only [(blank_equal c).bad] using h.1, fun i run x y t rid n notes m => by
    obtain ⟨g, u, v⟩ := h.2 i run _ y t rid n notes (List.mem_map.2 ⟨_, m, rfl⟩)
    exact ⟨g, u, by simpa only [Good, blank_ages, (blank_equal c).bad] using v⟩⟩
theorem blank_found (a : Guess) (c : Config (layered D)) : found a (blank c) = found a c := by
  cases a <;> simp only [found, Holds, (blank_equal c).bad] <;> rfl
theorem blank_forges (f) (c : Config (layered D)) : forges f (blank c) = forges f c := by
  simp only [forges, Excused, Stands, (blank_equal c).bad, (blank_equal c).approved]; rfl
variable {N : Setting G V}
theorem asRead_bad (c : Config (onBytes N)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem asRead_started (c : Config (onBytes N)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
