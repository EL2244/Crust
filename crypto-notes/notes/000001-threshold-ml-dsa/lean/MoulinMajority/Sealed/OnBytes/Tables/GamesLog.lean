import MoulinMajority.Sealed.OnBytes.Tables.Plan
import MoulinMajority.Sessions.Proof.World
/-! # Records that differ in the inputs of the network alone -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

section Logs
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w w' : Log S}
/-- The two records hold the same public value, corruptions, commands and notes. -/
structure Equal (w w' : Log S) : Prop where
  (pub : w.pub = w'.pub) (bad : w.Corrupt = w'.Corrupt) (started : w.Started = w'.Started) (noted : w.Noted = w'.Noted)
theorem Equal.symm (h : Equal w w') : Equal w' w := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm⟩
variable (h : Equal w w')
include h
theorem Equal.party : w.Party = w'.Party := by funext c P; simp only [Log.Party, h.pub]
theorem Equal.honest : M.Honest w = M.Honest w' := by funext k c; simp only [Model.Honest, h.party, h.bad, h.noted]
theorem Equal.enough : M.Enough w = M.Enough w' := by funext k P; simp only [Model.Enough, h.honest]
theorem Equal.agreed : M.Agreed w = M.Agreed w' := by funext b k c; simp only [Model.Agreed, h.party, h.started, h.enough]
theorem Equal.reach {b k k'} (r : M.Reach w b k k') : M.Reach w' b k k' := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (h.agreed ▸ a)
theorem Equal.line {b k k'} (r : M.Line w b k k') : M.Line w' b k k' := by
  induction r with
  | first => exact .first
  | next _ a m p ih => exact .next ih (h.agreed ▸ a) m (by rwa [← h.party, ← h.started, ← h.noted])
theorem Equal.protects : M.Protects w = M.Protects w' := by
  funext b k
  have : M.Reach w b k = M.Reach w' b k := funext fun _ => propext ⟨h.reach, h.symm.reach⟩
  simp only [Model.Protects, Log.Born, Model.Fit, this, h.pub, h.party, h.started, h.noted, h.honest]
theorem Equal.new : M.New w w.Approved = M.New w' w'.Approved := by
  funext e level f
  have : M.Line w (strictAt level) f.origin = M.Line w' (strictAt level) f.origin := funext fun _ => propext ⟨h.line, h.symm.line⟩
  have a : w.Approved = w'.Approved := by funext c r; simp only [Log.Approved, h.party, h.started]
  have b : w.Answered = w'.Answered := by funext c r; simp only [Log.Answered, Log.Released, h.party, h.started, h.noted]
  have c : w.Echoed = w'.Echoed := by funext c r; simp only [Log.Echoed, h.party, h.noted]
  simp only [Model.New, Model.Trivial, this, a, b, c, h.honest, h.enough]
omit h in
theorem unapproved_eq {g g' : Config S} (h : Equal g.log g'.log) (level f) : M.unapproved level f g = M.unapproved level f g' := by
  simp only [Model.unapproved, Model.forged, Model.valid, h.pub, h.protects, h.new]
end Logs

variable {D : Form G V}
def blankEvent : Event (layered D) → Event (layered D)
  | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i
/-- The state with the inputs of the network struck from its record. -/
def blank (c : Config (layered D)) : Config (layered D) := ⟨⟨c.log.pub, c.log.events.map blankEvent⟩, c.state, ()⟩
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
theorem blank_budget {c : Config (layered D)} (h : Budget (blank c).log) : Budget c.log := fun i run x y t rid n notes m => by
  obtain ⟨g, u, v⟩ := h i run _ y t rid n notes (List.mem_map.2 ⟨_, m, rfl⟩)
  exact ⟨g, u, by simpa only [Good, blank_ages, (blank_equal c).bad] using v⟩
theorem blank_found (a : Guess) (c : Config (layered D)) : found a (blank c) = found a c := by
  cases a <;> simp only [found, Holds, (blank_equal c).bad] <;> rfl
variable {N : Setting G V}
theorem asRead_bad (c : Config (onBytes N)) (i) : (asRead c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, rfl⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  cases e <;> cases q; exact m
theorem asRead_started (c : Config (onBytes N)) (i run t) : (asRead c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, u⟩ => ?_, fun ⟨o, n, u⟩ => ⟨o, n, List.mem_map.2 ⟨_, u, rfl⟩⟩⟩
  obtain ⟨e, m, q⟩ := List.mem_map.1 u
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q; exact ⟨_, _, m⟩
end MoulinMajority.Sealed.OnBytes
