import Moulin.Proof.Majority.Roster.FlatBookBase
import Moulin.Proof.Majority.Roster.FlatPlanGates
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj (Digest Echo Common nearAll)
open Moulin.Engine.Maj.Sides (renum Renames)

section
variable {E : Moulin.Engine.Setup} (y : Moulin.Engine.Task E) (n : ℕ)
theorem renum_old : (renum y n).old = y.old := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem renum_to : (renum y n).to = y.to := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem renum_new : (renum y n).new = y.new := by rcases y with ⟨_ | _ | _⟩ <;> rfl
end

variable {G : Box.Setup} {m : Marks G}
theorem Marks.number_inj {a b : ℕ} (ha : Whole a ∧ (recOf a).run < m.gates.length) (hb : Whole b ∧ (recOf b).run < m.gates.length)
    (e : m.gs.side (recOf a).run = m.gs.side (recOf b).run) (e' : m.number a = m.number b) : a = b := by
  have := congrArg recOf e'
  rw [recOf_number, recOf_number] at this
  have q := Gates.record_inj (Gates.pick_isSome.2 ⟨ha.2, e⟩) (Gates.pick_isSome.2 ⟨hb.2, rfl⟩) this
  rw [← ha.1, q, hb.1]
theorem Marks.pass_gates (s : Bool) (t : Moulin.Engine.Task (eng G)) : ∃ g, (m.pass s t).gates = m.gates ++ [g] := ⟨_, rfl⟩
theorem Marks.longer {m' : Marks G} {g} (e : m'.gates = m.gates ++ [g]) {no : ℕ} (h : (recOf no).run < m.gates.length) :
    m'.sides.getD (recOf no).run false = m.sides.getD (recOf no).run false ∧ m'.number no = m.number no := by
  have h1 : m'.gs.side (recOf no).run = m.gs.side (recOf no).run := by rw [Marks.gs, e]; exact Gates.side_append h
  have h2 : m'.gs.record (recOf no) = m.gs.record (recOf no) := by rw [Marks.gs, e]; exact Gates.record_append h
  exact ⟨h1, congrArg (invFun recOf) h2⟩
end MoulinUnaided.Whole.Marking
