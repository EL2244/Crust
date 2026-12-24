import MoulinMajority.Sealed.Identify.Proof.Named
import MoulinMajority.Sealed.Identify.Proof.Top
import Common.Threshold.Proof.Rounds.General
/-! # Late parties with no premise on run 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Common Common.Threshold Shared.Games
variable {G : Setup} {V : Type} {D : Form G V}

def strike : Event (layered D) → Event (layered D) := fun | .step i _ (.inr x) o n => .step i 0 (.inr x) o n | e => e
theorem cause_strike {j : Party G} {l u x} (h : Cause (D := D) j l u x) : Cause (D := D) j l (u.map strike) x := by
  rcases x with ⟨p, t, s⟩ | _ | ⟨p, _ | _ | _ | _ | ⟨k, r⟩ | _⟩
  all_goals try exact h.elim
  · rcases h with h | ⟨run, y, n, ⟨t', s', m⟩ | ⟨q, m⟩⟩
    · exact .inl h
    · exact .inr ⟨0, y, n, .inl ⟨t', s', List.mem_map.2 ⟨_, m, rfl⟩⟩⟩
    · exact .inr ⟨0, y, n, .inr ⟨q, List.mem_map.2 ⟨_, m, rfl⟩⟩⟩
  · intro run y n m
    obtain ⟨e, me, h'⟩ := List.mem_map.1 m
    rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases h'
    exact h _ _ _ me
theorem knocked_of {y : Naming G} {g : Config (layered D)} (h : NoCause y (unnumbered g)) : Knocked y g := by
  obtain ⟨j, a, b, c, d⟩ := h
  refine ⟨j, a, b, c, fun ⟨x, u, suf, cause, _⟩ => d x (u.map strike) ?_ (cause_strike cause)⟩
  exact suf.map strike
theorem lateAnyRun : LateAnyRun := fun G V D dec B n M q ok rd hq hM => by
  obtain ⟨B', off, h⟩ := runZeroFree G V D B
  obtain ⟨c, e⟩ := h dec n
  rw [e NoCause]
  refine le_trans ?_ (lateInRun G V D dec B' n M (.counted q) ok rd off (gainsGrow.1 q)
    ((Common.Hop.tools.meets _ _ _ _ _).1 _ q fun z => (c z q).1 (hq z)) fun z => (c z M).2 (hM z))
  exact Prog.Le.pr _ (Prog.Le.bind fun y => Prog.Le.ret knocked_of)
end MoulinMajority.Sealed.Identify.Sure
