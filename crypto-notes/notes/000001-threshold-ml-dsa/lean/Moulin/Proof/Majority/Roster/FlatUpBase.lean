import Moulin.Proof.Majority.Roster.FlatPlan
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
variable {G : Setup} {gs : Gates G} {r r' : ℕ}

@[simp] theorem Gates.run_seats (u : Run G) : (gs.run r u).parties = u.parties := by cases u <;> rfl
@[simp] theorem Gates.run_home (u : Run G) : (gs.run r u).home = u.home := by cases u <;> rfl
@[simp] theorem Gates.member_seen (a : PartyRun G) : (gs.member a).seen = a.seen := rfl
end MoulinUnaided.Whole.Marking
