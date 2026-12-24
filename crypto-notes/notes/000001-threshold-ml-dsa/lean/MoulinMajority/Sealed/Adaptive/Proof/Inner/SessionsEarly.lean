import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsLate
/-! # The share that a party keeps, and the task of a session -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
variable {G : Setup} {recs : Shares G} {i : Party G}
theorem share_mine (t : Task G) : share (mine recs i) t i = share (recs.filter (·.1 = i)) t i := by
  cases t with
  | keygen => rfl
  | batch S key K | reshare S key K =>
    simp only [share, State.share]; split_ifs
    any_goals rfl
    induction recs with
    | nil => rfl
    | cons y l ih =>
      by_cases u : y.1 = i
      · by_cases v : y.2.1 = key <;> simp_all [mine, List.find?_cons]
      · simp_all [mine, List.find?_cons]
theorem rid_task {d : Transcript G} {J : SessionId G} (h : d.sid = some J) : d.task = J.1 := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
end MoulinMajority.Adaptive.Sessions
