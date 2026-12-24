import MoulinHelped.Adaptive.Counted.Proof.BankPatch
import MoulinHelped.Adaptive.Counted.Proof.PlanBank
/-! # The patches of a fall keep the record of who has spoken -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {z z' : Stand G} {j : Party G}

theorem spoke_close [Bad] (a : OnlineRun G) (f) (s : State G) (n : Side G) : Leaves (fun r => r.2.spoke = n.spoke) (close a f s n) := by
  unfold close
  dsimp only
  split
  swap; · rfl
  refine (leaves_any _).bind ?_
  rintro (_ | y) -; · rfl
  dsimp only
  split_ifs <;> exact (leaves_any _).bind fun M _ => (leaves_any _).bind fun v _ => rfl
theorem patchRound_spoke (y : Stand G × Side G) (d : Transcript G) : Leaves (fun x => x.2.spoke = y.2.spoke) (patchRound j y d) := by
  unfold patchRound
  dsimp only
  cases (d.task.signers \ insert j y.1.fallen).min with
  | top => rfl
  | coe i =>
    dsimp only [Option.elim]
    split
    · rfl
    · split_ifs
      exacts [Leaves.bind (P := fun r : _ × Side G => r.2.spoke = y.2.spoke) (.map _ (@spoke_close G (Bad.of _) ..)) fun _ e => e, rfl]
    · rfl
theorem patchRounds_spoke (l : List (Transcript G)) (y : Stand G × Side G) : Leaves (fun x => x.2.spoke = y.2.spoke) (l.foldlM (patchRound j) y) := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih => exact (patchRound_spoke y x).bind fun y g => (ih y).mono fun _ g' => g'.trans g
theorem sender_none {y : Stand G × Side G} {d} : sender y d j = none ↔ ∀ x ∈ y.2.spoke d j, y.1.s.runs.length ≤ x.1 := by simp [sender]
theorem Framed.closes {m m' : Side G} (h : Framed z z') (e : m'.spoke = m.spoke) (d) : Closes j (z', m') d ↔ Closes j (z, m) d := by
  have := congrArg List.length h.late
  simp only [List.length_map] at this
  simp only [Closes, sender_none, e, this, h.fallen]
end MoulinHelped.Adaptive.Stored
