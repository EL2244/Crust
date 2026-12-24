import MoulinMajority.Witness.Controls.RunFitInv
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem getLast_pastOf (T : Table G3) : ∀ m, (pastOf T (m + 1)).getLast? = some (walkReply T 0 (walkFlows T 0))
  | 0 => rfl
  | m + 1 => by
    show (walkReply T (m + 1) (walkFlows T (m + 1)) :: pastOf T (m + 1)).getLast? = _
    obtain ⟨x, l, hl⟩ : ∃ x l, pastOf T (m + 1) = x :: l := ⟨_, _, rfl⟩
    rw [hl, List.getLast?_cons_cons, ← hl]
    exact getLast_pastOf T m

theorem rid_pastOf (T : Table G3) (m : ℕ) : (⟨t3, pastOf T (m + 1)⟩ : Transcript G3).sid = some (rid3 T) := by
  simp only [Transcript.sid, getLast_pastOf, Option.map_some, rid3]

theorem pastOf_len3 (T : Table G3) : ∀ m, (pastOf T m).length = m
  | 0 => rfl
  | m + 1 => by simp [pastOf, pastOf_len3 T m]

theorem runs_four {T : Table G3} {n c : ℕ} {w : World G3} (h : Inv4 T n c w) :
    ∃ a : Party G3 → PrepRun G3, w.runs = [a s0, a s1, a s2, a s3] ∧ ∀ j, w.runs[j.val]? = some (a j) := by
  choose a ha using h.runs
  refine ⟨a, ?_, fun j => (ha j).1⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 4
  · have := (ha ⟨i, by simp [G3]; omega⟩).1
    interval_cases i <;> simpa [s0, s1, s2, s3] using this
  · rw [List.getElem?_eq_none (by rw [h.len]; omega), List.getElem?_eq_none (by simp; omega)]
end MoulinMajority.Ablation.Game.Fit
