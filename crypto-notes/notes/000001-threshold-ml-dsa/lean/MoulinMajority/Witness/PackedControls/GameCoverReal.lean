import MoulinMajority.Witness.PackedControls.GameCoverCopy
import MoulinMajority.Witness.PackedControls.GameCoverPass
import MoulinMajority.Witness.PackedControls.GameCoverSigns
import MoulinMajority.Witness.PackedControls.WalkPass
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC ridC afterW LW)
open MoulinMajority.Ablation.Game (stepC)

variable (T : Table Gc) (δ : Party Gc → ℕ → Pair)
abbrev γT : ℕ → Broadcast Gc := γC tc rc T Kc (dRound δ) 0 (bareGives tc) bareCopy
abbrev pT : ℕ → Party Gc → Private Gc := pC bareCopy tc rc T Kc (dRound δ) 0 (bareGives tc)
abbrev runT (n : ℕ) (j : Party Gc) : PrepRun Gc := runC bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) n j
def keptT (j : Party Gc) : PrepRun Gc :=
  { Witness.heard (runT T δ 17 j) (γT T δ 18) (pT T δ 18 j) (runT T δ 17 j).own.2 with result := some (ended tc (γT T δ)) }

variable {T δ}
theorem keptT_dg (j : Party Gc) : (keptT T δ j).transcript = ⟨tc, (LW (γT T δ) 18).reverse⟩ := by
  show (⟨(runT T δ 17 j).transcript.task, γT T δ 18 :: (runT T δ 17 j).transcript.past⟩ : Transcript Gc) = _
  rw [Walk.runC_dg, Walk.LW_succ (n := 17), List.reverse_append]
  rfl
theorem keptT_rid (j : Party Gc) : (keptT T δ j).transcript.sid = some (ridC tc (γT T δ)) := by
  rw [keptT_dg]; exact Walk.rid_LW 17
theorem keptT_seat (j : Party Gc) : (keptT T δ j).party = j := by
  simp [keptT, Witness.heard, Walk.runC_seat]

theorem reply_real (hgo : Goes tc (γT T δ) 17) {j : Party Gc} (hj : j ∈ three) (w : World Gc) (s : Uc.σ)
    (ha : w.runs[num tc j]? = some (runT T δ 17 j))
    (htags : ∀ i ∈ Walk.hon tc, ∀ s k, afterW bareCopy Task.plan tc i (LW (γT T δ) 17) = .send s k → i ∈ s.echo →
      (i, (⟨tc, (LW (γT T δ) 17).reverse⟩ : Transcript Gc), (s.body (ownT T (runT T δ 17 i))).entry) ∈ w.tags)
    (hlook : w.tables.lookup (ridC tc (γT T δ)) = some T)
    (hp : w.committed = [] ∨ w.committed = [(ridC tc (γT T δ), 0)]) :
    stepC bareCopy.mem true Task.plan (μR T δ) (.reply (num tc j) (γT T δ 18) (pT T δ 18 j)) (w, s) =
      PMF.pure (.quiet, { w with runs := w.runs.set (num tc j) (keptT T δ j), committed := [(ridC tc (γT T δ), 0)] },
        ((if s.1 j = none then Function.update s.1 j (some (outOf w (keptT T δ j) (ended tc (γT T δ)) 0)) else s.1), s.2)) := by
  have hj3 : j.val < 3 := (mem_filter.1 hj).2
  have hjC : j ∉ Gc.corrupt := fun h => by have e := Finset.mem_singleton.1 h; rw [e] at hj3; exact absurd hj3 (by decide)
  have hj' : j ∈ Walk.hon tc := (Walk.mem_hon tc).2 (mem_sdiff.2 ⟨hu_tc j, hjC⟩)
  have hk : j ∈ tc.signers := by
    show j ∈ (((univ : Finset (Party Gc)).sort (· ≤ ·)).take 3).toFinset
    rw [List.mem_toFinset]; exact mem_take_finRange hj3
  have hδ0 : ∀ i ∈ Walk.hon tc, i ∉ tc.rounders → dRound δ i = 0 := fun i _ hi => by simp [dRound, hi]
  rw [Walk.reply18 (μR T δ) s tcPack hgo quiet_rc hδ0 hj' ha htags hlook, if_pos hk]
  have hnew : (keptT T δ j).transcript.task.receivers = ∅ := by rw [keptT_dg]; rfl
  have hnew' : (keptT T δ j).transcript.afterCommit.task.receivers = ∅ := by rw [keptT_dg]; rfl
  have e := pass_real (T := T) (δ := δ) { w with runs := w.runs.set (num tc j) (keptT T δ j) } (keptT T δ j)
    (ended tc (γT T δ)) s (keptT_rid j) hp hnew hnew'
  rw [keptT_seat] at e
  show PMF.map _ ((World.commit { w with runs := w.runs.set (num tc j) (keptT T δ j) } (μR T δ) (keptT T δ j)
    (ended tc (γT T δ))).run s) = _
  rw [e]
  exact (PMF.pure_map _ _).trans rfl
end MoulinMajority.Packed.Ablation.Game.Cover
