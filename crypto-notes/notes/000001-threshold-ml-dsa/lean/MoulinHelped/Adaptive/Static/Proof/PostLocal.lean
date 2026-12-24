-- Counterpart under static corruption: `MoulinHelped.Proof.PostLocal`.
import MoulinHelped.Adaptive.Static.Proof.PostPut
import MoulinHelped.Adaptive.Static.Proof.PostSpec
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (ρ : Task G → Plan) {U : Above G} (k : ℕ) {w : World G} {ω : Draw G} {d : Transcript G}

def AimLocal (aim : Aim G) : Prop := ∀ (w : World G) a κ (ω : Draw G),
  (w.tables.map (·.1)).Nodup → w.index a.transcript ≠ some k → aim (w.put k ω) a κ = aim w a κ
variable {k}
theorem mate_rid {j : Party G} {b : PrepRun G} (h : w.peerRun d j = some b) : b.transcript.sid = d.sid := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.2.2
theorem index_rid {d' : Transcript G} (h : d'.sid = d.sid) : w.index d' = w.index d := by simp only [World.index, h]
theorem putRun_off {b : PrepRun G} (h : w.index b.transcript ≠ some k) : w.putRun k ω b = b := if_neg fun t => h t.2.1
section
variable (hn : (w.tables.map (·.1)).Nodup) (hd : w.index d ≠ some k)
include hd in
theorem put_mate_off : (w.put k ω).peerRun d = w.peerRun d := by
  funext j
  rw [put_mate]
  cases e : w.peerRun d j with
  | none => rfl
  | some b => exact congrArg some (putRun_off (by rwa [index_rid (mate_rid e)]))
include hn hd
theorem put_own_mate {j : Party G} {b : PrepRun G} (e : w.peerRun d j = some b) : (w.put k ω).own b = w.own b := by
  have i : w.index b.transcript ≠ some k := by rwa [index_rid (mate_rid e)]
  have := put_own (ω := ω) w k hn b i
  rwa [putRun_off i] at this
theorem put_holds_off : (w.put k ω).holds d = w.holds d := by
  funext j
  unfold World.holds
  rw [put_mate_off hd]
  cases e : w.peerRun d j with
  | none => rfl
  | some b => exact put_own_mate hn hd e
theorem put_points_off : (w.put k ω).points ρ d = w.points ρ d := by
  funext b j; unfold World.points; rw [put_holds_off hn hd]
theorem put_pointsK_off : (w.put k ω).pointsK d = w.pointsK d := by
  funext b j; unfold World.pointsK; rw [put_holds_off hn hd]
theorem put_dealt_off : (w.put k ω).dealt ρ d = w.dealt ρ d := by
  funext b; unfold World.dealt; rw [put_points_off ρ hn hd]
theorem sound_put : (w.put k ω).Sound ρ d ↔ w.Sound ρ d := by
  simp only [World.Sound, put_points_off ρ hn hd, put_dealt_off ρ hn hd, put_pointsK_off hn hd]
theorem put_merge_off : (w.put k ω).merge ρ d = w.merge ρ d := by
  funext x; unfold World.merge; rw [put_dealt_off ρ hn hd]
end
section
variable {a : PrepRun G} (hn : (w.tables.map (·.1)).Nodup) (ha : w.index a.transcript ≠ some k)
include hn ha
theorem put_totals_off (κ : PrepResult G) : (w.put k ω).secrets a κ = w.secrets a κ := by
  funext x
  simp only [World.secrets]
  congr 2 <;> funext j <;> rw [put_mate_off ha] <;> cases e : w.peerRun a.transcript j
  all_goals first | rfl | simp only [Option.elim, put_own_mate hn ha e]
omit hn in
theorem put_doomed_off : (w.put k ω).Doomed a.transcript ↔ w.Doomed a.transcript := by
  simp only [World.Doomed, put_mate_off ha, put_apart]
theorem redraw_local_at (κ : PrepResult G) : (w.put k ω).redraw ρ a κ = w.redraw ρ a κ := by
  simp only [World.redraw, World.redrawK, World.handed, World.mq, World.otherDithers, put_mate_off ha]
  rw [put_merge_off ρ hn ha, put_totals_off hn ha, put_doomed_off ha, put_holds_off hn ha, put_pointsK_off hn ha]
theorem put_added_off (κ : PrepResult G) : (w.put k ω).added a κ = w.added a κ := by
  funext aim π j; unfold World.added World.pads; rw [put_totals_off hn ha, put_mate_off ha]
end
theorem redraw_local : AimLocal k (·.redraw ρ) := fun _ _ κ _ hn ha => redraw_local_at ρ hn ha κ
theorem mode'_local {aim : Aim G} (hA : AimLocal k aim) (stop : Bool) (n : ℕ) : First.Local k (mode' ρ U stop aim n).firstCommit := by
  intro w a κ ω hn ha
  simp only [mode', sound_put ρ hn ha, put_index, hA w a κ ω hn ha]
  rw [put_added_off hn ha]
end MoulinHelped.Adaptive
