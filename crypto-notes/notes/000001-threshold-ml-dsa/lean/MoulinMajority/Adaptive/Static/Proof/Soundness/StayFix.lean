-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.StayFix`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.PostPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G}

theorem Stop.mate_congr {d d' : Transcript G} (h : d.sid = d'.sid) (j : Party G) : w.peerRun d j = w.peerRun d' j := by
  simp only [World.peerRun, h]
theorem Stop.points_congr {d d' : Transcript G} (ht : d.task = d'.task) (h : d.sid = d'.sid) : w.points ρ d = w.points ρ d' := by
  funext b j
  simp only [World.points, World.holds, Stop.mate_congr h, ht]
theorem Stop.mem_old_of_seats {t : Task G} (hn : t.receivers = ∅) {b : Bool} {j : Party G} (hj : j ∈ t.holders b) : j ∈ t.parties := by
  cases b
  · simp only [Task.holders, Bool.false_eq_true, if_false, Task.dealers] at hj
    cases t <;> simp_all [Task.parties]
    all_goals exact (Finset.mem_sort _).1 (List.mem_of_mem_take hj)
  · simp only [Task.holders, if_true, hn, if_true, Finset.mem_sort] at hj
    exact hj
theorem Stop.mem_old_of_core {t : Task G} (hn : t.receivers = ∅) {b : Bool} {j : Party G} (hj : j ∈ t.core b) :
    j ∈ t.parties \ G.corrupt := by
  simp only [Task.core, List.mem_toFinset] at hj
  have h := List.mem_of_mem_take hj
  rw [List.mem_filter] at h
  exact Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn h.1, by simpa using h.2⟩
def Stop.SamePoints (ρ : Task G → Plan) (w w' : World G) (d d' : Transcript G) : Prop :=
  d'.task = d.task ∧ ∀ b, ∀ j ∈ d.task.parties \ G.corrupt, w'.points ρ d' b j = w.points ρ d b j
variable {d d' : Transcript G}
theorem Stop.dealt_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') (b : Bool) : w'.dealt ρ d' b = w.dealt ρ d b := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  simp only [World.dealt, through]
  exact Finset.sum_congr rfl fun j hj => by rw [h.2 b j (Stop.mem_old_of_core hn hj)]
theorem Stop.err_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') {b : Bool} {j : Party G} (hj : j ∈ d.task.holders b)
    (hc : j ∉ G.corrupt) : w'.err ρ d' b j = w.err ρ d b j := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  have e1 : w'.points ρ ⟨d.task, p'⟩ b j = w.points ρ d b j := h.2 b j (Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn hj, hc⟩)
  have e2 : through G.point (d.task.core b) (w'.points ρ ⟨d.task, p'⟩ b) (G.point j) =
      through G.point (d.task.core b) (w.points ρ d b) (G.point j) :=
    Finset.sum_congr rfl fun i hi => by rw [h.2 b i (Stop.mem_old_of_core hn hi)]
  show w'.points ρ ⟨d.task, p'⟩ b j - through G.point (d.task.core b) (w'.points ρ ⟨d.task, p'⟩ b) (G.point j) =
    w.points ρ d b j - through G.point (d.task.core b) (w.points ρ d b) (G.point j)
  rw [e1, e2]

theorem Stop.fitP_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.FitP ρ d' ↔ w.FitP ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  simp only [World.FitP]
  exact forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_same hn h hj hc]
theorem Stop.fitQ_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.FitQ ρ d' ↔ w.FitQ ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  simp only [World.FitQ]
  exact forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_same hn h hj hc]
theorem Stop.rootsP_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.rootsP ρ d' = w.rootsP ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  ext r
  simp only [World.rootsP, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_same hn h hj hc]
theorem Stop.rootsQ_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.rootsQ ρ d' = w.rootsQ ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  ext r
  simp only [World.rootsQ, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall₂_congr fun j hj => forall_congr' fun hc => by rw [Stop.err_same hn h hj hc]
theorem Stop.dealtP_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.dealtP ρ d' = w.dealtP ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  funext b n
  simp only [World.dealtP, Stop.dealt_same hn h b]
theorem Stop.coinP_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') (v : ℕ) : w'.coinP ρ d' v = w.coinP ρ d v := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  simp only [World.coinP, Stop.dealtP_same hn h]
theorem Stop.coinQ_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.coinQ ρ d' = w.coinQ ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  simp only [World.coinQ, Stop.dealt_same hn h]
theorem Stop.badP_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') (l : List OpenedRelation) (γ : List (Broadcast G)) (v : ℕ) :
    w'.badP ρ d' l γ v = w.badP ρ d l γ v := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  match v with
  | 0 =>
    exact if_congr (Stop.fitP_same hn h) (congrArg (fun x => (ρ d.task).Bad0 x l) (Stop.dealtP_same hn h))
      (Stop.rootsP_same hn h)
  | 1 =>
    exact congrArg (fun x => (ρ d.task).Bad1 x l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1)) (Stop.dealtP_same hn h)
  | _ + 2 =>
    exact congrArg (fun x => (ρ d.task).Bad2 x l (Stop.coinSeen d.task γ 0).1 (Stop.sumsSeen γ 1)
      (Stop.coinSeen d.task γ 2).1 (Stop.sumsSeen γ 3)) (Stop.dealtP_same hn h)
theorem Stop.badQ_same (hn : d.task.receivers = ∅) (h : Stop.SamePoints ρ w w' d d') : w'.badQ ρ d' = w.badQ ρ d := by
  obtain ⟨t', p'⟩ := d'
  obtain rfl : t' = d.task := h.1
  exact if_congr (Stop.fitQ_same hn h) rfl (Stop.rootsQ_same hn h)
end MoulinMajority.Adaptive
