-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamBump`.
import MoulinHelped.Adaptive.Static.Proof.Invariants.Mate
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamTotals
import MoulinHelped.Adaptive.Static.Proof.Soundness.RarePlan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {I : SessionId G}

theorem Stop.lookup_map_eq (D : Table G) (l : List (SessionId G × Table G)) {T : Table G} (h : l.lookup I = some T) :
    (l.map fun y => if y.1 = I then (y.1, y.2 + D) else y).lookup I = some (T + D) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    obtain ⟨k, b⟩ := y
    by_cases hk : k = I
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp
    · have e : (I == k) = false := beq_eq_false_iff_ne.2 (Ne.symm hk)
      simp only [List.lookup, e] at h
      simp only [List.map_cons, if_neg hk, List.lookup, e]
      exact ih h
theorem Stop.holds_crew {d : Transcript G} (hd : d.sid = some I) {T : Table G} (hT : w.tables.lookup I = some T)
    {j : Party G} {b : PrepRun G} (hb : w.peerRun d j = some b) : w.holds d j = (w.sessionView ρ d).holds T j := by
  obtain ⟨-, hs, -, he⟩ := mate_spec hb
  simp only [World.holds, hb, Option.elim, World.sessionView, SessionView.holds, World.own, he, hd, Option.bind_some, hT,
    Option.getD_some, hs]
theorem Stop.holds_crew_bump {d : Transcript G} (hd : d.sid = some I) {T : Table G} (hT : w.tables.lookup I = some T)
    (D : Table G) {j : Party G} {b : PrepRun G} (hb : w.peerRun d j = some b) :
    (w.bump I D).holds d j = (w.sessionView ρ d).holds (T + D) j := by
  have hT' : (w.bump I D).tables.lookup I = some (T + D) := Stop.lookup_map_eq D w.tables hT
  exact Stop.holds_crew (w := w.bump I D) hd hT' hb
theorem Stop.keyed_crew {d : Transcript G} (hd : d.sid = some I) (hn : d.task.receivers = ∅) (hdead : ¬ w.DeadAt I)
    {s s' : Finset (Party G)} (hs : s ⊆ d.task.parties) (hs' : s' ⊆ d.task.parties) : (w.sessionView ρ d).Keyed s s' := by
  have one : ∀ i ∈ d.task.parties \ G.corrupt, ∀ j ∈ d.task.parties \ G.corrupt, i ≠ j → ((w.sessionView ρ d).own i).1.named j = none := by
    intro i hi j hj hij
    simp only [World.sessionView]
    rcases hm : w.peerRun d i with _ | b
    · rfl
    · obtain ⟨hbm, hbs, hbr, hbe⟩ := mate_spec hm
      simp only [Option.elim]
      by_contra hne
      have htb : b.transcript.task = d.task := mate_task hm
      exact hdead ⟨b, hbm, hbe.trans hd, .inr ⟨htb ▸ hn, j, htb ▸ hj, hbs ▸ (Ne.symm hij), hne⟩⟩
  intro i hi j hj hij
  exact ⟨one i (Finset.mem_sdiff.2 ⟨hs (Finset.mem_sdiff.1 hi).1, (Finset.mem_sdiff.1 hi).2⟩) j
      (Finset.mem_sdiff.2 ⟨hs' (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩) hij,
    one j (Finset.mem_sdiff.2 ⟨hs' (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩) i
      (Finset.mem_sdiff.2 ⟨hs (Finset.mem_sdiff.1 hi).1, (Finset.mem_sdiff.1 hi).2⟩) (Ne.symm hij)⟩

theorem Stop.points_congr_keys {P : Plan} {t : Task G} {i : Party G} {o o' : PartyState G} {b : Bool}
    (h1 : ∀ j, (o'.streams j).1 (.point b) = (o.streams j).1 (.point b)) (h2 : ∀ j, (o'.streams j).2 (.point b) = (o.streams j).2 (.point b))
    (h3 : ∀ j, (o'.streams j).2 (.deal b) = (o.streams j).2 (.deal b)) (h4 : o'.received b = o.received b) :
    P.points t i o' b = P.points t i o b := by
  simp only [Plan.points, PartyState.curve, h1, h2, h3, h4]
theorem Stop.holds_keys_off (S : SessionView G) (T D : Table G) {u : Use} (hD : ∀ i j, D i j u = 0) (j k : Party G) :
    ((S.holds (T + D) j).streams k).1 u = ((S.holds T j).streams k).1 u ∧ ((S.holds (T + D) j).streams k).2 u = ((S.holds T j).streams k).2 u := by
  simp only [SessionView.holds]
  rcases (S.own j).1.named k with _ | z
  · simp only [Option.getD_none]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · simp [hD]
  · exact ⟨rfl, rfl⟩
variable {d : Transcript G}
theorem Stop.spiked_bump (hd : d.sid = some I) (hdt : d.task = I.1) (hn : I.1.receivers = ∅) (hF : (ρ I.1).Fits I.1)
    (hdead : ¬ w.DeadAt I) {T : Table G} (hT : w.tables.lookup I = some T)
    (hmates : ∀ j ∈ d.task.parties \ G.corrupt, ∃ b, w.peerRun d j = some b) {shift : Vals →ₗ[Twin] Table G}
    (hs : Stop.ShiftOk I.1 false shift) (v : ℕ) (δ : Check.Kp) :
    Stop.Spiked ρ w (w.bump I (shift (Stop.spike (ρ d.task) v (δ, 0)))) d v δ := by
  have hs' : Stop.ShiftOk d.task false shift := hdt ▸ hs
  have hF' : (ρ d.task).Fits d.task := hdt ▸ hF
  have hn' : d.task.receivers = ∅ := hdt ▸ hn
  have hsub : d.task.dealers.toFinset ⊆ d.task.parties := fun j hj =>
    Stop.mem_old_of_seats hn' (b := false) (by simpa [Task.dealtTo] using hj)
  have hsub' : (d.task.dealtTo false).toFinset ⊆ d.task.parties := fun j hj =>
    Stop.mem_old_of_seats hn' (List.mem_toFinset.1 hj)
  have key := hs'.2 (w.sessionView ρ d) rfl hF' (Stop.keyed_crew hd hn' hdead hsub hsub') T (Stop.spike (ρ d.task) v (δ, 0))
  constructor
  · intro j hj hC
    obtain ⟨b, hb⟩ := hmates j (Finset.mem_sdiff.2 ⟨Stop.mem_old_of_seats hn' hj, hC⟩)
    simp only [World.points]
    rw [Stop.holds_crew_bump (ρ := ρ) hd hT _ hb, Stop.holds_crew (ρ := ρ) hd hT hb]
    exact (key.1 j hC).2 hj
  · intro j hj
    obtain ⟨b, hb⟩ := hmates j hj
    simp only [World.points]
    rw [Stop.holds_crew_bump (ρ := ρ) hd hT _ hb, Stop.holds_crew (ρ := ρ) hd hT hb]
    have off : ∀ u, u ≠ Use.point false → u ≠ Use.deal false → ∀ i k,
        (shift (Stop.spike (ρ d.task) v (δ, 0))) i k u = 0 := fun u h1 h2 i k => hs'.1 _ i k u h1 h2
    refine Stop.points_congr_keys (fun k => ?_) (fun k => ?_) (fun k => ?_) rfl
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).1
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).2
    · exact (Stop.holds_keys_off _ T _ (off _ (by simp) (by simp)) j k).2
end MoulinHelped.Adaptive
