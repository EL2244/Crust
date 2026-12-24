-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.BridgeCrew`.
import MoulinHelped.Adaptive.Static.Proof.PostTidy
import MoulinHelped.Adaptive.Static.Proof.Redraw.BridgeScene
open MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {a b : PrepRun G} {k : ℕ} {κ : PrepResult G} {h j : Party G} {ω : Draw G}

variable (ρ w a h κ) in
def scene : Scene G := ⟨a.transcript, ρ a.transcript.task, (w.sessionView ρ a.transcript).own, h, κ⟩
theorem scene_own (e : w.peerRun a.transcript j = some b) : (scene ρ w a κ h).own j = b.own := by
  simp only [scene, World.sessionView, e, Option.elim]
theorem sent_le_of_done {O Q β : Type} {R : Q → Type} {p : PartySteps G O Q R β} {l : List (Got G)} {x : β} (e : p.after l = .done x) :
    (p.sent l).length ≤ l.length := by
  induction l generalizing p with
  | nil => rw [PartySteps.after_nil] at e; subst e; rfl
  | cons y l ih => cases p <;> simp only [PartySteps.sent, List.length_nil, List.length_cons, Nat.zero_le, Nat.add_le_add_iff_right]; exact ih e
theorem Mate.sent (m : Mate ρ w a κ j b) (hw : w.Tidy ρ) : b.log.reverse.map (·.1) =
    (((ρ a.transcript.task).party a.transcript.task j).sent a.transcript.gots).take a.transcript.past.length := by
  obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
  obtain ⟨c, -, f⟩ := fine_of_mem hw mem
  have long := m.long.1
  have n : a.transcript.past.length = a.transcript.past.length - 1 + 1 := by omega
  rw [n, ← PartySteps.sent_take, ← gots_upto, ← m.upto, gots_upto, PartySteps.sent_take, ← n, ← m.task, ← seat,
    show (ρ b.transcript.task).party b.transcript.task b.party = steps ρ b from rfl, ← f.sent, List.take_of_length_le]
  rw [List.length_map, List.length_reverse, m.log]
variable (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) (ha : a ∈ w.runs) (kept : a.result = some κ)
  (lead : a.transcript.task.IsLeader h)
include passed hG hρ hw ha kept lead
omit lead in
theorem scene_keyed : (scene ρ w a κ h).crew.Keyed a.transcript.task.parties a.transcript.task.parties := by
  obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
  have one (i) (hi : i ∈ a.transcript.task.parties \ G.corrupt) (j) (hj : j ∈ a.transcript.task.parties \ G.corrupt) (ne : i ≠ j) :
      ((scene ρ w a κ h).own i).1.named j = none := by
    obtain ⟨b, m⟩ := mate_of_passed passed hG hρ hw ha kept (honest_old hi)
    rw [scene_own m.mate]
    by_contra named
    by_cases hn : a.transcript.task.receivers = ∅
    · exact m.near hw.toTidy hn hj ne.symm (.inl named)
    obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
    obtain ⟨c', -, fb⟩ := fine_of_mem hw.toTidy mem
    have dis := disjoint_left.1 (disjoint_old_new f.task.1)
    rcases fb.early.2.2.2 j (mem_sdiff.1 hj).2 named with e | e | e
    · rw [m.task] at e
      refine hn ?_
      generalize a.transcript.task = t at e
      cases t <;> first | rfl | cases e
    · exact dis (mem_sdiff.1 hj).1 (m.task ▸ e)
    · exact dis (mem_sdiff.1 hi).1 (m.task ▸ seat ▸ e)
  exact fun i hi j hj ne => ⟨one i hi j hj ne, one j hj i hi ne.symm⟩
theorem scene_packed (hk : a.transcript.task.slots ≠ 0) : a.party ∈ a.transcript.task.enters ∧ (scene ρ w a κ h).Packed := by
  obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
  have ok : Ok a.transcript.task := ⟨hG, f.task.1, hk⟩
  obtain ⟨long, goes, holder, out⟩ := packed_done ok ((f.kept κ).1 kept)
  exact ⟨mem_sdiff.2 ⟨mem_union_left _ holder, (mem_sdiff.1 f.task.2).2⟩, ok, lead, scene_keyed passed hG hρ hw ha kept, goes, out,
    fun j => ((stages G a.transcript.task ok (ρ a.transcript.task) j a.transcript rfl).2.1 long goes).2⟩
theorem scene_ended (hk : a.transcript.task.slots = 0) : (scene ρ w a κ h).Ended := by
  obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
  refine ⟨f.task.1, hρ _ f.task.1 hk, lead, scene_keyed passed hG hρ hw ha kept, fun j hj => ?_⟩
  have done : ((ρ a.transcript.task).party a.transcript.task j).after a.transcript.gots = .done κ := (member_done hk).2 ((member_done hk).1 ((f.kept κ).1 kept))
  refine ⟨done, le_antisymm (sent_le_of_done done) ?_⟩
  obtain ⟨b, m⟩ := mate_of_passed passed hG hρ hw ha kept hj
  have := congrArg List.length (m.sent hw.toTidy)
  rw [List.length_map, List.length_reverse, m.log, List.length_take] at this
  exact (gots_length a.transcript).trans_le (this.trans_le (min_le_right _ _))
theorem scene_passes : a.party ∈ a.transcript.task.enters ∧ ((scene ρ w a κ h).Ended ∨ (scene ρ w a κ h).Packed) := by
  by_cases hk : a.transcript.task.slots = 0
  · obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
    exact ⟨Task.enters_plain hk ▸ f.task.2, .inl (scene_ended passed hG hρ hw ha kept lead hk)⟩
  · exact (scene_packed passed hG hρ hw ha kept lead hk).imp_right .inr
theorem scene_holds (i : w.index a.transcript = some k) : (w.put k ω).holds a.transcript = (scene ρ w a κ h).holds ω := by
  obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
  funext j
  by_cases hj : j ∈ a.transcript.task.honest
  · obtain ⟨b, m⟩ := mate_of_passed passed hG hρ hw ha kept hj
    obtain ⟨-, seat, -, rid⟩ := mate_spec m.mate
    have ib : w.index b.transcript = some k := by rwa [index_rid rid]
    have drew : w.Drew k b ↔ j ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 := by
      simp only [World.Drew, ib, m.two, true_and, m.task, seat]
    rw [holds_put_mate m.mate, own_put hw.tables ib, Scene.holds,
      if_pos (show j ∈ (scene ρ w a κ h).d.task.honest from hj)]
    simp only [Scene.crew, SessionView.holds, scene_own m.mate, drew, seat, m.task]
    rfl
  · rw [Scene.holds, if_neg (by exact hj), World.holds, put_mate]
    rcases e : w.peerRun a.transcript j with _ | b
    · rfl
    obtain ⟨mem, seat, -, -⟩ := mate_spec e
    obtain ⟨c', -, fb⟩ := fine_of_mem hw.toTidy mem
    exact absurd (mate_task e ▸ seat ▸ fb.task.2) hj
omit lead in
theorem scene_doomed : w.Doomed a.transcript ↔ (scene ρ w a κ h).Doomed := by
  obtain ⟨c, -, f⟩ := fine_of_mem hw.toTidy ha
  have apart {i j b} (e : w.peerRun a.transcript i = some b) : w.KeysDiffer b j ↔
      ¬ (((scene ρ w a κ h).own i).1.named j = none ∧ ((scene ρ w a κ h).own j).1.named i = none) := by
    obtain ⟨-, seat, -, rid⟩ := mate_spec e
    rw [scene_own e, World.KeysDiffer, mate_congr rid, seat, not_and_or]
    refine or_congr_right ?_
    rcases e' : w.peerRun a.transcript j with _ | b'
    · simp [scene, World.sessionView, e']
    · simp [scene_own e']
  constructor
  · rintro ⟨i, hi, j, hj, b, e, t⟩ keyed
    refine (apart e).1 t (keyed i hi j hj ?_)
    rintro rfl
    exact disjoint_left.1 (disjoint_old_new f.task.1) (mem_sdiff.1 hi).1 (mem_sdiff.1 hj).1
  · intro t
    by_contra none
    refine t fun i hi j hj _ => ?_
    obtain ⟨b, m⟩ := mate_of_passed passed hG hρ hw ha kept (honest_old hi)
    by_contra bad
    exact none ⟨i, hi, j, hj, b, m.mate, (apart m.mate).2 bad⟩
theorem scene_shows (i : w.index a.transcript = some k) : Shows ρ (w.put k ω) (w.putRun k ω a) (scene ρ w a κ h) ω := by
  refine ⟨(putRun_dg ..).symm, by rw [putRun_dg]; rfl, ?_, fun j hj => ?_, ?_, ?_, ?_⟩ <;> rw [putRun_dg] at *
  · exact scene_holds passed hG hρ hw ha kept lead i
  · obtain ⟨b, m⟩ := mate_of_passed passed hG hρ hw ha kept hj
    simp [put_mate, m.mate]
  · rw [← scene_doomed passed hG hρ hw ha kept]
    simp only [World.Doomed, put_mate, put_apart, Option.mem_def, Option.map_eq_some_iff]
    exact exists_congr fun i => and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ =>
      ⟨fun ⟨_, ⟨b, e, rfl⟩, t⟩ => ⟨b, e, by simpa using t⟩, fun ⟨b, e, t⟩ => ⟨_, ⟨b, e, rfl⟩, by simpa using t⟩⟩
  · exact lead
  · funext j
    refine filter_congr fun i _ => imp_congr_right fun _ => or_congr_right ?_
    rw [put_mate]
    rcases e : w.peerRun a.transcript j with _ | b
    · simp [scene, World.sessionView, e]
    · simp [scene_own e]
end MoulinHelped.Adaptive.Later
