-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.WideEnter`.
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.Simulation.FrontPass
import MoulinHelped.Adaptive.Static.Proof.Simulation.WideLaw
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check (factor)
open scoped ENNReal
variable {G : Setup} (g : Oracles) {w : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

abbrev Wides.Table (G : Setup) := Fin G.maxRuns → Fin 1301 → ℤ
def wideTable (G : Setup) : PMF (Wides.Table G) := each G.maxRuns fun _ => idealWide
def Task.Heads (t : Task G) (j : Party G) : Prop := t.cap.1 = 0 ∧ t.IsLeader j
def widened (t : Task G) (u : Vals) (j : Party G) : OutputShares := Pi.single .wideMask (if t.Heads j then u else 0)
def World.noised (w : World G) (z : ℕ → Vals) : World G :=
  { w with committed := w.committed.mapIdx fun no y => (y.1, y.2 + widened y.1.1 (z no)) }
def World.Pending (w : World G) (no : ℕ) : Prop :=
  ∃ y ∈ w.committed[no]?, y.1.1.cap.1 = 0 ∧ ¬ ∃ d h, d.sid = some y.1 ∧ y.1.1.IsLeader h ∧ w.Entered d h
def mixed (P : ℕ → Prop) (n : Wides.Table G) (J : ℕ → Vals) (no : ℕ) : Vals := if P no then wideVals (nth n no) else J no

theorem table_update {no : ℕ} (h : no < G.maxRuns) (F : Wides.Table G → ℝ≥0∞) :
    avg (wideTable G) F = avg idealWide fun u => avg (wideTable G) fun n => F (update n ⟨no, h⟩ u) :=
  Moulin.Engine.Base.mean_each_update _ ⟨no, h⟩ F
theorem nth_update {no : ℕ} (h : no < G.maxRuns) (n : Wides.Table G) (u) (k : ℕ) :
    nth (update n ⟨no, h⟩ u) k = if k = no then u else nth n k := by
  simp only [nth_eq]
  split_ifs with h1 h2 h2
  · subst h2; exact update_self ..
  · exact update_of_ne (fun e => h2 (congrArg Fin.val e)) ..
  · exact (h1 (h2 ▸ h)).elim
  · rfl
theorem noised_congr {z z' : ℕ → Vals} (h : ∀ no y, w.committed[no]? = some y → y.1.1.cap.1 = 0 → z no = z' no) :
    w.noised z = w.noised z' := by
  simp only [World.noised, World.mk.injEq, true_and]
  refine List.ext_getElem? fun no => ?_
  simp only [List.getElem?_mapIdx]
  rcases e : w.committed[no]? with _ | y
  · rfl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, add_right_inj]
    funext j
    by_cases hj : y.1.1.Heads j
    · rw [h no y e hj.1]
    · simp only [widened, hj, if_false]
theorem noised_rids (z : ℕ → Vals) : (w.noised z).committed.map (·.1) = w.committed.map (·.1) := by
  refine List.ext_getElem? fun no => ?_
  simp only [World.noised, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl
theorem noised_with (z : ℕ → Vals) (v : Party G → OutputShares) (u : Vals) :
    (w.noised z).with I (v + widened I.1 u) = (w.with I v).noised (update z w.committed.length u) := by
  simp only [World.noised, World.with, World.mk.injEq, true_and, List.mapIdx_concat, update_self, List.append_cancel_right_eq]
  refine List.ext_getElem? fun no => ?_
  simp only [List.getElem?_mapIdx]
  rcases e : w.committed[no]? with _ | y
  · rfl
  · rw [update_of_ne (List.getElem?_eq_some_iff.1 e).1.ne]
theorem entry_noised (hI : I ∈ w.committed.map (·.1)) (z : ℕ → Vals) : (w.noised z).entryAt I a κ =
    { w.entryAt I a κ with out := (w.entryAt I a κ).out + widened I.1 (z (w.entryAt I a κ).runNo) a.party } := by
  obtain ⟨v, h1, h2⟩ := lookup_idxOf hI
  obtain ⟨v', h1', h2'⟩ := lookup_idxOf ((noised_rids z).symm ▸ hI : I ∈ (w.noised z).committed.map (·.1))
  rw [noised_rids, World.noised, List.getElem?_mapIdx, h1] at h1'
  obtain rfl := (Prod.mk.inj (Option.some.inj h1')).2
  have cnt (p : SessionId G → Bool) (n : ℕ) : ((w.noised z).committed.take n).countP (fun y => p y.1) =
      (w.committed.take n).countP fun y => p y.1 := by
    have := congrArg (fun l => (l.take n).countP p) (noised_rids (w := w) z)
    simpa only [← List.map_take, List.countP_map, comp_def] using this
  simp only [World.entryAt, noised_rids, h2, h2', Option.getD_some, Pi.add_apply, add_assoc, Entry.mk.injEq, true_and]
  exact ⟨cnt (fun J => J.1 matches .keygen _) _, rfl⟩
theorem passed_le (hw : w.Sane Task.plan) : w.committed.length ≤ G.maxRuns := by
  have := rids_le (w := w) _ hw.passed.1 (fun _ => true) fun J hJ => ((hw.passed.2 J).1 hJ).imp fun b h => ⟨h.1, rfl, h.2.1⟩
  rw [List.length_map, List.countP_true] at this
  exact this.trans hw.count.1

def Carries {β : Type} (FL FM : β × World G × State G × Bool → ℝ≥0∞) : Prop := ∀ r (w : World G) s J, w.Sane Task.plan →
  FL (r, w, s) ≤ factor ^ (G.maxKeys - w.keyed) * avg (wideTable G) fun n => FM (r, w.noised (mixed w.Pending n J), s)
theorem enter_le {β : Type} {FL FM : β × World G × State G × Bool → ℝ≥0∞} (H : Carries FL FM) (f : Response G → β)
    (hw : w.Sane Task.plan) (ha : a ∈ w.runs) (hκ : a.result = some κ) (hI : a.transcript.sid = some I) {P : ℕ → Prop}
    (hP : ∀ no y, w.committed[no]? = some y → y.1.1.cap.1 = 0 →
      (P no ↔ w.Pending no ∨ no = (w.entryAt I a κ).runNo ∧ a.transcript.task.Heads a.party)) (s : State G × Bool) (J : ℕ → Vals) :
    avg ((laterOn G g (idealHooks fun _ => drawWideMask)).enter (w.entryAt I a κ) s) (fun r => FL (f r.1, w, r.2)) ≤
      factor ^ (G.maxKeys - w.keyed + if a.transcript.task.Heads a.party then 1 else 0) * avg (wideTable G) fun n =>
        avg ((laterOn G g midHooks).enter ((w.noised (mixed P n J)).entryAt I a κ) s) fun r =>
          FM (f r.1, w.noised (mixed P n J), r.2) := by
  have mem := (hw.passed.2 I).2 ⟨a, ha, hI, by rw [hκ]; rfl⟩
  obtain ⟨v₀, hv, -⟩ := lookup_idxOf mem
  have et := front_task hI
  simp only [entry_noised mem, et, laterOn, Up.mean_map]
  generalize he : w.entryAt I a κ = e at hP ⊢
  have hno : w.committed[e.runNo]? = some (I, v₀) := he ▸ hv
  have cap : e.transcript.task.cap = a.transcript.task.cap := he ▸ (congrArg Task.cap (Transcript.after_t _)).trans a.transcript.task.after_facts.2.2.2.2.2
  have e0 (h : a.transcript.task.cap.1 = 0) : e.transcript = a.transcript := he ▸ Transcript.after_plain (by
    revert h; rcases a.transcript.task with _ | _ | _ <;> simp [Task.cap])
  have e2 : e.party = a.party := he ▸ rfl
  by_cases hh : a.transcript.task.Heads a.party
  · have e1 := e0 hh.1
    have lt : e.runNo < G.maxRuns := (List.getElem?_eq_some_iff.1 hno).1.trans_le (passed_le hw)
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    have done : ¬ w.Pending e.runNo := fun ⟨y, hy, _, h⟩ => by
      obtain rfl := Option.some.inj (hno.symm.trans hy)
      exact h ⟨a.transcript, a.party, hI, et.symm ▸ hh.2, a, ((hw.runs c a hc).mate (Transcript.rid_isSome.1 (by rw [hI]; rfl))).1, by rw [hκ]; rfl⟩
    have isOn : P e.runNo := (hP _ _ hno (et.symm ▸ hh.1)).2 (.inr ⟨rfl, hh⟩)
    let Φ (u : Fin 1301 → ℤ) (n : Wides.Table G) := avg (keyEntry g e s.1 (e.out + Pi.single .wideMask (wideVals u))) fun r =>
      FM (f r.1, w.noised (mixed w.Pending n (update J e.runNo (wideVals u))), r.2, s.2)
    have left : avg (fixed g (State.enter (idealHooks fun _ => drawWideMask) e s.1)) (fun r => FL (f r.1, w, r.2, s.2)) ≤
        factor ^ (G.maxKeys - w.keyed) * avg builtWide fun u => avg (wideTable G) (Φ u) := by
      rw [enter_make g _ (e1.symm ▸ hh.1), fixed_drawWide, Up.mean_bind, Up.mean_map, ← Up.mean_mul]
      refine Up.mean_mono _ fun u _ => (Up.mean_mono _ fun r _ => H _ w _ (update J e.runNo (wideVals u)) hw).trans_eq ?_
      rw [Up.mean_mul, Up.mean_comm]
    refine left.trans ?_
    rw [if_pos hh, pow_succ, mul_assoc]
    refine mul_le_mul_right ((built_le _).trans_eq (congrArg _ ?_)) _
    rw [table_update lt]
    refine Up.mean_congr _ fun u _ => Up.mean_congr _ fun n _ => ?_
    have lead : decide (e.transcript.task.IsLeader e.party) = true := decide_eq_true (by rw [e1, e2]; exact hh.2)
    rw [enter_make g midWide (by exact e1.symm ▸ hh.1)]
    simp only [lead, midWide, if_true, Up.fixed_pure, PMF.pure_bind, Pi.single_zero, add_zero, widened, hh, mixed, isOn,
      nth_update]
    rw [noised_congr (z' := mixed w.Pending n (update J e.runNo (wideVals u))) fun no y hy h0 => ?_]
    · rfl
    · by_cases hn : no = e.runNo
      · subst hn
        simp only [mixed, isOn, done, if_true, if_false, nth_update, update_self]
      · simp only [mixed, hP no y hy h0, hn, false_and, or_false, nth_update, if_false, update_of_ne hn]
  · have same : State.enter (idealHooks fun _ => drawWideMask) e s.1 = State.enter (idealHooks midWide) e s.1 ∨ e.transcript.task.cap.1 = 0 :=
      (Classical.em _).symm.imp (fun h => enter_other _ _ h _) id
    have eq : fixed g (State.enter (idealHooks fun _ => drawWideMask) e s.1) = fixed g (State.enter (idealHooks midWide) e s.1) := by
      rcases same with h | h
      · rw [h]
      · have : decide (e.transcript.task.IsLeader e.party) = false := decide_eq_false fun l => hh (by rw [← e0 (cap ▸ h), ← e2]; exact ⟨h, l⟩)
        rw [enter_make g _ h, enter_make g _ h, this]; rfl
    simp only [widened, hh, if_false, Pi.single_zero, add_zero, eq]
    rw [Up.mean_comm, ← Up.mean_mul]
    refine Up.mean_mono _ fun r _ => (H _ w _ J hw).trans_eq (congrArg _ (Up.mean_congr _ fun n _ => ?_))
    rw [noised_congr (z' := mixed P n J) fun no y hy h0 => by simp only [mixed, hP no y hy h0, hh, and_false, or_false]]
end MoulinHelped.Adaptive
