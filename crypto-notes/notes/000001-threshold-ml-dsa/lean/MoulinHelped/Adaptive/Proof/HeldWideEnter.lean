import MoulinHelped.Adaptive.Proof.HeldWideBase
/-! # The release of an entry pays for one wide mask, and a new entry changes nothing -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinMajority.Check (factor)
open scoped ENNReal
variable {G : Setup} (g : Oracles) {w w' : World G} {h : Held G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {β : Type}

/-- The value on the left is at most a factor times the mean value on the right, over the wide masks that wait. -/
def Lifts (FL FM : β × World G × Held G → ℝ≥0∞) : Prop := ∀ r (w : World G) (h : Held G) J, w.Sane Task.plan → h.Fits w →
  FL (r, w, h) ≤ factor ^ (G.maxKeys - w.keyed + h.waiting) * avg (wideTable G) fun n =>
    FM (r, w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))
variable {FL FM : β × World G × Held G → ℝ≥0∞}

theorem release_le (H : Lifts FL FM) {x : OnlineMove G} (f : x.Reply → β) (hw : w.Sane Task.plan) (fit : h.Fits w) (J : ℕ → Vals) :
    avg (fixed g (Held.answer (plainHooks (fun _ => drawWideMask) State.ideal) pure x h)) (fun r => FL (f r.1, w, r.2)) ≤
      factor ^ (G.maxKeys - w.keyed + h.waiting) * avg (wideTable G) fun n =>
        avg (fixed g (Held.answer (plainHooks midWide State.ideal) pure x (h.noised (mixed h.Waits n J)))) fun r =>
          FM (f r.1, w.noised (mixed h.Waits n J), r.2) := by
  by_cases hx : h.Frees x
  swap
  · simp only [held_other (fun _ => drawWideMask) midWide hx, fixed_map, Up.mean_map]
    rw [Up.mean_comm, ← Up.mean_mul]
    refine Up.mean_mono _ fun r hr => ?_
    rw [held_still _ _ hx, fixed_map] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact H _ w _ J hw ⟨fit.used, fit.known, fit.once⟩
  obtain ⟨c, r, p, rfl, hc, hi, he⟩ := hx
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 he
  have he' (z) : (h.noised z).buf[c / 4]? = some (e.noised z) := by simp only [Held.noised, List.getElem?_map, he, Option.map_some]
  have right (z) := held_free (h := h.noised z) (plainHooks midWide State.ideal) pure r p hc hi (he' z)
  simp only [right, held_free _ _ r p hc hi he, pure_bind, fixed_bind, fixed_pure, Up.mean_bind, Up.mean_pure]
  rw [free_waiting (s := h.s) hi he]
  by_cases hh : e.Heads
  · have lt : e.runNo < G.maxRuns := (fit.lt (List.mem_of_getElem? he) hh).trans_le (passed_le hw)
    let z (u : Fin 1301 → ℤ) (n : Wides.Table G) := mixed (h.free (c / 4) h.s).Waits n (update J e.runNo (wideVals u))
    let Φ (u : Fin 1301 → ℤ) (n : Wides.Table G) := avg (keyEntry' g (e.rehead r) h.s (e.out + Pi.single .wideMask (wideVals u))) fun y =>
      FM (f y.1, w.noised (z u n), (h.free (c / 4) y.2).noised (z u n))
    have left : avg (fixed g (State.enter (plainHooks (fun _ => drawWideMask) State.ideal) (e.rehead r) h.s)) (fun y => FL (f y.1, w, h.free (c / 4) y.2)) ≤
        factor ^ (G.maxKeys - w.keyed + (h.free (c / 4) h.s).waiting) * avg builtWide fun u => avg (wideTable G) (Φ u) := by
      rw [enter_make' g _ (e := e.rehead r) hh.1, fixed_drawWide, Up.mean_bind, Up.mean_map, ← Up.mean_mul]
      refine Up.mean_mono _ fun u _ => (Up.mean_mono _ fun y _ =>
        H _ w _ (update J e.runNo (wideVals u)) hw (free_fits fit he)).trans_eq ?_
      exact (Up.mean_mul _ (factor ^ (G.maxKeys - w.keyed + (h.free (c / 4) h.s).waiting)) fun y : Response G × State G => avg (wideTable G) fun n =>
        FM (f y.1, w.noised (z u n), (h.free (c / 4) y.2).noised (z u n))).trans (congrArg _ (Up.mean_comm ..))
    refine left.trans ?_
    rw [if_pos hh, ← add_assoc, pow_succ, mul_assoc]
    refine mul_le_mul_right ((built_le _).trans_eq (congrArg _ ?_)) _
    rw [table_update lt]
    refine Up.mean_congr _ fun u _ => Up.mean_congr _ fun n _ => ?_
    have still := waits_of_new fit hi he hh
    have same : mixed h.Waits (update n ⟨_, lt⟩ u) J = z u n := funext fun no => by
      by_cases hn : no = e.runNo
      · subst hn
        simp only [z, mixed, still, free_waits he, hh, and_self, not_true, and_false, if_true, if_false, nth_update, update_self]
      · simp only [z, mixed, free_waits he, hn, Ne.symm hn, and_false, not_false_iff, and_true, nth_update, if_false, update_of_ne hn]
    have at' : z u n e.runNo = wideVals u := by rw [← same]; simp only [mixed, still, if_true, nth_update]
    have lead : decide (((e.noised (z u n)).rehead r).transcript.task.IsLeader ((e.noised (z u n)).rehead r).party) = true := decide_eq_true hh.2
    rw [same, enter_make' g midWide (e := (e.noised (z u n)).rehead r) hh.1]
    simp only [lead, midWide, if_true, fixed_pure, PMF.pure_bind, Pi.single_zero, add_zero]
    have out : ((e.noised (z u n)).rehead r).out = e.out + Pi.single .wideMask (wideVals u) := by
      simp only [Entry.rehead, Entry.noised, widened, show e.transcript.task.Heads e.party from hh, if_true, at']
    rw [out]
    rfl
  · have eq : fixed g (State.enter (plainHooks (fun _ => drawWideMask) State.ideal) (e.rehead r) h.s) = fixed g (State.enter (plainHooks midWide State.ideal) (e.rehead r) h.s) := by
      by_cases h0 : (e.rehead r).transcript.task.cap.1 = 0
      · have : decide ((e.rehead r).transcript.task.IsLeader (e.rehead r).party) = false := decide_eq_false fun l => hh ⟨h0, l⟩
        rw [enter_make' g _ h0, enter_make' g _ h0, this]; rfl
      · rw [enter_other' _ midWide h0]
    have same (s : State G) : (h.free (c / 4) s).Waits = h.Waits := funext fun no => by simp only [free_waits he, hh, false_and, not_false_iff, and_true]
    simp only [noised_plain hh, if_neg hh, add_zero, eq, show ∀ z, (h.noised z).s = h.s from fun _ => rfl]
    refine le_of_le_of_eq ?_ ((Up.mean_mul ..).trans (congrArg _ (Up.mean_comm ..)))
    refine Up.mean_mono _ fun y _ => (H _ w _ J hw (free_fits fit he)).trans_eq ?_
    rw [same]
    rfl

theorem heads_after (t : Task G) (j : Party G) : t.afterCommit.Heads j ↔ t.Heads j := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.Heads, Task.afterCommit, Task.cap]
theorem buffer_le (H : Lifts FL FM) (r : β) (hw : w'.Sane Task.plan) (ha : a ∈ w'.runs) (hκ : a.result = some κ)
    (hI : a.transcript.sid = some I) (fit : h.Fits w) (p : ∀ (no : ℕ) y, w.committed[no]? = some y → w'.committed[no]? = some y)
    (q : ∀ d j, w.Entered d j → w'.Entered d j) (fresh : ¬ w.Entered a.transcript a.party) (J : ℕ → Vals) :
    FL (r, w', h.push (w'.entryAt I a κ).trim) ≤
      factor ^ (G.maxKeys - w'.keyed + (h.waiting + if a.transcript.task.Heads a.party then 1 else 0)) * avg (wideTable G) fun n =>
        FM (r, w'.noised (mixed h.Waits n J), (h.noised (mixed h.Waits n J)).push ((w'.noised (mixed h.Waits n J)).entryAt I a κ).trim) := by
  have mem := (hw.passed.2 I).2 ⟨a, ha, hI, by rw [hκ]; rfl⟩
  obtain ⟨v₀, hv, -⟩ := lookup_idxOf mem
  have et := front_task hI
  have task : (w'.entryAt I a κ).trim.transcript.task = a.transcript.task.afterCommit := Transcript.after_t _
  have heads : (w'.entryAt I a κ).trim.Heads ↔ a.transcript.task.Heads a.party := by rw [Entry.Heads, task]; exact heads_after ..
  have plain (hh : a.transcript.task.Heads a.party) : a.transcript.task.afterCommit = a.transcript.task := by
    have := hh.1; revert this; rcases a.transcript.task with _ | _ | _ <;> simp [Task.cap, Task.afterCommit]
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have fit' : (h.push (w'.entryAt I a κ).trim).Fits w' := push_fits (fit.grow p q)
    (fun hh => ⟨_, hv, by rw [task, plain (heads.1 hh)]; exact et, a.transcript, hI, a,
      ((hw.runs c a hc).mate (Transcript.rid_isSome.1 (by rw [hI]; rfl))).1, by rw [hκ]; rfl⟩)
    fun hh e he hh' no => by
      obtain ⟨y, hy, ht, d, hd, b, hb, hk⟩ := fit.known e he hh'
      have same : y.1 = I := (idx_iff (a := a) (κ := κ) hw mem (p _ y hy)).2 no
      have lead := hh'.2
      rw [← ht, same, et] at lead
      have party : e.party = a.party := WithTop.coe_injective (lead.symm.trans (heads.1 hh).2)
      exact fresh ⟨b, (mate_of_rid (hI.trans (same ▸ hd.symm)) _).trans (party ▸ hb), hk⟩
  refine (H r w' _ J hw fit').trans_eq ?_
  rw [push_waits fit, push_waiting fit]
  simp only [heads]
  refine congrArg _ (Up.mean_congr _ fun n _ => ?_)
  generalize mixed h.Waits n J = z
  have entry : ((w'.noised z).entryAt I a κ).trim = (w'.entryAt I a κ).trim.noised z := by
    rw [entry_noised mem, et]
    by_cases hh : a.transcript.task.Heads a.party
    · have two : (w'.entryAt I a κ).transcript.task.cap.1 ≠ 2 := fun t => by
        have := (heads.2 hh).1; rw [trim_transcript, t] at this; cases this
      rw [trim_plain two, trim_plain (by exact two), Entry.noised, show (w'.entryAt I a κ).transcript.task = _ from task.trans (plain hh)]
      rfl
    · rw [noised_plain (mt heads.1 hh)]
      simp only [widened, hh, if_false, Pi.single_zero, add_zero]
  simp only [Held.noised, Held.push, List.map_append, List.map_singleton, entry]
end MoulinHelped.Adaptive
