import MoulinHelped.Adaptive.Proof.HeldBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.WideAll
/-! # Wide masks in the buffer

In one game the least honest party of a key generation draws its wide masks when its entry is released. In the other they come with the
first commit, so they lie in the buffer until the release. -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {w : World G} {h : Held G} {z z' : ℕ → Vals} {i : ℕ} {e : Entry G}

section
open Moulin.Proof.Up (fixed_bind fixed_map)
variable (g : Oracles) (a b : Bool → X Vals)
theorem settle_wide' (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : State.settle (plainHooks a State.ideal) c p = State.settle (plainHooks b State.ideal) c p := by
  induction p with
  | done _ => rfl
  | fail => rfl
  | send f k _ => rfl
  | ask x k ih => funext s; simp only [State.settle, ih]; rfl
theorem brief_wide' (c : ℕ) (x : Vals) (p : PostCommit G Unit) : State.fastSettle (plainHooks a State.ideal) c x p = State.fastSettle (plainHooks b State.ideal) c x p := by
  induction p with
  | done _ => rfl
  | fail => rfl
  | send f k _ => rfl
  | ask z k ih => funext s; simp only [State.fastSettle, ih]; rfl
theorem answer_wide' (x : OnlineMove G) (s : State G) : State.answer (plainHooks a State.ideal) x s = State.answer (plainHooks b State.ideal) x s := by
  cases x with
  | ora z => rfl
  | look => rfl
  | peek c r => rw [answer_peek, answer_peek]; split; exacts [by rw [peek_lift (η := plainHooks a State.ideal) (η' := plainHooks b State.ideal) (fun _ => rfl) fun _ => rfl], rfl]
  | next c r p => simp only [State.answer, settle_wide' a b]
  | sign c ts m => simp only [State.answer, settle_wide' a b]
  | fastSign c ts m x => simp only [State.answer, brief_wide' a b]
  | fastNext c r x => simp only [State.answer, brief_wide' a b]
def keyEntry' (e : Entry G) (s : State G) (o : OutputShares) : PMF (Response G × State G) :=
  fixed g (State.settle (plainHooks (fun _ => drawWideMask) State.ideal) s.runs.length ((fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo)
    { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, o), [], none, none⟩] })
theorem enter_make' {e : Entry G} (h : e.transcript.task.cap.1 = 0) (s : State G) : fixed g (State.enter (plainHooks a State.ideal) e s) =
    (fixed g (a (e.transcript.task.IsLeader e.party))).bind fun u => keyEntry' g e s (e.out + Pi.single .wideMask u) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ =>
    simp only [State.enter, fixed_bind, fixed_map, PMF.bind_map, settle_wide' a fun _ => drawWideMask]
    rfl
  | batch => cases h
  | reshare => cases h
theorem enter_other' {e : Entry G} (h : e.transcript.task.cap.1 ≠ 0) (s : State G) :
    State.enter (plainHooks a State.ideal) e s = State.enter (plainHooks b State.ideal) e s := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => exact (h rfl).elim
  | batch => simp only [State.enter, settle_wide' a b]
  | reshare => simp only [State.enter, settle_wide' a b]
end
/-- The entry of the least honest party of a key generation. -/
def Entry.Heads (e : Entry G) : Prop := e.transcript.task.Heads e.party
def Entry.noised (z : ℕ → Vals) (e : Entry G) : Entry G := { e with out := e.out + widened e.transcript.task (z e.runNo) e.party }
def Held.noised (h : Held G) (z : ℕ → Vals) : Held G := { h with buf := h.buf.map (Entry.noised z) }
/-- The wide masks of session number no have not been read. -/
def Held.Waits (h : Held G) (no : ℕ) : Prop := ¬ ∃ i ∈ h.used, ∃ e ∈ h.buf[i]?, e.Heads ∧ e.runNo = no
/-- The number of entries with wide masks that wait. -/
def Held.waiting (h : Held G) : ℕ := #{i ∈ range h.buf.length | i ∉ h.used ∧ ∃ e ∈ h.buf[i]?, e.Heads}
structure Held.Fits (h : Held G) (w : World G) : Prop where
  used : ∀ i ∈ h.used, i < h.buf.length
  known : ∀ e ∈ h.buf, e.Heads → ∃ y ∈ w.committed[e.runNo]?, y.1.1 = e.transcript.task ∧ ∃ d : Transcript G, d.sid = some y.1 ∧ w.Entered d e.party
  once : ∀ (i i' : ℕ) (e e' : Entry G), h.buf[i]? = some e → h.buf[i']? = some e' → e.Heads → e'.Heads → e.runNo = e'.runNo → i = i'

theorem noised_plain (he : ¬ e.Heads) : e.noised z = e := by
  simp only [Entry.noised, widened, show ¬ e.transcript.task.Heads e.party from he, if_false, Pi.single_zero, add_zero]
theorem held_congr (hz : ∀ e ∈ h.buf, e.Heads → z e.runNo = z' e.runNo) : h.noised z = h.noised z' := by
  simp only [Held.noised, Held.mk.injEq, true_and, and_true]
  refine List.map_congr_left fun e he => ?_
  by_cases hh : e.Heads
  · simp only [Entry.noised, hz e he hh]
  · rw [noised_plain hh, noised_plain hh]
theorem Held.Fits.lt (fit : h.Fits w) (he : e ∈ h.buf) (hh : e.Heads) : e.runNo < w.committed.length := by
  obtain ⟨y, hy, -⟩ := fit.known e he hh
  exact (List.getElem?_eq_some_iff.1 hy).1
theorem Held.Fits.waits (fit : h.Fits w) : h.Waits w.committed.length :=
  fun ⟨_, _, _, he, hh, hn⟩ => (fit.lt (List.mem_of_getElem? he) hh).ne hn
theorem Held.Fits.grow (fit : h.Fits w) {w' : World G} (p : ∀ (no : ℕ) y, w.committed[no]? = some y → w'.committed[no]? = some y)
    (q : ∀ d j, w.Entered d j → w'.Entered d j) : h.Fits w' :=
  ⟨fit.used, fun e he hh => let ⟨y, hy, ht, d, hd, hj⟩ := fit.known e he hh; ⟨y, p _ y hy, ht, d, hd, q d _ hj⟩, fit.once⟩

/-! ## A new entry -/
def Held.push (h : Held G) (e : Entry G) : Held G := { h with buf := h.buf ++ [e] }
theorem push_waits (fit : h.Fits w) : (h.push e).Waits = h.Waits := funext fun no => by
  refine propext (not_congr (exists_congr fun i => and_congr_right fun hi => ?_))
  simp only [Held.push, List.getElem?_append_left (fit.used i hi)]
theorem push_waiting (fit : h.Fits w) : (h.push e).waiting = h.waiting + if e.Heads then 1 else 0 := by
  have out : h.buf.length ∉ h.used := fun t => lt_irrefl _ (fit.used _ t)
  have same : {i ∈ range h.buf.length | i ∉ h.used ∧ ∃ e' ∈ (h.buf ++ [e])[i]?, e'.Heads} =
      {i ∈ range h.buf.length | i ∉ h.used ∧ ∃ e' ∈ h.buf[i]?, e'.Heads} :=
    filter_congr fun i hi => by rw [List.getElem?_append_left (mem_range.1 hi)]
  simp only [Held.waiting, Held.push, List.length_append, List.length_singleton, range_add_one, filter_insert, same]
  by_cases hh : e.Heads
  · rw [if_pos ⟨out, e, by simp, hh⟩, if_pos hh, card_insert_of_notMem (by simp)]
  · rw [if_neg fun ⟨_, e', he', t⟩ => hh (by obtain rfl : e = e' := by simpa using he'
                                             exact t), if_neg hh, add_zero]
theorem push_fits (fit : h.Fits w) (known : e.Heads → ∃ y ∈ w.committed[e.runNo]?, y.1.1 = e.transcript.task ∧
    ∃ d : Transcript G, d.sid = some y.1 ∧ w.Entered d e.party) (new : e.Heads → ∀ e' ∈ h.buf, e'.Heads → e'.runNo ≠ e.runNo) :
    (h.push e).Fits w := by
  have at' {i : ℕ} {x : Entry G} (hx : (h.buf ++ [e])[i]? = some x) : h.buf[i]? = some x ∨ i = h.buf.length ∧ x = e := by
    by_cases lt : i < h.buf.length
    · exact .inl (by rwa [List.getElem?_append_left lt] at hx)
    · have := (List.getElem?_eq_some_iff.1 hx).1
      rw [List.length_append, List.length_singleton] at this
      obtain rfl : i = h.buf.length := by omega
      exact .inr ⟨rfl, by simpa using hx.symm⟩
  refine ⟨fun i hi => (fit.used i hi).trans (by simp [Held.push]), fun x hx hh => ?_, fun i i' x x' hx hx' hh hh' no => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact fit.known x hx hh
    · obtain rfl := List.mem_singleton.1 hx
      exact known hh
  · rcases at' hx with h1 | ⟨rfl, rfl⟩ <;> rcases at' hx' with h2 | ⟨rfl, h2⟩
    · exact fit.once i i' x x' h1 h2 hh hh' no
    · subst h2; exact (new hh' x (List.mem_of_getElem? h1) hh no).elim
    · exact (new hh x' (List.mem_of_getElem? h2) hh' no.symm).elim
    · rfl

/-! ## A release -/
def Held.free (h : Held G) (i : ℕ) (s : State G) : Held G := { h with s := s, used := i :: h.used }
variable {s : State G}
theorem free_fits (fit : h.Fits w) (he : h.buf[i]? = some e) : (h.free i s).Fits w :=
  ⟨fun j hj => (List.mem_cons.1 hj).elim (fun t => t ▸ (List.getElem?_eq_some_iff.1 he).1) (fit.used j), fit.known, fit.once⟩
theorem free_waits (he : h.buf[i]? = some e) (no : ℕ) : (h.free i s).Waits no ↔ h.Waits no ∧ ¬ (e.Heads ∧ e.runNo = no) := by
  simp only [Held.Waits, Held.free, List.mem_cons, exists_eq_or_imp, he, Option.mem_def, Option.some.injEq, exists_eq_left', not_or, and_comm]
theorem waits_of_new (fit : h.Fits w) (hi : i ∉ h.used) (he : h.buf[i]? = some e) (hh : e.Heads) : h.Waits e.runNo :=
  fun ⟨i', hi', e', he', hh', no⟩ => hi (fit.once i' i e' e he' he hh' hh no ▸ hi')
theorem free_waiting (hi : i ∉ h.used) (he : h.buf[i]? = some e) : h.waiting = (h.free i s).waiting + if e.Heads then 1 else 0 := by
  have same : {j ∈ range h.buf.length | j ∉ i :: h.used ∧ ∃ e' ∈ h.buf[j]?, e'.Heads} =
      {j ∈ range h.buf.length | j ∉ h.used ∧ ∃ e' ∈ h.buf[j]?, e'.Heads}.erase i := by
    ext j; simp only [mem_filter, mem_erase, List.mem_cons, not_or]; tauto
  have left : (h.free i s).waiting = #({j ∈ range h.buf.length | j ∉ h.used ∧ ∃ e' ∈ h.buf[j]?, e'.Heads}.erase i) := congrArg card same
  rw [left, Held.waiting]
  by_cases hh : e.Heads
  · rw [if_pos hh, card_erase_add_one (mem_filter.2 ⟨mem_range.2 (List.getElem?_eq_some_iff.1 he).1, hi, e, he, hh⟩)]
  · rw [if_neg hh, add_zero, erase_eq_of_notMem fun t => ?_]
    obtain ⟨-, -, e', he', t⟩ := mem_filter.1 t
    exact hh (Option.some.inj (he.symm.trans he') ▸ t)

/-- The move x releases entry number i with the reply r. -/
def Held.Frees (h : Held G) (x : OnlineMove G) : Prop := ∃ c r p, x = .next c r p ∧ c % 4 = 1 ∧ c / 4 ∉ h.used ∧ (h.buf[c / 4]?).isSome
theorem held_free {m : Type → Type 1} [Monad m] (η : Hooks G m) (add : Entry G → m (Entry G)) {c : ℕ} (r p) (hc : c % 4 = 1)
    (hi : c / 4 ∉ h.used) (he : h.buf[c / 4]? = some e) : Held.answer η add (.next c r p) h =
      (add (e.rehead r) >>= fun e' => State.enter η e' h.s >>= fun y => pure (y.1, h.free (c / 4) y.2)) := by
  simp only [Held.answer, hc, hi, he, if_true, if_false, one_ne_zero, Option.elim]
  rfl
theorem held_still {m : Type → Type 1} [Monad m] [LawfulMonad m] (η : Hooks G m) (add : Entry G → m (Entry G)) {x : OnlineMove G}
    (hx : ¬ h.Frees x) : Held.answer η add x h = (fun r => (r.1, { r.2 with buf := h.buf, used := h.used })) <$> Held.answer η add x h := by
  cases x with
  | ora z => simp only [Held.answer, Functor.map_map]
  | look => simp only [Held.answer, Functor.map_map]
  | fastSign => simp only [Held.answer, Functor.map_map]
  | fastNext => simp only [Held.answer, Functor.map_map]
  | peek => simp only [Held.answer, Functor.map_map]
  | next c r p =>
    simp only [Held.answer, Held.shadow]
    split_ifs with h0 h1 h2
    · simp only [Functor.map_map]
    · simp only [Option.elim, map_pure]
    · rcases he : h.buf[c / 4]? with _ | e
      · simp only [Option.elim, map_pure]
      · exact (hx ⟨c, r, p, rfl, h1, h2, by rw [he]; rfl⟩).elim
    · rcases h.buf[(c / 4).unpair.1]? with _ | e
      · simp only [Option.elim, map_pure]
      · dsimp only [Option.elim]
        split <;> simp only [map_pure, Functor.map_map]
    · rcases h.ghosts[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
  | sign c ts msg =>
    simp only [Held.answer, Held.shadow]
    split_ifs
    · simp only [Functor.map_map]
    · rcases h.ghosts[c / 2]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
/-- A move that releases nothing reads no output in the buffer and draws no wide mask. -/
theorem held_other (a b : Bool → X Vals) {x : OnlineMove G} (hx : ¬ h.Frees x) :
    Held.answer (plainHooks b State.ideal) pure x (h.noised z) = (fun r => (r.1, r.2.noised z)) <$> Held.answer (plainHooks a State.ideal) pure x h := by
  cases x with
  | ora z => simp only [Held.answer, Functor.map_map, answer_wide' a b]; rfl
  | look => simp only [Held.answer, Functor.map_map, answer_wide' a b]; rfl
  | fastSign => simp only [Held.answer, Functor.map_map, answer_wide' a b]; rfl
  | fastNext => simp only [Held.answer, Functor.map_map, answer_wide' a b]; rfl
  | peek => simp only [Held.answer, Functor.map_map, answer_wide' a b]; rfl
  | next c r p =>
    simp only [Held.answer, Held.shadow, answer_wide' a b, Held.noised, List.getElem?_map]
    split_ifs with h0 h1 h2
    · simp only [Functor.map_map]
    · simp only [Option.elim, map_pure]
    · rcases he : h.buf[c / 4]? with _ | e
      · simp only [Option.elim, map_pure, Option.map_none]
      · exact (hx ⟨c, r, p, rfl, h1, h2, by rw [he]; rfl⟩).elim
    · rcases h.buf[(c / 4).unpair.1]? with _ | e
      · simp only [Option.elim, map_pure, Option.map_none]
      · simp only [Option.map_some, Option.elim_some, Entry.noised]
        generalize List.find? _ _ = y
        rcases y with _ | j
        · simp only [Option.elim, map_pure]
        · simp only [Option.elim, Functor.map_map]
          rfl
    · rcases h.ghosts[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
  | sign c ts msg =>
    simp only [Held.answer, Held.shadow, answer_wide' a b, Held.noised]
    split_ifs
    · simp only [Functor.map_map]
    · rcases h.ghosts[c / 2]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
end MoulinHelped.Adaptive
