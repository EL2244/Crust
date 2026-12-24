import MoulinMajority.Adaptive.Counted.Proof.PatchWalk
import MoulinMajority.Adaptive.Counted.Proof.Code.GameLists
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWOwn
import MoulinMajority.Adaptive.Counted.Proof.Code.GameZero
/-! # The runs of a session, found by its nonces -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type} {β : ℕ} {I : SessionId G}

/-- The numbers of runs that the nonces of a session name. -/
def spots (I : SessionId G) : List ℕ := ((seats I.1).map fun j => ((I.2.1 j).bind (·.getLeft?)).getD 0).reverse
/-- An identifier whose numbers of runs are short. -/
def lowRid : Cost.Rep (SessionId G) := fun I w => rid I w ∧ ∀ j i, I.2.1 j = some (.inl i) → i < 2 ^ 300
theorem many_laid (key : α → Val) : ∀ l : List α, many (fun x u => u = key x) l.length l (spine (l.map key))
  | [] => many_nil.2 rfl | _ :: l => many.cons rfl (many_laid key l)
theorem spots_made (G : Setup) : Made 128 fun c => ∀ E [Fair G] (I : SessionId G) w, lowRid I w → Ev E w (spots I) (many cnt 256) c (2 ^ 14) :=
  ⟨_, fun E _ I w ⟨h, low⟩ => by
    have g : Ev E w (seats I.1) (many (fun j u => u = (I.2.1 j).elim (num 0) ncode) 256) (.comp .snd .snd) 3 := ⟨_, _, rfl, by
      rw [h.2.1.1]; refine (many_laid _ _).le ?_
      have := card_old h.2.2.2.1; have := card_new I.1; simp only [seats, Task.partyList, Task.receiverList, List.length_append, length_sort]; omega, le_rfl⟩
    refine (Ev.revMap g (c' := .comp (.ite .fst .snd (.num 0)) .snd) (m' := 5) fun z =>
      (ev_snd (r := fun _ u => u = (I.2.1 z.a).elim (num 0) ncode) (x := ()) z.ok).comp (m' := 3) fun _ e => ?_).le (by
      simp only [sizes]; omega)
    rcases x : I.2.1 z.a with _ | i | i <;> simp only [x, Option.elim, ncode, Sum.elim_inl, Sum.elim_inr] at e <;> subst e
    exacts [⟨_, _, run_else rfl rfl, cnt_of (by decide), le_rfl⟩, ⟨_, _, run_then rfl (by simp [Val.fst]) rfl, cnt_of (low _ i x), le_rfl⟩,
      ⟨_, _, run_else rfl rfl, cnt_of (n := 0) (by decide), le_rfl⟩], Sized.out.trans (by decide +kernel)⟩
theorem mem_spots [Bad] {n} {z : World G} {w} (h : world β n z w) {i : ℕ} {a : PrepRun G} (e : z.runs[i]? = some a) (s : a.transcript.sid = some I) :
    i ∈ spots I := by
  obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 s
  have m := earlies_seat h.2.1 a (List.mem_of_getElem? e)
  exact List.mem_reverse.2 (List.mem_map.2 ⟨a.party, m, by simp [mem_seats.1 m, h.1.1 i a e r g]⟩)
variable (k : Kit G)
theorem inSession_made : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) I wa wI, earlyRun β a wa → rid I wI →
    Ev E (pair wa wI) (a.transcript.sid = some I) (sized 2) c (2 ^ 32 + 2 ^ 19 + 2 * π) :=
  ⟨_, fun E β π _ a I wa wI h h' => by
    have : Has _ a wa := ⟨h⟩
    exact (ev_ridEq (ev a.transcript.sid) (ev_snd h').some).le (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The first run of the session that has a result. -/
theorem find_made : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) I (p : PrepRun G → Bool) wz wI, n < 2 ^ 300 →
    world β n z wz → lowRid I wI → (∀ a, p a ↔ a.transcript.sid = some I ∧ a.result.isSome) →
    Ev E (pair wz wI) (z.runs.find? p) (maybe (earlyRun β)) c (2 ^ 41 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ _ n z I p wz wI lt h hI hp => by
    have : Has _ z wz := ⟨h⟩
    have f : Ev E (pair wz wI) z.runs (earlies β) _ _ := ev z.runs
    rw [List.find?_eq_getElem?_findIdx]
    refine (ev_earlyAt f (ev_findIdx ((ev_snd hI).comp ((spots_made G).spec E I)) ((ev_earlies f h.1.2.1).cnt lt)
      (fun i u q => Ev.caseOption (fun o => ∃ x ∈ o, p x) (ev_earlyAt f.inRound (ev_snd q)) ((ev_false (by simp)).le le_rfl) fun y =>
        ((use2 (ev_snd y.ok) (Ev.soFar hI.1).inRound ((inSession_made k).spec E β π y.a I)).andThen (p' := y.a.result.isSome) (b := 2) fun _ =>
          (ev_snd y.ok).place 5 fun _ u => ⟨u.2.2.2.2.2.2.trans (code_bool _), u.2.2.2.2.2.2 ▸ Small.out _⟩).test (by simp [hp]))
      fun i x e y => mem_spots h e ((hp x).1 y).1)).le (by simp only [sizes]; omega), Sized.out.trans (by decide +kernel)⟩
/-- What the parties of the session hold. -/
theorem view_made : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) d wz wd, world β n z wz → digest β d wd →
    Ev E (pair wz wd) (z.sessionView Task.plan d) (crewAt d.task) c (2 ^ 41 + 2 ^ 11 * π) :=
  ⟨_, fun E β π _ _ n z d wz wd h h' => by
    have : Has _ d wd := ⟨h'⟩
    have mate (j : Held (seatOf d.task)) := use3 (E := E) (v := pair (pair wz wd) j.w) (fetch h) (Ev.soFar h') (ev_snd j.ok.1)
      fun _ _ _ p p' p'' => p''.1 ▸ (mate_made k).spec E β π n z d j.a _ _ p p'
    have blank (v) : Ev E v ((⟨fun _ => none, 0, ∅⟩, 0) : Private G × (ℕ → Pair)) (holding d.task) _ _ :=
      (evEnd.two ((evEnd.two evEnd).two (diths0_made.spec E v))).as (by
        rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, p⟩
        have z₀ : fits (2 ^ 39) (atSeats d.task vals) (0 : Party G → Vals) (num 0) := ⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩
        exact ⟨fun _ _ => get_zero _, ⟨z₀, z₀, rfl⟩, p⟩)
    have g := ev_laidAt (E := E) (v := pair wz wd) (s := 0) (r := holding d.task) (f := (z.sessionView Task.plan d).own) (ev (seats d.task)) fun j => Ev.caseOption
      (fun o : Option (PrepRun G) => o.elim ((⟨fun _ => none, 0, ∅⟩, 0) : Private G × (ℕ → Pair)) (·.own)) (mate j) (blank _)
      fun b => (ev_snd b.ok.1).place 2 fun _ u => (congrArg (holding · b.a.own _) b.ok.2).mp u.2.2.2.1
    exact Ev.le (Ev.as g fun _ u => u.1) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem redo_made : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) I e wa wI we, earlyRun β a wa → rid I wI → dithsAt I.1 e we →
    Ev E (tuple [wa, wI, we]) (Stored.redo I e a) (earlyRun β) c (2 ^ 32 + 2 ^ 20 + 4 * π) :=
  ⟨_, fun E β π _ a I e wa wI we h hI he => by
    have : Has _ a wa := ⟨h⟩; have : Has _ I wI := ⟨hI⟩; have : Has _ e we := ⟨he⟩
    rw [tuple3]
    have q := use2 (E := E) (v := pair wa (pair wI (pair we (num 0)))) (ev a) (ev I) ((inSession_made k).spec E β π a I)
    refine' (Safe.evIte (Ev.want (r := sized 2)) (fun y => ev_running (x := { a with own := (a.own.1, nth (e a.party)) }) h.1.1 h.1.2 (ev a.party)
      (ev a.transcript) (((ev_named (ev a)).two ((ev_handed (ev a)).two (atSeats.get (f := fun j => nth (e j)) ((ev e).as fun _ u => u.1) (ev a.party)
        (rid_task y.2.1 ▸ h.1.1)))).as ?ga) (ev a.log.head?) (ev (waiting a)) (ev a.result)) fun _ => ev a).le ?gb
    case ga => rintro _ ⟨_, _, rfl, p, _, _, rfl, p', p''⟩; exact ⟨p, p', p''⟩
    case gb => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
/-- New streams and dithers for the session. -/
theorem replace_made : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) I T e wz wI wT we, world β n z wz → lowRid I wI →
    streams I.1 T wT → dithsAt I.1 e we → Ev E (pair (pair wz wI) (pair wT we)) (Stored.replace z I T e) (world β n) c (2 ^ 41 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ _ n z I T e wz wI wT we h hI hT he => by
    have f : Ev E (pair (pair wz wI) (pair wT we)) z (world β n) _ _ := fetch h
    have g : Ev E (pair (pair wz wI) (pair wT we)) I lowRid _ _ := fetch hI
    have g' : Ev E (pair (pair wz wI) (pair wT we)) e (dithsAt I.1) _ _ := fetch he
    refine (ev_world (z := Stored.replace z I T e) (fun c a s r y => ?_) (by simpa using h.1.2.1) h.1.2.2
      (ev_mapAt (f := Stored.redo I e) (fun x y => x.party = y.party) (g.comp ((spots_made G).spec E I)) (ev z.runs)
        (fun i _ u q => Ev.caseOption (Option.map (Stored.redo I e)) (ev_earlyAt (ev z.runs).inRound (ev_snd q)) evNone fun y =>
          (use3 (ev_snd y.ok) (g.as fun _ p => p.1).inRound.inRound g'.inRound.inRound ((redo_made k).spec E β π y.a I e)).some)
        ((earlySet_made G).spec E β) (by simp) fun i x s y => (if_neg fun t => y (mem_spots h s t.2.1) : Stored.redo I e x = x))
      (ev z.tags) (use3 (ev z.tables) (g.as fun _ p => p.1) (fetch hT) ((drawSet_made G).spec E z.tables I T)) (ev z.committed) (world_flags f)).le (by
        simp only [sizes]; omega)
    rw [Stored.replace_runs, List.getElem?_map, Option.map_eq_some_iff] at s
    obtain ⟨b, s, rfl⟩ := s
    simpa using h.1.1 c b s r (by simpa using y), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
