import MoulinHelped.Adaptive.Counted.Proof.Code.SafeBase
import MoulinHelped.Adaptive.Counted.Proof.TablesBase
/-! # The roles that pass at a fall -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G)

theorem source_mem {D : Finset (Party G)} {j i : Party G} {d : Transcript G} (p : i ∈ seats d.task) : Patch.source D j d i ∈ seats d.task := by
  have key (F : Finset (Party G)) (x) (e : x ∈ i :: ((d.task.holders \ F).sort (· ≤ ·)).take (d.task.f + 1)) : x ∈ seats d.task :=
    (List.mem_cons.1 e).elim (· ▸ p) fun e => mem_seats.2 (mem_union_left _ (holders_sub _ (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take e))).1))
  simp only [Patch.source]
  split_ifs
  exacts [key _ _ List.getLastD_mem_cons, key D _ (List.mem_cons.2 ((Nat.lt_or_ge _ _).symm.imp (List.getD_eq_default _ _) fun e => List.getD_eq_getElem _ _ e ▸ List.getElem_mem e)), p, p]
/-- The choice of a source, from the lists before and after the fall. -/
def choice (x : (List (Party G) × List (Party G)) × Party G × Party G) : Party G :=
  if ¬ x.2.1 ∈ x.1.1 then x.2.2 else if x.2.2 = x.2.1 then x.1.2.reverse.getD 0 x.2.2
  else if x.2.2 ∈ x.1.2 then x.1.1.getD (x.1.2.idxOf x.2.2) x.2.2 else x.2.2
theorem choice_made (G : Setup) : Made (2 ^ 11) fun c => ∀ E [Fair G]
    (z : Held (Cost.both (Cost.both (many (seat (G := G)) 256) (many seat 256)) (Cost.both seat seat))), Ev E z.w (choice z.a) seat c (2 ^ 20) :=
  ⟨_, fun E _ z => by unfold choice; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem source_made : Part k (2 ^ 15) (2 ^ 30) 270 (fun _ => seat) seatIn (fun _ _ d i => i ∈ seats d.task)
    fun D j _ d i => Patch.source D j d i :=
  ⟨_, fun E β π _ D j S d w i u hs h p => by
    have := hs.readFallen; have := hs.readParty; have := hs.readSaid; have : Has seat i u := ⟨h⟩
    have f : d.task.f + 1 < 2 ^ 9 := by have := task_f hs.ok; omega
    refine ((call1 ((choice_made G).spec E) (ev_pair (ev_pair ((evSort (S := d.task.holders \ D)).firsts Ev.wantCode le_rfl f)
      ((evSort (S := (d.task.holders \ D).erase j)).firsts Ev.wantCode le_rfl f)) (Ev.want (e := (j, i)) (r := Cost.both seat seat)))).as
      fun _ g => ⟨?_, source_mem p⟩).le (Lin.le π (by decide +kernel))
    simpa [Patch.source, choice, sdiff_insert, List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse, List.head?_eq_getElem?] using g,
  Sized.out.trans (by decide +kernel)⟩
theorem unaudited_made : Made (2 ^ 9) fun g => ∀ E (z : Held (Cost.both (upto 64) audits)),
    Ev E z.w (fun c => c < z.a.1 ∧ ¬ c ∈ z.a.2) (table (sized 2)) g (2 ^ 20) :=
  ⟨_, fun E z => (ev_table (ev_upto (N := 64) (by decide)) (fun c _ => Ev.wantCode) fun c e => ⟨by
    have := z.ok.1.2; simp [code, show ¬ c < z.a.1 by omega], by decide⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lives_made : Part k (2 ^ 13) (2 ^ 24) 4 (fun _ => any (α := Unit)) (fun _ => table (sized 2)) (fun _ _ _ _ => True)
    fun _ _ _ d _ => Patch.Live d :=
  ⟨_, fun E β π _ D j S d w _ u hs _ _ => by
    have := hs.readSaid
    have a : Ev E (pair w u) (d.reply 3).audited audits _ _ :=
      (Ev.caseOption (fun o : Option (Broadcast G) => (o.getD {}).audited) (Ev.want (e := d.past.reverse[2]?) (r := maybe (common β))) (Ev.blank (x := ∅))
        fun r => Ev.want (e := r.a.audited)).as fun _ g => by rwa [Transcript.reply, List.getD_eq_getElem?_getD]
    refine (call1 (f := fun z c => c < z.1 ∧ ¬ c ∈ z.2) (unaudited_made.spec E) (ev_pair (Ev.want (e := d.task.candidates) (r := upto 64)) a)).le ?_
    exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem passed : Passed k :=
  ⟨_, fun E β π _ D j S d w e u hs h _ => by
    have := hs.readSaid; have : Has (same w) () w := ⟨rfl⟩; have : Has (atSeats d.task fun y => diths (nth y)) e u := ⟨h.1⟩
    have : Narrow' (fun y : Fin 64 → Pair => diths (nth y)) (2 ^ 26) := ⟨fun _ _ g => g.1⟩
    refine' (((lives_made k).ev (x := ()) hs (Ev.want (e := ())) (ev_id trivial) trivial).keep fun o q =>
      (evCells (r := fun y => diths (nth y)) (f := Stored.passed D j d e) (((Ev.want (e := seats d.task) (r := many seat 256)).fewer hs.few).among fun _ => id)
        fun i _ => ?a).as fun _ g => ⟨g.1, g.2.2.trans ?b⟩).le ?c
    case a =>
      have : Has _ (Patch.Live d) o := ⟨q⟩
      refine' (ev_pair (atSeats.get (s := fun y => diths (nth y)) (Ev.want (e := e)) (((source_made k).ev hs (Ev.want (e := ())) (Ev.want (e := i.a)) i.ok.2).as fun _ g => g.1)
        (source_mem i.ok.2)) (Ev.want (e := e i.a) (r := fun y => diths (nth y)))).keep fun y g => (ev_lower_fits (N := 64) (r := pairs 70)
          (f := nth (Stored.passed D j d e i.a)) (ev_upto (by decide)) fun c l => ?d).as fun _ p => ⟨p.2.trans (by decide), p.1⟩
      have : Var y (nth (e (Patch.source D j d i.a))) (lower 64 (pairs 70)) .fst 1 := ⟨fun _ => ⟨_, _, rfl, g.1.2, le_rfl⟩⟩
      have : Var y (nth (e i.a)) (lower 64 (pairs 70)) .snd 1 := ⟨fun _ => ⟨_, _, rfl, g.2.2, le_rfl⟩⟩
      exact (Safe.evIte (d := propDecidable _) (Ev.wantCode (e := Patch.Live d c.a)) (fun _ => ev_at (f := nth (e (Patch.source D j d i.a))) Ev.want Ev.wantCode l)
        fun _ => ev_at (f := nth (e i.a)) Ev.want Ev.wantCode l).as fun _ p => by simpa only [nth, dif_pos l, Stored.passed] using p
    case b => exact (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs.few)).trans (by norm_num)
    case c => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
