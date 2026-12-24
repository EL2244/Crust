import MoulinHelped.Adaptive.Counted.Witness.Prep
import MoulinHelped.Adaptive.Counted.Witness.WholeFast
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeAll
/-! # Each state that tidy calls reach stays within the bounds -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Moulin.Proof.Box (X)
open Front
open MoulinHelped.Adaptive.Witness (leaves_bind leaves_map leaves_any leaves_mono leaves_fixed real)
variable {G : Setup} {t : Task G} {B n k : ℕ} {w : World G} {s : State G} {β γ : Type}

structure EarlyRun (a : PrepRun G) : Prop where
  task : a.transcript.task.Ok ∧ Narrow a.transcript.task
  past : ∀ r ∈ a.transcript.past, Written r
  got : (∀ b j, Short (a.own.1.received b j)) ∧ a.own.1.spoiled = ∅ ∧ Past 64 0 a.own.2
  wait : ∀ q ∈ a.wait, ∀ r l, FinePre a.transcript.task Result (q r l)
/-- The bounds after n moves, with room for k more runs and commits. -/
structure Inv (B n k : ℕ) (w : World G) (s : State G) : Prop where
  runs : ∀ a ∈ w.runs, EarlyRun a
  tags : ∀ τ ∈ w.tags, Front.Tagged τ
  tables : ∀ y ∈ w.tables, ∀ j ∉ participants y.1.1, y.1.2.1 j = none
  committed : ∀ y ∈ w.committed, y.2 = 0
  late : Late (max n (2 ^ 256)) B s
  counts : w.runs.length ≤ n ∧ s.runs.length + k ≤ n ∧ w.committed.length + k ≤ n
theorem Inv.rest (u : Inv B n k w s) : Inv B n 0 w s := { u with counts := by have := u.counts; omega }
theorem Inv.next (u : Inv B n 0 w s) : Inv B (n + 1) 1 w s :=
  { u with late := u.late.more (max_le_max_right _ n.le_succ), counts := by have := u.counts; omega }
theorem Inv.set (u : Inv B n k w s) (c) {a : PrepRun G} (h : EarlyRun a) : Inv B n k { w with runs := w.runs.set c a } s :=
  { u with runs := fun b m => (List.mem_or_eq_of_mem_set m).elim (u.runs b) (· ▸ h), counts := by simpa using u.counts }
theorem Inv.later (u : Inv B n 1 w s) {s' : State G} (h : Late (max n (2 ^ 256)) B s') (h' : s'.runs.length ≤ s.runs.length + 1) : Inv B n 0 w s' :=
  { u with late := h, counts := by have := u.counts; omega }
theorem On.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P : β → Prop} {Q} (hp : On s p fun b s' => P b ∧ s' = s)
    (hf : ∀ b, P b → On s (f b) Q) : On s (p >>= f) Q := leaves_bind (fun ⟨b, _⟩ h => by obtain ⟨h, rfl⟩ := h; exact hf b h) hp
theorem On.map {p : StateT (State G) X β} {f : β → γ} {P} {Q : γ → State G → Prop} (hp : On s p P) (h : ∀ b s', P b s' → Q (f b) s') : On s (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact leaves_bind (fun ⟨b, s'⟩ u => h b s' u) hp
/-- The reply fits the task t, and the next state the bounds. -/
abbrev Ends (t : Task G) (B n : ℕ) (r : Response G × World G) (s : State G) : Prop := Said t r.1 ∧ Inv B n 0 r.2 s

theorem after_task (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by
  obtain ⟨_ | ⟨_, _, _, _ | _, _⟩ | _, _⟩ := d <;> rfl
theorem after_participants (t : Task G) : (participants t.afterCommit).length ≤ (participants t).length ∧ ∀ j ∈ participants t.afterCommit, j ∈ participants t := by
  obtain _ | ⟨S, key, K, _ | k, m, T⟩ | _ := t <;> try exact ⟨le_rfl, fun _ => id⟩
  have : (Task.batch S key ⟨K, k + 1, m, T⟩).holders ⊆ S := union_subset (filter_subset ..) fun j h =>
    (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)))).1
  exact ⟨by simpa [participants, Task.afterCommit, Task.parties, Task.receivers] using card_le_card this,
    fun j h => mem_participants.2 ((mem_participants.1 h).imp (this ·) id)⟩
theorem after_tries (ht : t.Ok) : t.afterCommit.attempts ≤ 32 := by
  obtain _ | ⟨_, _, _, _ | _, _⟩ | _ := t <;> first | exact Nat.zero_le _ | exact ht.2.2.2.2.1
theorem said_after {y} (hs : (participants t).length ≤ 256) (h : Said t.afterCommit y) : Said t y := by
  cases y <;> first | exact h | exact ⟨hs, h.2.1, h.2.2.1, fun j u => h.2.2.2.1 j (mt ((after_participants t).2 j) u), fun j u => h.2.2.2.2 j (mt ((after_participants t).2 j) u)⟩
theorem after_past {d : Transcript G} (h : ∀ r ∈ d.past, Written r) : ∀ r ∈ d.afterCommit.past, Written r := fun r m => by
  unfold Transcript.afterCommit at m
  split_ifs at m
  · exact h r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  obtain m | rfl | m := m
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · rw [Transcript.reply, List.getD_eq_getElem?_getD]
    cases e : d.past.reverse[7 - 1]?
    exacts [written_request (ts := []) [] ⟨Nat.zero_le _, nofun⟩ false, h _ (List.mem_reverse.1 (List.mem_of_getElem? e))]
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem short_read (p : Direct G) (h : p.Tidy) (b j) : Short (p.read.received b j) := fun i hi => by
  have (l : List (Party G × List Twin)) (u : Entries l) : vector (given [] l j) i = 0 := by
    refine List.getD_eq_default _ _ (le_trans ?_ hi)
    unfold given
    cases e : l.lookup j with
    | none => exact Nat.zero_le _
    | some v => obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; exact u.2 (j, v) (by simp)
  cases b
  exacts [this _ h.2.1, this _ h.2.2.1]
variable (hG : G.Fit)
include hG
theorem short_receives (ht : t.Ok) (m) {old new : Bool → Party G → Vals} (h : ∀ b j, Short (old b j)) (h' : ∀ b j, Short (new b j)) (b j) :
    Short (t.receives m old new b j) := by
  let _ := Bad.of (G := G) ∅
  unfold Task.receives
  split_ifs with u
  exacts [h' b j, h b j, fun x hx => (if_neg fun v => v.2.not_ge (((sum_le_sum_of_ne_zero fun e _ he => mem_range.2 (by
    by_contra; refine he ?_; unfold Packed.gives; simp only [mem_Icc]; split_ifs <;> omega)).trans
    ((Packed.sizes G t ⟨hG, ht, u⟩).counts.2.2.2.2.2.2 b)).trans hx)).trans (h b j x hx)]
variable [Bad]
theorem early_commit {a : PrepRun G} {κ} (u : Inv B n 1 w s) (ha : EarlyRun a) (hκ : Result κ) : On s (World.commit w real a κ) (Ends a.transcript.task B n) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact ⟨trivial, u.rest⟩
  | some I =>
    simp only [Option.elim]
    have hs := participants_le hG ha.task.1
    have fin (l) (h0 : ∀ y ∈ l, y.2 = 0) (hl : l.length ≤ n) (hI : I ∈ l.map (·.1)) (o : PartyState G) : On s ((·, { w with committed := l }) <$> (real (G := G)).enter
        ⟨a.party, a.transcript.afterCommit, (l.map (·.1)).idxOf I, (l.take ((l.map (·.1)).idxOf I)).countP (·.1.1 matches .keygen _), κ.revealed,
          κ.out a.party o + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) o.streams .online) + (l.lookup I).getD 0 a.party⟩) (Ends a.transcript.task B n) := by
      have no := (List.idxOf_lt_length_of_mem hI).trans_le ((List.length_map _).trans_le (hl.trans (le_max_left n (2 ^ 256))))
      refine .map (late_enter _ u.late (by rw [after_task]; exact (after_participants _).1.trans hs) (by rw [after_task]; exact after_tries ha.task.1) (after_past ha.past)
        (((hκ _ _).add (outs_zero.update (x := .pad) (short_padOver _ _ _ _))).add ?_) no
        ((List.countP_le_length.trans (List.length_take_le ..)).trans_lt no) fun S key ρ e => ?_) fun b s' v =>
          ⟨said_after hs (after_task _ ▸ v.1), { u.later v.2.1 v.2.2.le with committed := h0, counts := by have := u.counts; have := v.2.2; dsimp only; omega }⟩
      · cases e : l.lookup I with
        | none => exact outs_zero
        | some v => obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; obtain rfl : v = 0 := h0 (I, v) (by simp); exact outs_zero
      · have := ha.task.2.2
        rw [after_task] at e
        revert this e
        obtain _ | ⟨_, _, _, _ | _, _⟩ | _ := a.transcript.task <;> rintro ⟨⟩ h
        exact h.2.1.trans_le (le_max_right ..)
    split
    · rename_i h
      obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
      exact .bind (P := (· = w)) ⟨rfl, rfl⟩ fun _ e' => e' ▸ fin _ u.committed (by have := u.counts; omega) (by simp [e]) _
    · exact .bind (P := (· = { w with committed := w.committed ++ [(I, 0)] })) ⟨rfl, rfl⟩ fun _ e' => e' ▸ fin _
        (fun y m => (List.mem_append.1 m).elim (u.committed y) fun e => List.mem_singleton.1 e ▸ rfl) (by simpa using u.counts.2.2) (by simp) _
theorem early_settle (c) {a : PrepRun G} {p} (u : Inv B n 1 w s) (ha : EarlyRun a) (hp : FinePre a.transcript.task Result p) :
    On s (World.settle w real c a p) (Ends a.transcript.task B n) := by
  cases p with
  | send m q => exact ⟨hp.1 _ trivial, { (u.set c (a := (a.send m _ q w.tags).1) { ha with wait := fun _ e => Option.some.inj e ▸ hp.2.2 }).rest with
      tags := tags_send (k := q) u.tags ha.past (hp.1 _ trivial) }⟩
  | done κ => exact early_commit hG (a := { a with result := κ }) (u.set c { ha with }) { ha with } hp
  | fail => exact ⟨trivial, (u.set c ha).rest⟩
  | ask x => exact x.elim
theorem early_begin (j) (ht : Narrow t) (u : Inv B n 0 w s) : On s (begin real j t w) (Ends t B (n + 1)) := by
  simp only [begin]
  refine .bind (P := fun _ => True) ⟨trivial, rfl⟩ fun b _ => ?_
  split
  · rename_i h
    have a : EarlyRun (⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩ : PrepRun G) :=
      ⟨⟨h.1, ht⟩, nofun, ⟨fun _ _ => past_zero, rfl, past_zero⟩, nofun⟩
    exact early_settle hG _ { u.next with
      runs := fun b m => (List.mem_append.1 m).elim (u.runs b) fun e => List.mem_singleton.1 e ▸ a, counts := by simpa using u.counts } a (fine_prep hG h.1 j)
  · exact ⟨trivial, u.next.rest⟩
theorem early_reply (c) {r p} (hr : Written r) (hp : ∀ b j, Short (p.received b j)) (u : Inv B n 1 w s) :
    On s (answer Task.plan real (.reply c r p) w) fun y s' => w.runs[c]?.elim (y.1 = .quiet) (fun a => Said a.transcript.task y.1) ∧ Inv B n 0 y.2 s' := by
  simp only [answer]
  cases ha : w.runs[c]? with
  | none => exact ⟨rfl, u.rest⟩
  | some a =>
    have v := u.runs a (List.mem_of_getElem? ha)
    dsimp only
    split
    · rename_i y hy
      have hy := take_fine (t := a.transcript.task) hy
      split
      swap
      · refine ⟨?_, (u.set c (a := { a with wait := none }) { v with wait := nofun }).rest⟩
        split_ifs <;> cases y <;> first | trivial | exact hy.1 _ rfl
      · rename_i q e
        obtain ⟨q, hq, l, rfl⟩ := hy.2 q (by split_ifs at e; exact e)
        have fin (w') (u : Inv B n 1 w' s) (d) (hd : Past 64 0 d) (named) := early_settle hG c u
          (a := ⟨a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, (⟨named, _, ∅⟩, d), a.log, none, a.result⟩)
          ⟨v.task, fun y m => (List.mem_cons.1 m).elim (· ▸ hr) (v.past y),
            ⟨short_receives hG v.task.1 a.transcript.past.length v.got.1 hp, rfl, hd⟩, nofun⟩ (v.wait q hq r l)
        have dith (w' b) : On s ((real (G := G)).dither w' b) fun d s' => Past 64 0 d ∧ s' = s :=
          leaves_map (fun _ _ => ⟨past_nth _ le_rfl, rfl⟩) (leaves_any _)
        split
        · rename_i I hI
          have new : On s ((fun T => { w with tables := (I, T) :: w.tables }) <$> (real (G := G)).table w) fun w' s' => Inv B n 1 w' s ∧ s' = s := by
            refine .map (P := fun _ s' => s' = s) (leaves_map (fun _ _ => by rfl) (leaves_any _)) fun T _ e =>
              ⟨{ u with tables := fun y m => (List.mem_cons.1 m).elim (fun e j hj => ?_) (u.tables y) }, e⟩
            obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hI
            exact e ▸ if_neg fun v => hj (e ▸ mem_participants.2 (mem_union.1 v))
          split_ifs <;> exact .bind (P := (Inv B n 1 · s)) (by first | exact ⟨u, rfl⟩ | exact new) fun w' u =>
            .bind (by first | exact dith _ _ | exact ⟨v.got.2.2, rfl⟩) fun d hd => fin w' u d hd _
        · split_ifs <;> exact .bind (P := (Inv B n 1 · s)) ⟨u, rfl⟩ fun w' u =>
            .bind (by first | exact dith _ _ | exact ⟨v.got.2.2, rfl⟩) fun d hd => fin w' u d hd _
    · exact ⟨trivial, u.rest⟩
omit hG in
theorem early_abort (c) (u : Inv B n k w s) : On s (answer Task.plan real (.abort c) w) fun y s' =>
    w.runs[c]?.elim (y.1 = .quiet) (fun _ => Aborted y.1) ∧ Inv B n k y.2 s' := by
  simp only [answer]
  cases ha : w.runs[c]? with
  | none => exact ⟨rfl, u⟩
  | some a =>
    have v := u.runs a (List.mem_of_getElem? ha)
    exact ⟨by dsimp only [Option.elim]; split_ifs; exacts [v.got.2.2, trivial], u.set c (a := { a with wait := none }) { v with wait := nofun }⟩
omit hG [Bad] in
theorem early_fall {z : Stand G} (j) (u : Inv B n k z.w z.s) (hl : Linked z.links) : Fallen (z.history j) ∧ Inv B n k (z.without j).w (z.without j).s := by
  refine ⟨⟨fun x m => ?_, fun x m => ?_, fun x m => ?_, fun x m => ?_, fun x m => ?_, fun x m => ?_⟩, { u with
    runs := fun a m => ?_, late := { u.late with runs := fun a m => ?_, waits := fun y m => u.late.waits y (List.mem_of_mem_filter m) }
    counts := by simpa [Stand.without] using u.counts }⟩
  all_goals replace m := List.mem_map.1 m; obtain ⟨y, m, rfl⟩ := m
  exacts [u.tables y (List.mem_of_mem_filter m), (u.runs y (List.mem_of_mem_filter m)).got, (u.late.runs y (List.mem_of_mem_filter m)).own,
    (u.late.stored y (List.mem_of_mem_filter m)).1, hl y (List.mem_of_mem_filter m), u.late.marks y (List.mem_of_mem_filter m),
    { u.runs y m with wait := fun q e => (u.runs y m).wait q (by dsimp only at e; split_ifs at e <;> first | exact e | cases e) },
    by split_ifs; exacts [{ u.late.runs y m with wait := nofun }, u.late.runs y m]]
omit [Bad] in
theorem answer_fits {z : Stand G} (u : Inv B n 0 z.w z.s) (hl : Linked z.links) (x : Call G) (hx : x.Tidy B) :
    Leaves (fun r => Fits z x r.1 ∧ Inv B (n + (!x.isOra).toNat) 0 r.2.w r.2.s ∧ Linked r.2.links) (z.answer x.act) := by
  let _ := Bad.of z.fallen
  have short {l : List Twin} (h : l.length ≤ 2 ^ 22) : Short (vector l) := fun _ e => List.getD_eq_default _ _ (h.trans e)
  cases x with
  | h | a | tie => exact fun _ => ⟨trivial, u, hl⟩
  | start j t l => exact leaves_map (fun _ h => by exact ⟨h.1, h.2, hl⟩) (early_begin hG j hx.1 u)
  | reply c r p l =>
    simp only [Call.act, Stand.answer, Stand.move, host, Functor.map_map]
    exact leaves_map (fun _ h => by exact ⟨h.1, h.2, hl⟩) (early_reply hG c (p := z.names c p.read) ⟨B, r, hx.2.1, rfl⟩
      (fun b j => by unfold Stand.names; split_ifs <;> exact short_read p hx.2.2.1 b j) u.next)
  | abort c =>
    simp only [Call.act, Stand.answer, Stand.move, host, Functor.map_map]
    exact leaves_map (fun _ h => by exact ⟨h.1, h.2, hl⟩) (early_abort c u.next.rest)
  | look => exact ⟨u.tags, u.next.rest, hl⟩
  | next c r p l =>
    simp only [Call.act, Stand.answer, Stand.move, host, answer, StateT.run_map, Functor.map_map]
    exact leaves_map (fun _ h => by exact ⟨h.1, u.next.later h.2.1 (h.2.2.trans_le (Nat.le_succ _)), hl⟩) (late_next c p.read ⟨B, r, hx.2.1, rfl⟩ u.next.late)
  | sign c ts m l => exact leaves_map (fun _ h => by exact ⟨h.1, u.next.later h.2.1 h.2.2, hl⟩) (late_open c hx.2.1 hx.2.2.1 u.next.late)
  | fastSign c ts m x =>
    exact leaves_map (fun _ h => by exact ⟨h.1, u.next.later h.2.1 h.2.2.1, h.2.2.2⟩) (fast_open c hx.2.1 hx.2.2.1 (short hx.2.2.2) u.next.late hl)
  | fastNext c r x =>
    exact leaves_map (fun _ h => by exact ⟨h.1, u.next.later h.2.1 (h.2.2.1.trans (Nat.le_succ _)), h.2.2.2⟩)
      (fast_next c ⟨B, r, hx.2.1, rfl⟩ (short hx.2.2) u.next.late hl)
  | peek c r =>
    simp only [Call.act, Stand.answer, Stand.move, host, answer, StateT.run_map, Functor.map_map]
    exact leaves_map (fun _ h => by exact ⟨h.1, h.2 ▸ u.next.rest, hl⟩) (fast_peek c r.read u.late)
  | watch c =>
    refine ⟨⟨u.late.tags, fun y m => ?_⟩, u.next.rest, hl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    cases e : a.log.head?
    exacts [trivial, (u.late.runs a ha).step _ e]
  | fall j =>
    simp only [Call.act, Stand.answer]
    split_ifs
    exacts [⟨fun _ e => Option.some.inj e ▸ (early_fall j u hl).1, (early_fall j u.next.rest hl).2, hl⟩, ⟨nofun, u.next.rest, hl⟩]
omit [Bad] in
theorem reached_inv {z : Stand G} (h : Front.Reached B n z) : Inv B n 0 z.w z.s ∧ Linked z.links := by
  induction h with
  | init => exact ⟨⟨nofun, nofun, nofun, nofun, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, le_rfl, le_rfl, le_rfl⟩, nofun⟩
  | step x r _ hx hr ih => exact (leaves_fixed _ (answer_fits hG ih.1 ih.2 x hx) r hr.choose_spec).2
omit [Bad] in
theorem sessions_short {z : Stand G} (h : Front.Reached B n z) : ∀ e ∈ z.s.sessions, (code e.2.2.1).size ≤ B := (reached_inv hG h).1.late.sessions
omit hG [Bad]
theorem whole : Whole := fun _ _ _ _ x r hG h hx hr => let u := reached_inv hG h; (leaves_fixed _ (answer_fits hG u.1 u.2 x hx) r hr.choose_spec).1
theorem named : Named := fun _ _ _ _ hG h => let u := (reached_inv hG h).1
  ⟨u.counts.1, u.counts.2.1, fun e y m => max_eq_right e ▸ (u.late.stored y m).2⟩
end MoulinHelped.Adaptive.Counted.Witness
