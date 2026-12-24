-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkLate`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagDraw
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkSettle
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {j : Party G} {β : Type}

theorem covers_pure {r : β} (J : Joined g w s ds p γ l) (Y : Sided g s (w.crowds ds) γ l) :
    Covers g w ds p (PMF.pure (r, s)) (PMF.pure ((r, s.less γ l), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J Y
abbrev stillHooks : Hooks G X := plainHooks midWide State.ideal

theorem less_share (t : Task G) (j : Party G) : (s.less γ l).share t j =
    (s.share t j).map fun y => if j ∈ t.parties then y - vanishing t.committee j • t.boxKey l else y := by
  have h (key : KeyInfo) : ((s.less γ l).stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) =
      ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).map fun y => y - vanishing key.committee j • boxKey l key.keyNo := by
    rw [State.less, List.find?_map, Option.map_map, Option.map_map]
    refine Option.map_congr fun x hx => ?_
    have hp := List.find?_some hx
    simp only [comp, decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp; rfl
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp [State.share, Task.boxKey]
  all_goals
    unfold State.share; dsimp only; split_ifs with hj
    · rw [h]; rfl
    · rfl
theorem less_takes : (s.less γ l).takes = s.takes := by
  funext t j; rw [State.takes, less_share, Option.isSome_map]; rfl
theorem fill_congr {t : Task G} {x y : MoulinMajority.Vals} (hj : j ∈ t.parties ∪ t.receivers) (h : j ∈ t.parties → x = y) (o : OutputShares) :
    fill t j x o = fill t j y o := by
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · rfl
  · rw [h (by simpa [Task.receivers] using hj)]
  · by_cases e : j ∈ S
    · rw [h e]
    · funext n; simp only [fill, e, decide_false]; cases n <;> rfl

variable (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
  (Y : Sided g s (w.crowds ds) γ l)
theorem less_put (c : ℕ) (a : OnlineRun G) : (s.less γ l).put c (a.less γ) = (s.put c a).less γ l := by
  simp only [State.put, State.less, List.map_set]
theorem later_took {c : ℕ} {a : OnlineRun G} (h : s.runs[c]? = some a) (r : Broadcast G) : s.Later (s.put c (a.took r)) :=
  ⟨keeps_set h rfl rfl id, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
include J Y in
theorem covers_put {c : ℕ} {a : OnlineRun G} (h : s.runs[c]? = some a) (r : Broadcast G) {x : β} :
    Covers g w ds p (PMF.pure (x, s.put c (a.took r))) (PMF.pure ((x, (s.put c (a.took r)).less γ l), l)) :=
  covers_pure (J.grow (later_took h r) fun _ _ _ _ h _ => .inl h) (Y.rise rfl .refl ⟨rfl, rfl, rfl⟩)
theorem map_set_same {α β : Type} (f : α → β) {x : List α} {c : ℕ} {a a' : α} (h : x[c]? = some a) (e : f a' = f a) :
    (x.set c a').map f = x.map f := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.getElem_map f (h := by simpa using hc), List.set_getElem_self]
include W in
theorem Well.crowd {a : OnlineRun G} (ha : a ∈ s.runs) : ∃ C, (w.crowds ds)[a.own.1]? = some C ∧
    (w.crowds ds)[C.no]? = some C ∧ a.own.1 = C.no ∧ (C.t.receivers ≠ ∅ → w.Entered C.base a.party) := by
  obtain ⟨C, hC, -⟩ := W.tidy.runs a ha
  obtain ⟨D, hD, e, e', -⟩ := due_of_crowd hC
  exact ⟨C, hC, W.tidy.at_no hC, e'.symm, fun new => base_of_new e new ▸ W.entered a ha D hD⟩
theorem Joined.test (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) (nb : ¬ C.t matches .batch ..) :
    ∃ K σ, HidesTest s C (γ C.no) K σ := by
  rcases ht : C.t with _ | _ | _
  exacts [⟨_, (J.make hC ht).test⟩, absurd (by rw [ht]) nb, ⟨_, (J.hand hC ht).test⟩]
theorem lag_succ (C : Crowd G) {k : ℕ} (h : 1 ≤ k) : C.lag (k + 1) = C.lag k + 1 := by unfold Crowd.lag; split <;> omega
theorem echo_lag (nb : ¬ C.t matches .batch ..) {k : ℕ} (h : k ∈ Icc 2 5) : C.echo (C.lag k) = C.t.testers := by
  rw [mem_Icc] at h
  unfold Crowd.echo Crowd.lag
  generalize C.t = t at nb
  rcases t with _ | _ | _ <;> dsimp only
  · exact (if_pos (by omega)).trans (if_pos rfl).symm
  · exact absurd rfl nb
  · exact if_pos (by omega)
theorem fly_lag {i d f k'} (nb : ¬ C.t matches .batch ..) (h : (C.flow g i d).head g = .send f k') {k : ℕ} (hk : k ∈ Icc 3 5)
    (e : C.at d = C.lag k) : f = C.tagSent i d k := by
  have D := Crowd.does_fly h
  rw [mem_Icc] at hk
  generalize (C.flow g i d).asks g = z at D
  cases D with
  | key0 ht n | key1 ht n | key2 ht n | key3 ht n | hand0 ht n => simp only [Crowd.lag, ht] at e; omega
  | @tag n _ h1 h2 =>
    rw [mem_Icc] at h1
    obtain rfl : n = k := by rw [h2] at e; unfold Crowd.lag at e; split at e <;> omega
    rfl
  | store _ h2 => rw [h2] at e; unfold Crowd.lag at e; split at e <;> omega
  | load0 ht | load1 ht | wave3 ht | wave4 ht | wave5 ht | wave6 ht | wave7 ht | wave8 ht => exact absurd (by rw [ht]) nb
include W J in
theorem timed_next (hC : (w.crowds ds)[C.no]? = some C) {a : OnlineRun G} (ha : a ∈ s.runs) (hn : a.own.1 = C.no) {r : Broadcast G}
    (re : s.Reached C a.party (a.took r).transcript) (still : s.Undrawn g C.no (C.flow g a.party (a.took r).transcript)) {f k}
    (hf : (C.flow g a.party (a.took r).transcript).head g = .send f k) : Timed s C a.party (a.took r).transcript := fun nb => by
  have u := (W.tidy.fine hC ha hn).under.1
  have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := u.at_cons r
  refine ⟨fun h => by omega, fun h3 h4 => ?_, fun n hn e => ?_⟩
  · obtain ⟨K, σ, H⟩ := J.test hC nb
    obtain ⟨j, d, re', e, -⟩ := H.gap h4
    have l4 : C.lag 4 = _ := lag_succ C (k := 3) (by decide); have l3 : C.lag 3 = _ := lag_succ C (k := 2) (by decide)
    have tg := re'.vouched (C.lag 3) (by omega) a.party (by
      rw [echo_lag nb (by decide)]
      exact mem_sdiff.2 ⟨(re.rows 2 (by decide) nb (by omega)).1, (mem_sdiff.1 re.seat).2⟩)
    obtain ⟨b, hb, e1, e2, had⟩ := W.tidy.has_run hC tg (re'.under.upto _)
    obtain rfl := W.tidy.run_eq hC hb ha e1 e2 hn (.inl ⟨Crowd.not_wave nb, Crowd.not_wave nb⟩)
    have := Crowd.at_mono (C := C) had.pre
    rw [Crowd.at_upto (by omega)] at this; omega
  · have := fly_lag nb hf hn e
    exact (still f k hf n _ _ _ (by rw [this]; rfl)).resolve_left (by rw [mem_Icc] at hn; omega)
include W in
theorem own_early (hC : (w.crowds ds)[C.no]? = some C) {a : OnlineRun G} (ha : a ∈ s.runs) (hn : a.own.1 = C.no) (h : C.at a.transcript < 2) :
    ¬ s.Termed C.no a.party ∧ ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u := by
  have F := W.tidy.fine hC ha hn
  have nw : ¬ C.Wave a.transcript := fun w => by have := w.2; omega
  have nk : ¬ ∃ p, a.result = some (some p) := fun ⟨p, hp⟩ => by have := (F.kept p hp).2.1; omega
  refine ⟨fun ⟨b, hb, e1, e2, p, hp⟩ => ?_, ?_⟩
  · have two := ((W.tidy.fine hC hb e2).kept p hp).2.1
    obtain rfl := W.tidy.run_eq hC hb ha e1 e2 hn (.inl ⟨fun w => by have := w.2; omega, nw⟩)
    omega
  · obtain ⟨u, hu⟩ := F.own
    exact ⟨u, by rw [hu, Crowd.owns, if_neg (show ¬ C.Past a from not_or.2 ⟨nw, nk⟩)]⟩
include quiet stores befores hG W J Y in
theorem answer_link (truth : Truth) (x : OnlineMove G) (long : ¬ (x matches .fastSign .. ∨ x matches .fastNext ..))
    (still : ∀ c r q a P, x = .next c r q → s.runs[c]? = some a → a.take s.tags (fun _ => False) r q = some (.inr P) →
      s.Undrawn g a.own.1 P) :
    Covers g w ds p (fixed g (State.answer stillHooks x s)) (onBox G g (State.answer Sim.hooks x (s.less γ l)) l) := by
  cases x with
  | ora z => exact covers_pure J Y
  | fastSign => exact absurd (.inl rfl) long
  | fastNext => exact absurd (.inr rfl) long
  | peek c r =>
    rw [fixed_peek, onBox_peek, peeked_eq (s := s) (s' := s.less γ l) (by rw [less_runs, List.getElem?_map, Option.isSome_map]) rfl]
    exact covers_pure J Y
  | look =>
    have : State.answer Sim.hooks .look (s.less γ l) = (fun r => (r.1, s.less γ l)) <$> State.answer Sim.hooks .look s := by
      simp only [State.answer, State.less, map_pure, List.map_map]; rfl
    rw [this]; exact covers_pure J Y
  | next c r q =>
    rw [answer_next, answer_next]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _))
        (onBox G g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _) l)
      have put : (s.less γ l).put c ((a.less γ).took r) = (s.put c (a.took r)).less γ l := less_put c (a.took r)
      rcases ht : a.take s.tags (fun _ => False) r q with _ | x | P
      · exact covers_pure J Y
      · dsimp only; rw [put]; exact covers_put J Y ha r
      · dsimp only; rw [put]
        have hm := List.mem_of_getElem? ha
        obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
        rcases (truth G g s _ hG W.tidy a hm C hC).1 r q P ht with rfl | ⟨rfl, re⟩
        · exact covers_put J Y ha r
        · have F := W.tidy.fine hC' hm hn
          have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := F.under.1.at_cons r
          have waits : a.wait ≠ none := fun e => by simp [Run.take, e] at ht
          obtain ⟨γ', l', e, J', Y'⟩ := settle_link quiet stores befores hG W J Y hC' (put_get ha (a.took r)) hn re en rfl rfl
            (later_took ha r) (.inl (map_set_same _ ha rfl)) (fun _ => ⟨a, hm, rfl, hn, r, rfl⟩)
            (fun f k hf => timed_next W J hC' hm hn re (hn ▸ still c r q a _ rfl ha ht) hf)
            (fun ⟨p, hp⟩ => waits (F.kept p hp).2.2.1) fun h => own_early (a := a) W hC' hm hn (by omega)
          rw [fixed_settle g _ _ _ (put_get ha _)]
          exact e ▸ covers_pure J' Y'
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g (match a.result with | some (some pool) => _ | _ => _) l)
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J Y
      · exact covers_pure J Y
      · show Covers _ _ _ _ (fixed g (if s.Opens a pool ts then _ else _)) (onBox G g (if s.Opens a pool ts then _ else _) l)
        split_ifs with ho
        · have hm := List.mem_of_getElem? ha
          obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
          obtain ⟨e, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hk ho.1 ho.2.1 ho.2.2.1
          obtain ⟨-, -, -, S, key, K, hb, -⟩ := (W.tidy.fine hC' hm hn).kept pool hk
          obtain ⟨γ', l', e', J', Y'⟩ := settle_link quiet stores befores hG W J Y hC' (waved_get s c a pool ts msg) hn re en rfl rfl
            ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
              ⟨b', List.mem_append_left _ h1, h2⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
            (.inr (by show C.at ⟨_, _⟩ < 4; omega)) (fun h => absurd h (by show ¬ 4 ≤ C.at ⟨_, _⟩; omega))
            (fun _ _ _ nb => absurd (by rw [hb]) nb) nofun fun h => absurd h (by show ¬ C.at ⟨_, _⟩ < 3; omega)
          have wv : (s.less γ l).waved c (a.less γ) pool ts msg = (s.waved c a pool ts msg).less γ l := by
            simp only [State.waved, State.less, List.map_append, List.map_set]; rfl
          show Covers _ _ _ _ (fixed g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _))
            (onBox G g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _) l)
          rw [e, wv, less_runs, List.length_map, fixed_settle g _ _ _ (waved_get ..)]
          exact e' ▸ covers_pure J' Y'
        · exact covers_pure J Y

theorem countP_fst {α β : Type} (f : α × β → Bool) (hf : ∀ x y, x.1 = y.1 → f x = f y) : ∀ {x y : List (α × β)},
    x.map (·.1) = y.map (·.1) → x.countP f = y.countP f
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [List.countP_cons, List.countP_cons, countP_fst f hf h.2, hf a b h.1]
theorem lookup_of_get {α β : Type} [BEq α] [LawfulBEq α] {x : List (α × β)} (h : (x.map (·.1)).Nodup) {n : ℕ} {a : α} {b : β} (hn : x[n]? = some (a, b)) :
    x.lookup a = some b := by
  induction x generalizing n with
  | nil => cases hn
  | cons y x ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases n with
    | zero => obtain rfl := Option.some.inj hn; simp [List.lookup]
    | succ n =>
      have m : (a, b) ∈ x := List.mem_of_getElem? hn
      have ne : (a == y.1) = false := beq_eq_false_iff_ne.2 fun e => h.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)
      obtain ⟨y1, y2⟩ := y
      rw [List.lookup_cons, ne]; exact ih h.2 hn
theorem entry_flow {e : Entry G} (Y : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) (u : C.Under e.transcript)
    (h0 : C.at e.transcript = 0) (no : e.runNo = C.no) (of : e.keyNo = C.of) (told : e.revealed = C.told) : e.flow = C.flow g e.party e.transcript := by
  obtain ⟨-, -, h1, h4, -⟩ := Y.crowds.2 _ C hC
  have r1 : e.transcript.reply 1 = C.base.reply 1 := (u.pre.reply (by omega)).symm
  unfold Entry.flow Crowd.flow
  rw [u.t, h0, no, of, told, r1]
  rcases ht : C.t with _ | _ | _
  · rfl
  · rw [← u.pre.reply (k := 4) (by have := h4 (by rw [ht]; rfl); omega)]; rfl
  · rfl
theorem entry_other (W : Well w g s ds) {q : Passed' G} (rids : q.map (·.1) = w.committed.map (·.1)) {a : PrepRun G} {κ I no v}
    {D : Due G} (hv : w.committed[no]? = some (I, v)) (he : w.entryAt I a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩) :
    ∃ v', q[no]? = some (I, v') ∧
      World.entryAt { w with committed := q } I a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ := by
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, q[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) rids
    simpa [List.getElem?_map, hv] using this
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) = D.raw a.party := by
    have := congrArg Entry.out he
    simp only [World.entryAt, lookup_of_get nd hv, Option.getD_some] at this
    exact add_right_cancel this
  refine ⟨v', hv', ?_⟩
  have h1 := congrArg Entry.runNo he; have h2 := congrArg Entry.revealed he
  simp only [World.entryAt] at h1 h2 ⊢
  rw [rids, h1, h2, lookup_of_get (rids ▸ nd) hv', ← raw]
  exact congrArg (Entry.mk _ _ _ · _ _) (countP_fst _ (fun x y e => by rw [e]) (by rw [List.map_take, List.map_take, rids]))
include quiet stores befores hG J Y in
theorem enter_link (enters : Enters) {a : PrepRun G} {κ I} (R : Ready w g s ds a κ I) :
    Covers g w ds p (fixed g (State.enter stillHooks (w.entryAt I a κ) s))
      (onBox G g (State.enter Sim.hooks (World.entryAt { w with committed := p } I a κ) (s.less γ l)) l) := by
  have W := R.well
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters G w ds a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  obtain ⟨v', hv', he'⟩ := entry_other W J.rids hv he
  set C := D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j) with hCd
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_get, hD]; rfl
  obtain ⟨-, -, -, pays⟩ := W.owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  have u : C.Under a.transcript.afterCommit := ⟨len'.ge, up'⟩
  have h0 : C.at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le len'.le
  have ht : a.transcript.afterCommit.task = C.t := u.t
  replace seat : a.party ∈ (a.transcript.afterCommit.task.parties ∪ a.transcript.afterCommit.task.receivers) \ G.corrupt := by
    rwa [Transcript.after_t, Task.after_old, Task.after_new]
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [he] at this
  have re : s.Reached C a.party a.transcript.afterCommit := ⟨u, ht ▸ seat, fun h => absurd h.2 (by omega), fun n hn => absurd hn (by omega),
    fun k hk _ h => absurd h (by omega), fun h => absurd h.1.2 (by omega)⟩
  have en (new : C.t.receivers ≠ ∅) : w.Entered C.base a.party := by
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 R.run.1
    rw [← ht, Transcript.after_t, Task.after_new] at new
    rw [Transcript.after_plain (Task.plain_of_new new)] at u
    exact ⟨a, (mate_congr (u.rid (W.tidy.crowds.2 _ C hC).2.2.1)).symm.trans
      ((W.sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1, by rw [R.run.2.1]; rfl⟩
  have key : ∀ j ∈ C.t.parties \ G.corrupt, s.share C.t j = some (D.key j) := (W.keys no D hD).1
  have hs := (mem_sdiff.1 seat)
  rw [he, he', enter_eq, enter_eq, fixed_bind, onBox_bind]
  set e : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩
  set e' : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩
  have draw : onBox G g (e'.draw Sim.hooks) l = (fixed g (e.draw stillHooks)).map (·, l) := by
    unfold Entry.draw; dsimp only [e, e']; split
    · show onBox G g (if _ then _ else _) l = (fixed g (if _ then _ else _)).map _
      split_ifs
      exacts [(PMF.pure_map (·, l) 0).symm, onBox_boxed ..]
    · exact (PMF.pure_map (·, l) 0).symm
  have E : fill a.transcript.afterCommit.task a.party ((s.share a.transcript.afterCommit.task a.party).getD 0) e.out = C.E a.party := by
    rw [ht, fill_congr (y := D.key a.party) (ht ▸ hs.1) fun h => by rw [key _ (mem_sdiff.2 ⟨h, hs.2⟩)]; rfl]
    simp only [hCd, Due.crowd, hv]; rfl
  have run (x) : (s.less γ l).add (e'.run (s.less γ l) x) = (s.add (e.run s x)).less γ l := by
    have := J.due no D C _ hD hC hv' a.party (ht ▸ seat) fresh
    simp only [State.add, State.less, List.map_append, List.map_singleton, Entry.run, OnlineRun.less]
    congr 6
    show fill a.transcript.afterCommit.task a.party (((s.less γ l).share a.transcript.afterCommit.task a.party).getD 0) e'.out + _ = fill a.transcript.afterCommit.task a.party _ e.out + _ - γ no a.party
    rw [E, add_sub_right_comm, ← this, ht]
    refine congrArg (· + _) (fill_congr (ht ▸ hs.1) (fun h => ?_) _)
    rw [less_share, key _ (mem_sdiff.2 ⟨h, hs.2⟩), Option.map_some, if_pos h]; rfl
  have fl : e.flow = C.flow g a.party a.transcript.afterCommit := entry_flow W.tidy hC u h0 rfl rfl rfl
  intro F F' h
  rw [draw, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun x hx => ?_
  have tm : Timed s C a.party a.transcript.afterCommit := fun nb => by
    have l3 : C.lag 3 = _ := lag_succ C (k := 2) (by decide)
    refine ⟨fun _ hi h3 => ?_, fun h => by omega, fun k hk h => by rw [mem_Icc] at hk; unfold Crowd.lag at h; split at h <;> omega⟩
    obtain ⟨K, σ, H⟩ := J.test hC nb
    obtain ⟨⟨j, d, re', e3⟩, -⟩ := H.key h3
    obtain ⟨b, hb, e1, e2⟩ := W.tidy.testers_in hC hG nb re' (by omega) a.party (mem_sdiff.2 ⟨hi, hs.2⟩)
    exact fresh b hb e1 e2
  obtain ⟨γ', l', e1, J', Y'⟩ := settle_link quiet stores befores hG W J Y hC (add_get s (e.run s x)) rfl re en rfl rfl
    ⟨fun b hb => ⟨b, List.mem_append_left _ hb, rfl, rfl, id⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
    (.inr (by show C.at a.transcript.afterCommit < 4; omega)) (fun h => absurd h (by show ¬ 4 ≤ C.at a.transcript.afterCommit; omega)) (fun _ _ _ => tm) nofun
    fun _ => ⟨fun ⟨b, hb, e1, e2, _⟩ => fresh b hb e1 e2, x, congrArg (· + _) E⟩
  have e2 := fixed_settle g midWide (pad := State.ideal) e.flow _ (add_get s (e.run s x))
  rw [show e'.flow = e.flow from rfl, run, less_runs, List.length_map, e2, fl, Up.mean_pure]
  refine (h _ _ _ _ ?_ J' Y').trans_eq ((congrArg (avg · F') e1).trans (Up.mean_pure ..)).symm
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem mid_still (y : OnlineMove G) (still : ∀ c r x a Q, y = .next c r x → s.runs[c]? = some a →
    a.take s.tags (fun _ => False) r x = some (.inr Q) → s.Undrawn g a.own.1 Q) :
    fixed g (State.answer midHooks y s) = fixed g (State.answer stillHooks y s) := by
  cases y with
  | ora z => rfl
  | look => rfl
  | peek c r => rw [fixed_peek_of g (fun _ => rfl), fixed_peek_of g fun _ => rfl]
  | next c r x => exact UpTag.next_still fun b P h1 h2 f k n of x y e1 e2 => not_not.2 (still _ _ _ b P rfl h1 h2 f k e1 n of x y e2)
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    split
    · rfl
    split
    · split_ifs
      · rw [UpTag.settle_still (waved_get ..) fun f k n of x y e1 e2 => (by cases e1; cases e2), fixed_settle g _ _ _ (waved_get ..)]
      · rfl
    · rfl
  | fastSign c ts msg x =>
    rw [answer_brief, answer_brief]
    split
    · rfl
    split
    · split_ifs
      · rw [fixed_brief g (fun _ => rfl) x _ _ (briefed_get ..), fixed_brief g (fun _ => rfl) x _ _ (briefed_get ..)]; rfl
      · rfl
    · rfl
  | fastNext c r x =>
    rw [answer_onward, answer_onward]
    split
    · rename_i a k ha _
      rw [fixed_brief g (fun _ => rfl) x _ _ (onward_get ha r), fixed_brief g (fun _ => rfl) x _ _ (onward_get ha r)]; rfl
    · rfl
theorem tag_asks {i d f k n of x y} (h : (C.flow g i d).head g = .send f k) (e : f.step = .tag n of x y) : (C.flow g i d).asks g = [] := by
  have D := C.does g i d
  rw [h] at D
  generalize (C.flow g i d).asks g = z at D
  cases D <;> first | rfl | cases e
include hG in
theorem mid_enter (enters : Enters) {a : PrepRun G} {κ I} {q : Passed' G} (R : Ready w g s ds a κ I) (M : Mirrors w s ds q) :
    fixed g (State.enter midHooks (World.entryAt { w with committed := q } I a κ) s) = fixed g (State.enter stillHooks (w.entryAt I a κ) s) := by
  have W := R.well
  obtain ⟨no, D, v, hD, hv, he, -, -, seat, -⟩ := enters G w ds a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  obtain ⟨v', hv', he'⟩ := entry_other W M.rids hv he
  have hC : (w.crowds ds)[no]? = some (D.crowd no (w.of no) v) := by rw [crowds_get, hD, hv]; rfl
  obtain ⟨y, hy, hr, -⟩ := W.owes.get hD
  obtain rfl : y = (I, v) := Option.some.inj (hy.symm.trans hv)
  have ht : a.transcript.afterCommit.task = (D.crowd no (w.of no) v).t := by
    show _ = D.base.afterCommit.task
    rw [Transcript.after_t, Transcript.after_t, ← rid_task R.run.2.2, rid_task hr]
  replace seat : a.party ∈ (a.transcript.afterCommit.task.parties ∪ a.transcript.afterCommit.task.receivers) \ G.corrupt := by
    rwa [Transcript.after_t, Task.after_old, Task.after_new]
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [he] at this
  have hs := mem_sdiff.1 seat
  have key (h : a.party ∈ a.transcript.afterCommit.task.parties) : (s.share a.transcript.afterCommit.task a.party).getD 0 = D.key a.party := by
    rw [ht, show s.share (D.crowd no (w.of no) v).t a.party = _ from (W.keys no D hD).1 _ (mem_sdiff.2 ⟨(ht ▸ h : _ ∈ (D.crowd no (w.of no) v).t.parties), hs.2⟩)]; rfl
  have due := M.due no D _ _ hD hC hv' a.party (ht ▸ seat) fresh
  rw [he, he', enter_eq, enter_eq, fixed_bind, fixed_bind]
  refine congrArg₂ _ (by unfold Entry.draw; rfl) (funext fun u => ?_)
  have run : Entry.run ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ s u =
      Entry.run ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩ s u := by
    simp only [Entry.run]
    rw [fill_congr hs.1 key, fill_congr hs.1 key, ht]
    exact congrArg (fun o => (⟨_, _, (no, o + _), _, _, _⟩ : OnlineRun G)) due
  rw [run, UpTag.settle_still (add_get ..) fun f k n of x y e1 e2 => ?_, fixed_settle g _ _ _ (add_get ..)]
  · rfl
  · unfold Entry.flow at e1
    split at e1 <;> cases e1 <;> cases e2
end MoulinHelped.Adaptive
