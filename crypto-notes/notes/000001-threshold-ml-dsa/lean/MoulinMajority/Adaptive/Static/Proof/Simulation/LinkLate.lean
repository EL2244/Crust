-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkLate`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkSettle
import MoulinMajority.Adaptive.Static.Proof.Simulation.Moves
open Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l : List KeyState} {C : Crowd G} {j : Party G} {β : Type}

def Covers (g : Oracles) (w : World G) (ds : List (Due G)) (p : Passed' G) (x : PMF (β × State G))
    (y : PMF ((β × State G) × List KeyState)) : Prop := ∀ (F : β × State G → ℝ≥0∞) (F' : (β × State G) × List KeyState → ℝ≥0∞),
  (∀ r s γ l, (r, s) ∈ x.support → Joined g w s ds p γ l → F (r, s) ≤ F' ((r, s.less γ l), l)) → avg x F ≤ avg y F'
theorem covers_pure {r : β} (J : Joined g w s ds p γ l) : Covers g w ds p (PMF.pure (r, s)) (PMF.pure ((r, s.less γ l), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J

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
theorem fill_congr {t : Task G} {x y : Vals} (hj : j ∈ t.parties ∪ t.receivers) (h : j ∈ t.parties → x = y) (o : OutputShares) :
    fill t j x o = fill t j y o := by
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · rfl
  · rw [h (by simpa [Task.receivers] using hj)]
  · by_cases e : j ∈ S
    · rw [h e]
    · funext n; simp only [fill, e, not_false_eq_true, if_true]

variable (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
theorem less_put (c : ℕ) (a : OnlineRun G) : (s.less γ l).put c (a.less γ) = (s.put c a).less γ l := by
  simp only [State.put, State.less, List.map_set]; rfl
include J in
theorem Joined.put {c : ℕ} {a a' : OnlineRun G} (h : s.runs[c]? = some a) (e : a'.party = a.party) (e' : a'.own.1 = a.own.1) :
    Joined g w (s.put c a') ds p γ l := J.grow (keeps_set h e e') (fun _ m => m) (fun _ m => m) fun _ _ _ _ h _ => .inl h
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
include quiet stores befores hG W J in
theorem answer_link (truth : Truth) (x : OnlineMove G) : Covers g w ds p (fixed g (State.answer (plainHooks midWide) x s))
    (onBox G g (State.answer Sim.hooks x (s.less γ l)) l) := by
  cases x with
  | ora z => exact covers_pure J
  | look =>
    have : State.answer Sim.hooks .look (s.less γ l) = (fun r => (r.1, s.less γ l)) <$> State.answer Sim.hooks .look s := by
      simp only [State.answer, State.less, map_pure, List.map_map]; rfl
    rw [this]; exact covers_pure J
  | next c r q =>
    rw [answer_next, answer_next]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _))
        (onBox G g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _) l)
      have put : (s.less γ l).put c ((a.less γ).took r) = (s.put c (a.took r)).less γ l := less_put c (a.took r)
      rcases ht : a.take s.tags (fun _ => False) r q with _ | x | P
      · exact covers_pure J
      · dsimp only; rw [put]; exact covers_pure (J.put ha rfl rfl)
      · dsimp only; rw [put]
        have hm := List.mem_of_getElem? ha
        obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
        rcases (truth G g s _ hG W.tidy a hm C hC).1 r q P ht with rfl | ⟨rfl, re⟩
        · exact covers_pure (J.put ha rfl rfl)
        · obtain ⟨γ', l', e, J'⟩ := settle_link quiet stores befores hG W J hC' (put_get ha (a.took r)) hn re en rfl rfl
            (keeps_set ha rfl rfl) (.inl (map_set_same _ ha rfl)) fun _ => ⟨a, hm, rfl, hn, r, rfl⟩
          rw [fixed_settle g _ _ _ (put_get ha _)]
          exact e ▸ covers_pure J'
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g (match a.result with | some (some pool) => _ | _ => _) l)
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J
      · exact covers_pure J
      · show Covers _ _ _ _ (fixed g (if s.Opens a pool ts then _ else _)) (onBox G g (if s.Opens a pool ts then _ else _) l)
        split_ifs with ho
        · have hm := List.mem_of_getElem? ha
          obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
          obtain ⟨e, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hk ho.1 ho.2.1 ho.2.2.1
          obtain ⟨γ', l', e', J'⟩ := settle_link quiet stores befores hG W J hC' (waved_get s c a pool ts msg) hn re en rfl rfl
            (fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl b hb; ⟨b', List.mem_append_left _ h1, h2⟩)
            (.inr (by show C.at ⟨_, _⟩ < 4; omega)) fun h => absurd h (by show ¬ 4 ≤ C.at ⟨_, _⟩; omega)
          have wv : (s.less γ l).waved c (a.less γ) pool ts msg = (s.waved c a pool ts msg).less γ l := by
            simp only [State.waved, State.less, List.map_append, List.map_set]; rfl
          show Covers _ _ _ _ (fixed g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _))
            (onBox G g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _) l)
          rw [e, wv, less_runs, List.length_map, fixed_settle g _ _ _ (waved_get ..)]
          exact e' ▸ covers_pure J'
        · exact covers_pure J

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
include quiet stores befores hG J in
theorem enter_link (enters : Enters) {a : PrepRun G} {κ I} (R : Ready w g s ds a κ I) :
    Covers g w ds p (fixed g (State.enter (plainHooks midWide) (w.entryAt I a κ) s))
      (onBox G g (State.enter Sim.hooks (World.entryAt { w with committed := p } I a κ) (s.less γ l)) l) := by
  have W := R.well
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters G w ds a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, p[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) J.rids
    simpa [List.getElem?_map, hv] using this
  set C := D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j) with hCd
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_get, hD]; rfl
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party a.transcript.task.parties (w.own a).streams .online) = D.raw a.party := by
    have := congrArg Entry.out he
    simp only [World.entryAt, lookup_of_get nd hv, Option.getD_some] at this
    exact add_right_cancel this
  have he' : World.entryAt { w with committed := p } I' a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ := by
    have h1 := congrArg Entry.runNo he; have h2 := congrArg Entry.revealed he
    simp only [World.entryAt] at h1 h2 ⊢
    rw [J.rids, h1, h2, lookup_of_get (J.rids ▸ nd) hv', ← raw]
    exact congrArg (Entry.mk _ _ _ · _ _) (countP_fst _ (fun x y e => by rw [e]) (by rw [List.map_take, List.map_take, J.rids]))
  obtain ⟨-, -, -, pays⟩ := W.owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  have u : C.Under a.transcript.afterCommit := ⟨len'.ge, up'⟩
  have h0 : C.at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le len'.le
  have ht : a.transcript.afterCommit.task = C.t := u.t
  replace seat : a.party ∈ (a.transcript.afterCommit.task.parties ∪ a.transcript.afterCommit.task.receivers) \ G.corrupt := by
    rwa [Transcript.after_t, Task.after_old, Task.after_new]
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [he] at this
  have re : s.Reached C a.party a.transcript.afterCommit := ⟨u, ht ▸ seat, fun h => absurd h.2 (by omega), fun n hn => absurd hn (by omega),
    fun _ _ _ _ h => absurd h (by omega)⟩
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
  have draw : onBox G g (e'.draw Sim.hooks) l = (fixed g (e.draw (plainHooks midWide))).map (·, l) := by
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
    simp only [State.add, State.less, List.map_append, List.map_singleton, Entry.run]
    congr 6
    show fill a.transcript.afterCommit.task a.party (((s.less γ l).share a.transcript.afterCommit.task a.party).getD 0) e'.out + _ = fill a.transcript.afterCommit.task a.party _ e.out + _ - γ no a.party
    rw [E, add_sub_right_comm, ← this, ht]
    refine congrArg (· + _) (fill_congr (ht ▸ hs.1) (fun h => ?_) _)
    rw [less_share, key _ (mem_sdiff.2 ⟨h, hs.2⟩), Option.map_some, if_pos h]; rfl
  have fl : e.flow = C.flow g a.party a.transcript.afterCommit := entry_flow W.tidy hC u h0 rfl rfl rfl
  intro F F' h
  rw [draw, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun x hx => ?_
  obtain ⟨γ', l', e1, J'⟩ := settle_link quiet stores befores hG W J hC (add_get s (e.run s x)) rfl re en rfl rfl
    (fun b hb => ⟨b, List.mem_append_left _ hb, rfl, rfl⟩) (.inr (by show C.at a.transcript.afterCommit < 4; omega))
    fun h => absurd h (by show ¬ 4 ≤ C.at a.transcript.afterCommit; omega)
  have e2 := fixed_settle g midWide e.flow _ (add_get s (e.run s x))
  rw [show e'.flow = e.flow from rfl, run, less_runs, List.length_map, e2, fl, Up.mean_pure]
  refine (h _ _ _ _ ?_ J').trans_eq ((congrArg (avg · F') e1).trans (Up.mean_pure ..)).symm
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinMajority.Adaptive
