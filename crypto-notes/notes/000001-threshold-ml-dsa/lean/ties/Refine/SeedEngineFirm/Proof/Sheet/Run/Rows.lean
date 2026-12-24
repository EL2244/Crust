import Refine.SeedEngineFirm.Proof.Sheet.Run.Rounds
import Refine.SeedEngineFirm.Proof.Sheet.Run.Fit
import Refine.SeedEngineFirm.Proof.Sheet.Plain
/-! # The rows of a run -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}
open Vectors
open seed_engine.firm.account.record (Sent Record)
open seed_engine.firm.mirror (Mirror)
variable {S : Type} {inst : Sent S} {sent : S} {closed msg} {left : Left} {k : Course}

theorem marks_spec (h : Online c.P) (h1 : 1 ≤ r) (R : Round) (ha : List.Forall₂ IsLoad R.all.val (loads c.P r)) (ht : nats R.taken.val = c.taken lines r) (a : Slice Bool)
    (la : (worded c.P r).length ≤ a.val.length) : firm.account.course.mark_words R a ⦃ x => x.val.length = a.val.length ∧ ∀ n < a.val.length,
      (x.val[n]! = true ↔ a.val[n]! = true ∨ ∃ i ∈ c.taken lines r, (loads c.P r)[i]!.word = some n) ⦄ := by
  unfold firm.account.course.mark_words firm.account.course.mark_words_loop
  refine index_loop _ (fun j (x : Slice Bool) => x.val.length = a.val.length ∧ ∀ n < a.val.length, (x.val[n]! = true ↔ a.val[n]! = true ∨
    ∃ i ∈ (c.taken lines r).take j, (loads c.P r)[i]!.word = some n)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨x1, x2⟩
    have hj' : j.val < R.taken.val.length := by simpa using hj
    have jl : j.val < (c.taken lines r).length := by rw [← ht]; simpa using hj
    simp only [firm.account.course.mark_words_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ei : (c.taken lines r)[j.val] = i.val := by simp [← ht, hi, nats]
    have lt := (taken_mem (ei ▸ List.getElem_mem jl)).1
    have : i.val < R.all.val.length := ha.length_eq ▸ lt
    step as ⟨l, hl⟩
    have A : IsLoad l (loads c.P r)[i.val] := hl ▸ (List.forall₂_iff_get.1 ha).2 _ this lt
    have ew : l.word.map (·.val) = (loads c.P r)[i.val].word := by rw [A.2]
    simp only [Signers.take_snoc jl, ei, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, getElem!_pos (loads c.P r) i.val lt, ← ew]
    unfold firm.account.course.mark_word
    rcases e' : l.word with _ | n <;> simp only [bind_tc_ok]
    · exact (spec_ok _).2 ⟨_, rfl, x1, by simpa using x2⟩
    · have : n.val < x.val.length := by have := (ask_at (n := n.val) h.facts.1 h1 _ lt (by rw [← ew, e']; rfl)).1; omega
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy, x1], fun m hm => ?_⟩
      rw [hy, Slice.set_val_eq]
      by_cases k : m = n.val
      · simp [k, this]
      · rw [set_other (Ne.symm k), x2 m hm]; simp [Ne.symm k, or_assoc]
  · rintro it it' x e h
    simp only [firm.account.course.mark_words_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by rw [← ht]; simp)] at h⟩
/-- What holds of the state after round r. -/
def After (c : Scene) (r : ℕ) (w : Making) : Prop := (∀ q ∈ c.whole, (step c.P q).round.val ≤ r → (w.rest q).There) ∧
  (r < c.commit → w.ends = []) ∧ (c.check.isSome → c.commit ≤ r → w.ends.length = c.tests.length)
theorem whole_place (h : Staged c p st lines last) {q} (hq : q ∈ c.whole) : q < c.P.steps.val.length ∧ IsWholeRing (step c.P q).ring ∧ (step c.P q).round.val < c.commit := by
  obtain ⟨t, ht, m⟩ := List.mem_flatMap.1 hq
  have cm := (commits_of h.plan h.check.1).2 t ht
  unfold Scene.tests at ht
  unfold Scene.commit
  rcases e : c.check with _ | n <;> simp only [e, Option.elim_none, Option.elim_some] at ht ⊢
  · cases ht
  have lt := h.check.1 n e
  have F := (h.plan.fits (k := (tallies c.P)[n]!) (by rw [getElem!_pos (tallies c.P) n lt]; exact List.getElem_mem lt)).2 t ht
  obtain ⟨a, b⟩ := F.place m
  refine ⟨a, by rw [b]; rcases cm with e | e | e | ⟨_, e, -⟩ <;> simp [e, IsWholeRing], ?_⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem m
    have := (F.levels l (by simpa using hl)).2
    rw [getElem!_pos (nats t.levels.val) l hl] at this
    have := F.weighed.1; simp at hl; omega
  · obtain ⟨u, ma, rfl⟩ := List.mem_map.1 m; exact (F.lasts.2 u ma).2.2
theorem whole_taken (h : Staged c p st lines last) {q} (hq : q ∈ c.whole) :
    ∃ i ∈ c.taken lines (step c.P q).round.val, (loads c.P (step c.P q).round.val)[i]!.carry = .plain q := by
  obtain ⟨lt, wh, -⟩ := whole_place h hq
  have P := h.plan.place lt
  obtain ⟨-, -, -, r1, r2, -, -, -, -, -, -, -, -, -, -, -, pk, -⟩ := P.rules
  have np : (step c.P q).packed = none := Option.eq_none_iff_forall_not_mem.2 fun a ha => by
    rcases (pk a ha).2.2.2.2.1 with e | e | ⟨_, e⟩ | e <;> simp [e, IsWholeRing] at wh
  obtain ⟨n, m⟩ := single_mem ((h.plan.laid.toFramed.mem_places r1 r2).2 ⟨lt, rfl⟩) np
  obtain ⟨q', K, e, -⟩ := whole_single h.plan r1 r2 m (by rwa [(single_is (w := n) lt np).ring])
  obtain rfl : q' = q := by have := K.places.symm.trans (single_is lt np).places; simp at this; exact this.1
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem m
  refine ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, decide_eq_true ?_⟩, by rw [getElem!_pos (loads c.P _) i hi, ei, e]⟩
  rw [Scene.Taken, getElem!_pos (loads c.P _) i hi, ei, K.places, K.senders]
  have s := P.admitted.2.2.2
  rw [if_neg fun b => by simp [(P.bare b).1, IsWholeRing] at wh] at s
  exact ⟨s.1 ▸ (mem_members.1 h.sheet.2.2.1).2, _, List.mem_singleton_self _, .inl hq⟩
variable (W : Words64) [X : Ext] {aes} (hA : Aes X aes) {keys : Option keys.Keys}
include W hA
theorem round_spec (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) (C : IsCourse c lines last k) (hk : Serves c.P keys)
    (hw : c.word = keys.map fun k r n => wordOf aes k (wordLabel (c.views.val.map (bytes ·.val))[0]! r (c.views.val.map (bytes ·.val))[r - 1]!) (preparers c.P) (asks c.P r) n c.j)
    (H : Holding c p s left w) (M : Mirror) (hM : M.plan = c.P ∧ M.store = st) (wait : Waiting aes keys c.P M) (few : M.words.val.length < 2 ^ 41) (r' : Usize)
    (h1 : 1 ≤ r'.val) (h2 : r'.val ≤ last) (A : After c (r'.val - 1) w) {y} (e : roundRows c lines r'.val w = some y) (b : entries y.2.book < 2 ^ 30) :
    firm.account.sheet.Sheet.round inst s keys M (k, c.views) sent left r' ⦃ x s' M' left' => Matches (fun _ _ => True) x y.1 ∧ Holding c p s' left' y.2 ∧
      (∃ z, M' = { M with words := z } ∧ z.val.length ≤ M.words.val.length + 32) ∧ Waiting aes keys c.P M' ∧ (y.1 = .ok () → After c r'.val y.2) ⦄ := by
  unfold firm.account.sheet.Sheet.round
  have O := h.plan
  have r2 := h2.trans h.check.2.2.1
  have ej : s.j.val = c.j := H.sheet.fixed.2.1.trans h.sheet.2.1.symm
  simp only [uncurry_apply_pair, C.plan.1]
  step with ((counts_holds W c.P O.laid).2 r' r2).1 as ⟨a, first, ha, hf⟩
  have le : first.val ≤ a.val.length := by rw [ha, hf, asks]; simp
  step as ⟨m0, e0, l0⟩
  replace l0 : m0.val.length = a.val.length := l0
  step with Words.Primes.tail_mut m0 first (by omega) as ⟨t, back, et, eb⟩
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneBool t _ ((spec_ok _).2 rfl)) fun t1 ⟨_, e1⟩ => ?_
  step as ⟨u, hu⟩
  have lt : u.val < k.rounds.val.length := by rw [C.rounds.1]; omega
  step as ⟨R, hR⟩
  obtain ⟨ra, rt⟩ := C.rounds.2 _ lt
  rw [← hR, show u.val + 1 = r'.val by omega] at ra rt
  have lt1 : t1.val.length = m0.val.length - first.val := by rw [e1, List.length_replicate, Slice.length, et, List.length_drop]
  have l1 : (back t1).slice.val.length = a.val.length := by rw [show (back t1).slice.val = (back t1).val from rfl, eb _ lt1]; simp; omega
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  step with marks_spec O h1 R ra rt (back t1).slice (by omega) as ⟨m, m1, m2⟩
  have mark : ∀ n < a.val.length, (first.val ≤ n ∧ r'.val = c.commit) ∨ (∃ i ∈ c.taken lines r'.val, (loads c.P r'.val)[i]!.word = some n) → m.val[n]! = true := fun n hn k =>
    (m2 n (by omega)).2 (k.imp_left fun k => by
      rw [show (back t1).slice.val = (back t1).val from rfl, eb _ lt1, getElem!_pos _ n (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [e1, List.getElem_replicate, decide_eq_true_eq]
      exact UScalar.eq_of_val_eq (k.2.trans C.check.2.1.symm))
  obtain ⟨p1, p2⟩ := hM
  refine spec_bind (asked_spec W hA keys M (p1 ▸ O) (p1 ▸ hk) (p1 ▸ wait) few c.views r' s.j h1 (p1 ▸ r2) (by have := h.check.2.2.2; omega)
    (by rw [p1, ej]; exact h.sheet.2.2.1) a.deref (by rw [p1, deref_val, ha]) (alloc.vec.Vec.deref ⟨m⟩) (by simp; omega)) fun ⟨d, M1⟩ ⟨a1, ⟨z, a2, a3⟩, a4⟩ => ?_
  simp only [uncurry_apply_pair, deref_val, vec_mk_val, p1, ej, ha] at a1 a2 a4 ⊢
  have live : Live c r'.val d.slice.val fun n => n < a.val.length ∧ m.val[n]! = true ∧ 0 < (asks c.P r'.val)[n]!.count.val := fun f hf n ⟨n1, n2, n3⟩ => by
    rw [hw] at hf
    obtain ⟨key, hkey, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨b1, b2⟩ := a1 key hkey (n2 ▸ by rw [getElem!_pos m.val n (by omega)]; exact List.getElem_mem _)
    have lt : n < d.val.length := by rw [b1, ← ha]; exact n1
    have := b2 n lt
    have view : ∀ i ≤ last, bytes c.views.val[i]!.val = (c.views.val.map (bytes ·.val))[i]! := fun i hi => by simp [hi.trans_lt h.check.2.2.2]
    rw [if_pos ⟨n2, n3⟩, (hk key hkey).2, view 0 (by omega), view _ (by omega)] at this
    refine ⟨lt, this, combine_two.1, fun h l e => ?_⟩
    obtain ⟨v, e1, rfl⟩ := combine_two.2 h l e
    revert e1; unfold askRing; generalize classNo _ = g
    rcases g with _ | _ | _ | _ | g <;> simp [unitRing]; rintro rfl; rfl
  subst a2
  dsimp only
  rw [p2]
  obtain ⟨y1, e1'⟩ : ∃ y1, (c.taken lines r'.val).forM (c.vector r'.val) w = some y1 := by obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, -⟩ := then_some e <;> exact ⟨_, e1⟩
  have room : entries y1.2.book < 2 ^ 30 := by
    obtain ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, e2⟩ := then_some e <;> rw [e1'] at e1 <;> cases e1
    exacts [b, (ends_grows c _ _ _ e2).trans_lt b]
  refine spec_bind (vectors_spec W h T hm C H r' h1 h2 d.slice live (fun i hi n hn => ?_) e1' room) fun ⟨x, s1, d1, l1⟩ ⟨b1, b2, b3, b4, b5, b6⟩ => ?_
  · have lt := (taken_mem hi).1
    rw [getElem!_pos (loads c.P r'.val) i lt] at hn
    obtain ⟨k1, k2⟩ := ask_at O.facts.1 h1 i lt hn
    have pos := O.count_pos h1 r2 (List.getElem_mem lt) (by simp [show _ = some n from hn])
    have := O.count h1 r2 (List.getElem_mem lt)
    exact ⟨by omega, mark n (by omega) (.inr ⟨i, hi, by rwa [getElem!_pos (loads c.P r'.val) i lt]⟩), by
      rw [k2, askFor, Mirror.word_val (by have := usize_big; omega)]; exact pos⟩
  simp only [uncurry_apply_pair]
  obtain ⟨a, w2, e1, rfl⟩ | ⟨_, w2, e1, e2⟩ := then_some e <;> rw [e1'] at e1 <;> cases e1 <;> cases x <;> simp only [Matches] at b1
  · subst b1
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b2, ⟨z, rfl, a3⟩, a4, nofun⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (ends_spec W h T hm C b2 r' first hf _ (fun now f hf' n hn => b3 f hf' n ⟨⟨ha ▸ hn.2, mark n (ha ▸ hn.2) (.inl ⟨hn.1, now⟩), ?_⟩, hf ▸ hn.1⟩)
    (fun k => b4.trans (A.2.1 (by omega))) e2) fun ⟨x, _, l2⟩ ⟨c1, c2, c3, c4⟩ => (spec_ok _).2 ⟨c1, c2, ⟨z, rfl, a3⟩, a4, fun good => ⟨fun q hq le => ?_, ?_, ?_⟩⟩
  · have hn2 := hn.2
    rw [asks, List.length_append, List.length_map] at hn2
    rw [asks, getElem!_pos _ n (by simpa using hn2), List.getElem_append_right (by omega), List.getElem_map, askFor]
    have := count_le O.laid.terms (committed c.P r'.val)[n - (worded c.P r'.val).length]
    rw [Mirror.word_val (by have := usize_big; change wordCount (degreeOf c.P.terms) _ _ ≤ _; omega)]
    generalize (committed c.P r'.val)[n - (worded c.P r'.val).length] = ring
    rcases (degree_of O.laid.terms).1 with e | e | e <;> cases ring <;> simp [wordCount, upto, show deg c.P = _ from e]
  · rw [c3]
    rcases le.eq_or_lt with le | le
    · obtain ⟨i, hi, e⟩ := whole_taken h hq
      rw [le] at hi e
      exact b6 rfl i hi q e (whole_place h hq).2.1
    · exact b5 q (A.1 q hq (by omega))
  · intro lt
    rw [if_neg (by omega)] at c4
    exact c4.trans (b4.trans (A.2.1 (by omega)))
  · intro ch le
    split at c4
    · exact c4 good
    · rw [c4, b4]; exact A.2.2 ch (by simp only [ch, true_and] at *; omega)
theorem rounds_spec (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) (C : IsCourse c lines last k) (hk : Serves c.P keys)
    (hw : c.word = keys.map fun k r n => wordOf aes k (wordLabel (c.views.val.map (bytes ·.val))[0]! r (c.views.val.map (bytes ·.val))[r - 1]!) (preparers c.P) (asks c.P r) n c.j)
    (H : Holding c p s left w) (M : Mirror) (hM : M.plan = c.P ∧ M.store = st) (wait : Waiting aes keys c.P M) (few : M.words.val.length < 2 ^ 40) (A : After c 0 w) {y}
    (e : (List.range' 1 last).forM (roundRows c lines) w = some y) (b : entries y.2.book < 2 ^ 30) :
    firm.account.sheet.Sheet.rounds inst s keys M (k, c.views) sent left ⦃ x s' M' left' => Matches (fun _ _ => True) x y.1 ∧ Holding c p s' left' y.2 ∧
      (∃ z, M' = { M with words := z } ∧ z.val.length ≤ M.words.val.length + 2 ^ 13) ∧ Waiting aes keys c.P M' ∧ (y.1 = .ok () → After c last y.2) ⦄ := by
  unfold firm.account.sheet.Sheet.rounds firm.account.sheet.Sheet.rounds_loop
  have small := h.check.2.2.1.trans_lt h.plan.facts.2.2.1
  have := usize_big
  have lk := C.rounds.1
  simp only [uncurry_apply_pair]
  step as ⟨n, hn⟩
  replace hn : n.val = last + 1 := by rw [← lk]; exact hn
  refine span_loop stepsSize _ (fun r (x : Sheet × Mirror × Left) => ∃ w', Holding c p x.1 x.2.2 w' ∧ (List.range' r (last + 1 - r)).forM (roundRows c lines) w' = some y ∧
    (∃ z, x.2.1 = { M with words := z } ∧ z.val.length ≤ M.words.val.length + 32 * (r - 1)) ∧ Waiting aes keys c.P x.2.1 ∧ After c (r - 1) w') _ _ _ _
    ⟨w, H, e, ⟨_, rfl, by simp⟩, wait, A⟩ ?_ ?_
  · rintro r it it' ⟨s1, M1, l1⟩ r1 r2 e' ⟨w1, a1, a2, ⟨z, a3, a4⟩, a5, a6⟩
    dsimp only at a1 a3 a5
    subst a3
    replace r1 : 1 ≤ r.val := r1
    rw [show last + 1 - r.val = last - r.val + 1 by omega, List.range'_succ] at a2
    obtain ⟨y1, e1'⟩ : ∃ y1, roundRows c lines r.val w1 = some y1 := by obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, -⟩ := then_some a2 <;> exact ⟨_, e1⟩
    have room : entries y1.2.book < 2 ^ 30 := by
      obtain ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, e2⟩ := then_some a2 <;> rw [e1'] at e1 <;> cases e1
      exacts [b, (grows_each (round_grows c lines) _ _ _ e2).trans_lt b]
    simp only [firm.account.sheet.Sheet.rounds_loop.body, e', bind_tc_ok]
    refine spec_bind (round_spec W hA h T hm C hk hw a1 { M with words := z } hM a5 (by dsimp only; omega) r r1 (by omega) a6 e1' room) fun ⟨x, s2, M2, l2⟩ ⟨b1, b2, ⟨z2, b3, b4⟩, b5, b6⟩ => ?_
    simp only [uncurry_apply_pair]
    dsimp only at b3 b4
    obtain ⟨a, w2, e1, rfl⟩ | ⟨_, w2, e1, e2⟩ := then_some a2 <;> rw [e1'] at e1 <;> cases e1 <;> cases x <;> simp only [Matches] at b1
    · subst b1
      simp only [branch_err, passed_on, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, rfl, b2, ⟨z2, b3, by omega⟩, b5, nofun⟩
    · simp only [branch_ok, bind_tc_ok, spec_ok]
      exact .inl ⟨_, rfl, w2, b2, by rw [show last + 1 - (r.val + 1) = last - r.val by omega]; exact e2, ⟨z2, b3, by omega⟩, b5, b6 rfl⟩
  · rintro it it' ⟨s1, M1, l1⟩ e' ⟨w1, a1, a2, ⟨z, a3, a4⟩, a5, a6⟩
    rw [show max (1#usize : Usize).val n.val = last + 1 by simp; omega] at a2 a4 a6
    rw [Nat.sub_self] at a2
    cases a2
    simp only [firm.account.sheet.Sheet.rounds_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, trivial, a1, ⟨z, a3, by omega⟩, a5, fun _ => a6⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
