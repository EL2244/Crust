import Ml87.Glaze.Centred.Game.Proof.Sessions.AnswerFacts
-- A copy of `Glaze.Centred.Game.Proof.Sessions.AnswerSane` at the constants of ML-DSA-87.
/-! # Sessions: Answer keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z}

/-- New masks in the table. -/
theorem Sane.masked (H : Sane U Z j g N k t s c) {T : Table Γ} (f : Widens (fun z => ∃ key ct n, z = .mask key ct n) s.table T) :
    Sane U Z j g N k t { s with table := T } c := by
  have e1 (id i b sd) : T (.padCommit id i b sd) = s.table (.padCommit id i b sd) := f.off nofun
  have e2 (id i b sd n) : T (.cellPad id i b sd n) = s.table (.cellPad id i b sd n) := f.off nofun
  have e3 (id tag b mu cms sums) : T (.content id tag b mu cms sums) = s.table (.content id tag b mu cms sums) := f.off nofun
  have bd {id p b l v ct} (h : Bound g k s id p b l v ct) : Bound g k { s with table := T } id p b l v ct := ⟨h.1, (e3 ..).trans h.2⟩
  exact { H with
    pools := fun id p hp => let P := H.pools id p hp
      { P with
        slots := fun b n ω hn e => let ⟨z, hz, o⟩ := P.slots b n ω hn e; ⟨z, hz, { o with }⟩
        provedHidden := fun n l ct ch o hl e => let ⟨a1, b, m, v, a2, a3, a4⟩ := P.provedHidden n l ct ch o hl e
          ⟨a1, b, m, v, a2, bd a3, a4⟩
        closes := by simp only [e1]; exact P.closes
        closed := by simp only [e1, e2]; exact P.closed }
    ledgers := fun l id h e => by
      obtain ⟨hl, p, hp, a1, a2, a3, a4⟩ := H.ledgers l id h e
      refine ⟨hl, p, hp, a1, a2, a3, fun b => ⟨?_, (a4 b).2⟩⟩
      have := (a4 b).1
      revert this
      cases h.stage b with
      | fresh | committed | used => exact _root_.id
      | bound v ct => exact fun x => ⟨bd x.1, x.2⟩
      | scored ct picks o | proved ct n ch os => exact fun x => ⟨x.1.imp fun _ => bd, x.2⟩
    view := by simp only [e1]; exact H.view
    contents := by simp only [e3]; exact H.contents
    commits := by simp only [e1]; exact H.commits }
/-- A new response short of masks. -/
theorem Sane.bared (H : Sane U Z j g N k t s c) {ct n i} (z : Response) (h : i ∉ U.1 ∧ ∃ id b m ch o, ∃ p ∈ s.pools id,
    (n = p.order.number b m ∧ m < p.order.K) ∧ p.proved (n, i, ct, ch, o) ≠ none ∧ stageOf t id b i = some .used) :
    Sane U Z j g N k t { s with bare := update s.bare (ct, n) (update (s.bare (ct, n)) i (some z)) } c :=
  { H with
    pools := fun id p hp => let P := H.pools id p hp
      { P with slots := fun b n ω hn e => let ⟨z, hz, o⟩ := P.slots b n ω hn e; ⟨z, hz, { o with }⟩ }
    bare := fun ct' n' l e => by
      by_cases c : (ct', n') = (ct, n)
      · cases c
        by_cases c : l = i
        · exact c ▸ h
        · exact H.bare _ _ l (by simpa [update_of_ne c] using e)
      · exact H.bare _ _ l (by simpa [update_of_ne c] using e) }
/-- A release, once all hidden members have used the block up. -/
theorem Sane.released (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {id q b z} {n : ℕ} (hq : s.pools id = some q) (hn : n < q.order.K)
    (tw : q.twists (q.order.number b n) ≠ none) (hz : c.1.1 (s.place id (q.order.number b n)) = some z)
    (all : ∀ l ∈ q.set \ U.1, stageOf t id b l = some .used) (count : ∃ F ⊆ answers t.1, c.1.2 + 1 = #F ∧
      ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used) :
    Sane U Z j g N k t s ((update c.1.1 (s.place id (q.order.number b n)) (some { z with released := True }), c.1.2 + 1), c.2) := by
  have next {m y} (e : c.1.1 m = some y) : ∃ r, update c.1.1 (s.place id (q.order.number b n)) (some { z with released := True }) m =
      some { y with released := r } ∧ (r → y.released ∨ m = s.place id (q.order.number b n)) := by
    by_cases x : m = s.place id (q.order.number b n)
    · subst x; obtain rfl := Option.some.inj (hz.symm.trans e); exact ⟨True, update_on, fun _ => .inr rfl⟩
    · exact ⟨y.released, (update_off x).trans e, .inl⟩
  have keep {id' m l ch o} (e : Sent s c id' m l ch o) :
      Sent s ((update c.1.1 (s.place id (q.order.number b n)) (some { z with released := True }), c.1.2 + 1), c.2) id' m l ch o :=
    let ⟨a1, _, a2, a3⟩ := e; let ⟨_, a4, _⟩ := next a2; ⟨a1, _, a4, a3⟩
  exact { H with
    pools := fun id' p hp => let P := H.pools id' p hp
      { P with
        slots := fun b' m ω hm e => by
          obtain ⟨y, hy, o⟩ := P.slots b' m ω hm e
          obtain ⟨r, a1, a2⟩ := next hy
          refine ⟨_, a1, { o with released := fun hr => (a2 hr).elim o.released fun x => ?_ }⟩
          obtain ⟨rfl, x'⟩ := H.place_inj hT hp hq ((P.range _).1 (by simp [e])) (((H.pools id q hq).range _).1 tw) x
          obtain rfl := Option.mem_unique hp hq
          obtain ⟨rfl, -⟩ := number_inj hm hn x'
          exact all
        provedHidden := fun n l ct ch o hl e => let ⟨a1, b, m, v, a2, a3, a4⟩ := P.provedHidden n l ct ch o hl e
          ⟨a1, b, m, v, a2, a3, keep a4⟩
        closed := fun b' e => by
          obtain ⟨v, sd, a1, a2, a3⟩ := P.closed b' e
          refine ⟨v, sd, a1, a2, fun m hm => ?_⟩
          obtain ⟨pads, a4, y, hy, a5⟩ := a3 m hm
          obtain ⟨r, a6, -⟩ := next hy
          exact ⟨pads, a4, _, a6, a5⟩ }
    ledgers := fun l id' h e => by
      obtain ⟨hl, p, hp, a1, a2, a3, a4⟩ := H.ledgers l id' h e
      refine ⟨hl, p, hp, a1, a2, a3, fun b => ⟨?_, (a4 b).2⟩⟩
      have := (a4 b).1
      revert this
      cases h.stage b with
      | fresh | committed | used | bound => exact _root_.id
      | scored ct picks o =>
        refine fun x => ⟨x.1, fun m hm => ?_, x.2.2⟩
        have := x.2.1 m hm
        revert this
        cases picks m
        exacts [_root_.id, keep]
      | proved ct n ch os => exact fun x => ⟨x.1, keep x.2.1, x.2.2⟩
    places := fun m e => H.places m fun x => by
      by_cases y : m = s.place id (q.order.number b n)
      · rw [y, hz] at x; cases x
      · exact e ((update_off y).trans x)
    count := count
    msgs := by
      obtain ⟨a1, F, a2, a3⟩ := H.msgs
      refine ⟨a1, F, a2, fun m hm => ?_⟩
      obtain ⟨y, hy, a4⟩ := a3 m hm
      obtain ⟨r, a5, -⟩ := next hy
      exact ⟨_, a5, a4⟩ }
theorem release_cases (d : Deal Γ.ρ) (m π) : (release N d c m π).2 = c ∨ ∃ z, c.1.1 m = some z ∧
    (release N d c m π).2 = ((update c.1.1 m (some { z with released := True }), c.1.2 + 1), c.2) := by
  unfold release
  rcases c.1.1 m with _ | z
  · exact .inl rfl
  · simp only [Option.elim]; split_ifs; exacts [.inr ⟨z, rfl, rfl⟩, .inl rfl]
/-- The block is used up. -/
theorem Proved.spent {i id b h q ct n ch os} (H : Sane U Z j g N k t s c) (P : Proved g k t s c i id b h q ct n ch os) :
    Sane U Z j g N k (restage t i id h b .used) s c :=
  H.moved (sent := s.sent) P.held P.pool (by simp [P.stage]) (by simp [P.stage]) nofun (let ⟨_, hv⟩ := P.bound; by simp [StageOk, hv.1])
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ => rfl) H.sent (fun _ _ _ _ _ _ z _ _ hz h => ⟨z, hz, h⟩) (fun _ z h => ⟨z, h, rfl⟩)
    (fun _ h => h) rfl rfl

theorem saneAt7 : SaneAt 7 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, rfl⟩ : ∃ i run id b, x = .step i run (.inr (.answer id b)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hx
  refine keepsSane_step fun t R H hi al r hr => .inr (.inr ?_)
  have log (o) := H.logged (.step i run (.inr (.answer id b)) o []) rfl
  by_cases e : ∃ p ∈ (t.2 i).pools id, ∃ ct n ch os, p.stage b = .proved ct n ch os
  swap
  · rw [answer_refused _ _ _ _ _ fun p hp ct n ch os st => e ⟨p, hp, ct, n, ch, os, st⟩] at hr
    rw [mem_lawWith_pure.1 hr, update_eq_self]; exact log _
  obtain ⟨h, hh, ct, n, ch, os, st⟩ := e
  rw [answer_run (fun id x => now_check U Z j g N d a K i id x R) _ _ _ _ _ hh st] at hr
  split_ifs at hr with ok
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    obtain ⟨q, P⟩ := (log .refused).provedAt hh st
    exact P.spent (log _)
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨q, P⟩ := (log (.response y.1)).provedAt hh st
  have H₁ := P.spent (log _)
  have own : stageOf (restage (t.1.add (.step i run (.inr (.answer id b)) (.response y.1) []), t.2) i id h b .used) id b i = some .used := by
    rw [stageOf_restage P.held, if_pos rfl]
  rw [now_respond, P.order] at hy
  obtain ⟨m, hm, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have last {c'} (H' : Sane U Z j g N (keyOf d a).pub _ R.1.1 c') (z) := (H'.masked ((mem_maskRun _ _ _ _ hm).1.mono
    fun _ ⟨_, _, e⟩ => ⟨_, _, _, e⟩)).bared z ⟨hi, id, b, n, ch, os i, q, P.pool, ⟨rfl, P.small⟩, P.proved, own⟩
  split_ifs at hy with all
  swap
  · obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy
    have := last H₁ z
    rw [← e] at this ⊢; exact this
  have e := (PMF.mem_support_pure_iff ..).1 hy
  suffices H' : Sane U Z j g N (keyOf d a).pub _ R.1.1 (release N d R.2.1.1 (R.1.1.place id (q.order.number b n)) _).2 by
    have := last H' (lastBare d R i h.set (q.order.number b n) ct ch
      (release N d R.2.1.1 (R.1.1.place id (q.order.number b n)) (proofOf R.1.1 id (q.order.number b n) ct ch os)).1)
    rw [e] at this ⊢; exact this
  rcases release_cases (c := R.2.1.1) d (R.1.1.place id (q.order.number b n)) (proofOf R.1.1 id (q.order.number b n) ct ch os) with e | ⟨z, hz, e⟩ <;> rw [e]
  · exact H₁
  have used (l) (hl : l ∈ q.set \ U.1) : stageOf (restage (t.1.add (.step i run (.inr (.answer id b)) (.response y.1) []), t.2)
      i id h b .used) id b l = some .used := by
    by_cases c : l = i
    · exact c ▸ own
    · exact used_restage P.held (by simp [st]) (P.used (log _) (all l (mem_erase.2 ⟨c, P.set ▸ hl⟩)))
  obtain ⟨F, a1, a2, a3, a4⟩ := P.count (log _)
  refine H₁.released (rows_T hρ) P.pool P.small P.twists hz used ⟨insert (id, b) F, insert_subset (by simp [answers, Log.add]) a1,
    by rw [card_insert_of_notMem a3, a2], fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨q, P.pool, used⟩
  · obtain ⟨p, hp, a5⟩ := a4 x hx
    exact ⟨p, hp, fun l hl => used_restage P.held (by simp [st]) (a5 l hl)⟩

end Glaze.Game.Sess
