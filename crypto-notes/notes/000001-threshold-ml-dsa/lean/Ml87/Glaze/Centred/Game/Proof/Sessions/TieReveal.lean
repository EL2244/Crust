import Ml87.Glaze.Centred.Game.Proof.Sessions.RevealEnd
-- A copy of `Glaze.Centred.Game.Proof.Sessions.TieReveal` at the constants of ML-DSA-87.
/-! # Sessions: the move Reveal keeps the tie -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

theorem closing_congr {T T' : Table Γ} (e : ∀ id i b sd, T (.padCommit id i b sd) = T' (.padCommit id i b sd)) (view cl id b S i cm) :
    closing U j T view cl id b S i cm = closing U j T' view cl id b S i cm := by
  simp only [closing, Sim.seeds, e]
theorem closing_seeds {T : Table Γ} {view cl id b S i cm x} (h : x ∈ closing U j T view cl id b S i cm) :
    (id, b) ∉ cl ∧ ∀ l ∈ S.erase i, T (.padCommit id l b (x.2 l)) ≠ none := by
  obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with c
  obtain ⟨sd, k, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold Sim.seeds at k
  split_ifs at k with e
  cases k
  exact ⟨c.1, fun l hl => by have := e.choose_spec l hl; dsimp only at this ⊢; rw [this]; simp⟩
theorem left_open {L : Real Γ} {w : Watch Γ} {cl T i id b v p cm} {q : Pool Γ} (hp : L.pools id = some p) (hc : w.cm (id, b, i) = some cm)
    (e : p.set = q.set ∧ p.order = q.order ∧ p.twists = q.twists) :
    leftOp U j g d a i (.open id b v) (((L, w), cl), T) =
      let last := closing U j w.seen (update w.view (id, b, i) (some v)) cl id b p.set i cm
      (lawWith (tabled g) ((List.finRange q.order.K).forM (earlyAt i id b q last)) T).map fun r => ((L.vault i).seed (id, b), (((L, { w with
        view := update w.view (id, b, i) (some v)
        seen := update w.seen (.padCommit id i b ((L.vault i).seed (id, b))) (w.cm (id, b, i)) }),
        if last.isSome then insert (id, b) cl else cl), r.2)) := by
  have same (x) : early id b p i x = early id b q i x := by unfold early; rw [e.1, e.2.1, e.2.2]
  simp only [leftOp, leftHost, under, reading, watched, real, operate, serve_pure, map_pure, pure_bind, update_eq_self, hp, hc, Watch.note, same]
  generalize closing U j w.seen (update w.view (id, b, i) (some v)) cl id b p.set i cm = last
  rcases last with _ | x
  · have (l : List (Fin q.order.K)) : l.forM (earlyAt i id b q none) = pure () := by
      induction l with
      | nil => rfl
      | cons n l ih => exact ih
    simp only [this, lawWith_pure, PMF.pure_map]; rfl
  · simp only [bind_pure_comp, lawWith_map, PMF.map_comp]; rfl
theorem midOp_open (o) {s : Sim Γ} {i id b v q cm padded} (hq : s.pools id = some q) (made : s.made (id, b, i) = some (cm, padded)) :
    midOp U Z j o K i (.open id b v) s = low (.seed (id, b, i)) >>= fun sd =>
      let last := closing U j s.table (update s.view (id, b, i) (some v)) s.closed id b q.set i cm
      (List.finRange q.order.K).foldlM (midOpening U Z i id b q sd padded last) { s with view := update s.view (id, b, i) (some v) } >>= fun s =>
        pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm)
                           closed := if last.isSome then insert (id, b) s.closed else s.closed }) := by
  simp only [midOp, hq, made]
variable {U Z j g N d a K K'}
/-- The hash of a content: the two sides stay tied, and the simulator changes its table alone. -/
theorem content_op {L R} (ht : Tie U Z d a K K' L R) (i id tag b mu cms sums) :
    Coupled (fun r r' => Halted U Z j K' r.2 r'.2 ∨ r.1 = r'.1 ∧ Tie U Z d a K K' r.2 r'.2 ∧ r'.2.2 = R.2 ∧
        ∃ tb, r'.2.1.1 = { R.1.1 with table := tb }) 1 0
      (leftOp U j g d a i (.ora (.content id tag b mu cms sums)) L) (nowOp U Z j g N d a K i (.ora (.content id tag b mu cms sums)) R) := by
  obtain ⟨⟨⟨L, w⟩, cl⟩, T⟩ := L; obtain ⟨⟨s, m⟩, u⟩ := R
  generalize hy : Ora.content id tag b mu cms sums = y
  have open' : ¬ Secret U L w.cm w.view y := by subst hy; exact fun h => h
  have stop : w.stop = none := ht.stop.1
  rw [left_op U j g d a i _ (fun _ _ _ e => by cases e), now_op]
  simp only [operate, midOp, lawWith_map, link_ora, sim_ora g, PMF.map_comp]
  refine Coupled.map ((tabled_same g ((ht.table y).trans (if_neg open'))).mono ?_ le_rfl le_rfl)
  rintro ⟨v, _⟩ ⟨_, _⟩ ⟨k0, -, k1, k2⟩
  dsimp only at k0 k1 k2; subst k0 k1 k2
  simp only [comp_apply, update_eq_self]
  by_cases c : w.seen y = none ∧ Clash w.seen w.cm w.view y v
  · exact .inl ⟨.coll, by simp only [Watch.note, Watch.asked, Watch.halt, stop, if_neg open', if_pos c, Option.none_or], trivial⟩
  have off {y'} (h : ∀ id tag b mu cms sums, y' ≠ .content id tag b mu cms sums) (T : Table Γ) : update T y (some v) y' = T y' :=
    update_of_ne (hy ▸ h _ _ _ _ _ _) ..
  have o1 (id i b sd) := off (y' := .padCommit id i b sd) fun _ _ _ _ _ _ e => by cases e
  have o2 (id i b sd n) := off (y' := .cellPad id i b sd n) fun _ _ _ _ _ _ e => by cases e
  have o3 (key ct n) := off (y' := .mask key ct n) fun _ _ _ _ _ _ e => by cases e
  refine .inr ⟨trivial, ⟨⟨?_, fun k => k.elim ht.stop.2.1 fun k => c ?_, ht.stop.2.2⟩, ht.lone, ht.ghosts, fun y' => ?_,
    ⟨fun _ _ _ _ => (o1 ..).trans ((ht.seen.1 ..).trans (o1 ..).symm), fun id tag b mu cms sums => ?_, fun id i b sd => ?_⟩, ht.keys,
    fun id => ⟨(ht.pools id).1, fun p hp q hq => let k := (ht.pools id).2 p hp q hq; ⟨k.same, k.entries, k.proved, k.shares, k.draws⟩⟩,
    ?_, ?_, ?_⟩, trivial, _, rfl⟩
  · simp only [Watch.note, Watch.asked, Watch.halt, stop, if_neg open', if_neg c, Option.none_or]
  · have e : ∀ id tag b mu cms sums, w.seen (.content id tag b mu cms sums) = s.table (.content id tag b mu cms sums) := ht.seen.2.1
    subst hy; simpa only [Clash, e] using k
  · show update s.table y (some v) y' = if Secret U L w.cm w.view y' then none else update T y (some v) y'
    by_cases e : y' = y
    · subst e; rw [if_neg open', update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact ht.table y'
  · show update w.seen y (some v) _ = update s.table y (some v) _
    by_cases e : Ora.content id tag b mu cms sums = y
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact ht.seen.2.1 ..
  · show Touched (update w.seen y (some v)) id i b sd ↔ Touched (update s.table y (some v)) id i b sd
    simp only [Touched, o1, o2]; exact ht.seen.2.2 ..
  · simp only [Padded, o1, o2]; exact ht.pending
  · simp only [o3]; exact ht.masks
  · simp only [o3]; exact ht.bare
theorem open_op {t L s s₀ m u i id b h v cm} (hs : Sane U Z j g N (keyOf d a).pub t s₀ u.1.1) (es : ∃ tb, s = { s₀ with table := tb })
    (ht : Tie U Z d a K K' L ((s, m), u)) (hh : (t.2 i).pools id = some h) (ok : h.stage b = .committed cm) :
    Coupled (After U Z j d a K K') 1 0 (leftOp U j g d a i (.open id b v) L) (nowOp U Z j g N d a K i (.open id b v) ((s, m), u)) := by
  obtain ⟨⟨⟨L, w⟩, cl⟩, T⟩ := L; obtain ⟨⟨c, tr⟩, st⟩ := u; obtain ⟨tb, rfl⟩ := es
  obtain ⟨hi, q, hq, e1, e2, e3, e4⟩ := hs.ledgers i id h hh
  obtain ⟨⟨padded, made⟩, view⟩ : (∃ x, s₀.made (id, b, i) = some (cm, x)) ∧ s₀.view (id, b, i) = none := by
    have := (e4 b).1; rwa [ok] at this
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun c => (Option.ne_none_iff_exists'.2 ⟨q, hq⟩) ((ht.pools id).1.1 c)
  have pq := (ht.pools id).2 p hp q hq
  have qk := hs.pools id q hq
  have joined : i ∈ q.joined := (qk.hidden i hi).2.2 (by rw [hh]; simp)
  have lt : b < q.order.blocks := ((e4 b).2 (by rw [ok]; nofun)).2
  obtain ⟨p1, p2, p3, q₀, hq₀, p4, -⟩ := ht.pending id b i _ made view
  obtain rfl : q = q₀ := Option.mem_unique hq hq₀
  have cm0 : w.cm (id, b, i) = some cm := by have := congrFun ht.ghosts.2.2 (id, b, i); dsimp only at this; rw [this, made]; rfl
  have vw : w.view = s₀.view := ht.ghosts.2.1
  have cls : cl = s₀.closed := ht.ghosts.1
  rw [left_open U j g d a hp cm0 ⟨pq.same.1, pq.same.2.1, pq.same.2.2.2.2⟩, now_op, midOp_open U Z j K _ (s := { s₀ with table := tb }) hq made, low, lawWith_call_seq,
    low_seed U Z g N d a c tr st _ p3 p2, PMF.pure_bind]
  have e : closing U j w.seen (update w.view (id, b, i) (some v)) cl id b p.set i cm =
      closing U j tb (update s₀.view (id, b, i) (some v)) s₀.closed id b q.set i cm := by
    rw [vw, cls, pq.same.1]; exact closing_congr U j ht.seen.1 ..
  dsimp only
  rw [e, bind_pure_comp, lawWith_map, PMF.map_comp]
  generalize hl : closing U j tb (update s₀.view (id, b, i) (some v)) s₀.closed id b q.set i cm = last
  have facts (x) (hx : x ∈ last) := closing_seeds U j (hl ▸ hx)
  refine Coupled.map ((coupled_fold _ _ _ (opened_step g N d a (T₀ := T) (c₀ := c) (st₀ := st)
    (s₀ := { s₀ with table := tb, view := update s₀.view (id, b, i) (some v) })
    (t₀ := { tr with law := update tr.law (.seed (id, b, i)) none }) (mem_sdiff.2 ⟨qk.size.2.2 joined, hi⟩)
    fun n => ?_) _ (List.nodup_finRange _) (D := ∅) (by simp) ?_).mono (fun r r' k => .inr ⟨rfl, ?_⟩) le_rfl le_rfl)
  · obtain ⟨e, he, -, -, -, f⟩ := pq.draws i (pq.same.2.2.1 ▸ joined) hi b (pq.same.2.1 ▸ lt) n (by rw [pq.same.2.1]; exact n.2)
    rw [pq.same.1, pq.same.2.1] at f
    obtain ⟨ω, hω, r, hr, f, -⟩ := f _ made
    obtain ⟨z, hz, zk⟩ := qk.slots b n ω n.2 hω
    have im : z.images i = none := by by_contra c; exact (zk.opened i).1 c view
    obtain ⟨r', hr', f'⟩ := p4 n n.2
    cases hr.symm.trans hr'
    refine ⟨ω, z, _, hω, hz, ⟨zk.team.1, zk.team.2.2⟩, im, Option.map_eq_none_iff.1 ((zk.drawn i).1.symm.trans im), by rw [zk.tossed]; simp,
      fun k => ?_, (f view).1, (update_of_ne (fun e => by cases e) ..).trans (f view).2, f'⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 k
    by_contra c; exact (facts x hx).1 (zk.closed.1 c)
  · refine ⟨_, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, nofun, rfl, fun _ _ => rfl, Grown.refl _, fun _ _ => rfl, nofun,
      fun m hm => (hs.places m hm).1, hs.msgs.2⟩
    rintro _ ⟨x, hx, l, hl, n, rfl⟩
    exact (ht.table _).trans (if_neg fun k => (facts x hx).2 l hl ((ht.table (.padCommit id l b (x.2 l))).trans (if_pos k)))
  · refine tie_opened ht hq made view (fun x hx => (facts x hx).2) (by simpa using k) ht.stop.2.1 fun k => k.elim ht.stop.2.2 fun k => ?_
    have sec : i ∉ U.1 ∧ w.cm (id, b, i) ≠ none ∧ w.view (id, b, i) = none ∧ (L.vault i).seed (id, b) = (L.vault i).seed (id, b) :=
      ⟨hi, by rw [cm0]; simp, vw ▸ view, rfl⟩
    rcases k with k | ⟨n, k⟩ <;> exact k ((ht.table _).trans (if_pos sec))
theorem tieAt4 : TieAt 4 := by
  intro Γ _ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, cms, sums, rfl⟩ : ∃ i run id b cms sums, x = .step i run (.inr (.reveal id b cms sums)) := by
    unfold kind at hx; split at hx <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R _ _ hs ht => ?_
  simp only [control]
  split
  · split_ifs with ok
    · simp only [digest, op, bind_assoc, pure_bind]
      iterate 2 rw [lawWith_call_seq, lawWith_call_seq, left_hash, now_hash, PMF.pure_bind, PMF.pure_bind]
      rw [lawWith_call_seq, lawWith_call_seq]
      refine coupled_bind (content_op ht _ _ _ _ _ _ _) fun r r' e => ?_
      rcases e with e | ⟨e, k, e1, e2⟩
      · exact after_halted U Z j g N d a K K' i _ _ e
      obtain ⟨ct, ⟨s, m⟩, u⟩ := r'; subst e1
      rw [lawWith_call_seq, lawWith_call_seq]
      refine coupled_bind (open_op hs e2 k ‹_› ok) fun y y' e' => Coupled.pure ?_
      rcases e' with e' | ⟨e', k⟩
      exacts [.inl e', .inr ⟨by rw [e, e'], k⟩]
    · exact Coupled.pure (.inr ⟨rfl, ht⟩)
  · exact Coupled.pure (.inr ⟨rfl, ht⟩)

end Glaze.Game.Sess
