import Ml87.Glaze.Joined.Proof.Session.RevealEnd
import Ml87.Glaze.Joined.Proof.Session.StepsTie
-- A copy of `Glaze.Joined.Proof.Session.TieReveal` at the constants of ML-DSA-87.
/-! # Sessions: the move Reveal keeps the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

theorem left_open {L : Real Γ} {w : Watch Γ} {cl T i id b msg e p cm} {q : Pool Γ} (hp : L.pools id = some p) (hc : w.cm (id, b, i) = some cm)
    (eq : p.set = q.set ∧ p.order = q.order) :
    leftOp U j g d a i (.open id b msg e) (((L, w), cl), T) =
      let last := closing U j w.seen (update w.view (id, b, i) (some (msg, e))) cl id b p.set p.order i cm
      (lawWith (tabled g) ((List.finRange q.order.K).forM (earlyAt i id b q last)) T).map fun r => ((L.vault i).seed (id, b), (((L, { w with
        view := update w.view (id, b, i) (some (msg, e))
        seen := update w.seen (.padCommit id i b ((L.vault i).seed (id, b))) (w.cm (id, b, i)) }),
        if last.isSome then insert (id, b) cl else cl), r.2)) := by
  have same (x) : early id b p i x = (List.finRange q.order.K).forM (earlyAt i id b q (some x)) := by
    unfold early; rw [eq.1, eq.2]
    refine congrArg _ (funext fun n => ?_)
    simp only [earlyAt, steering, Option.bind_some]
    cases x.2.1 n <;> simp
  simp only [leftOp, leftHost, under, reading, watched, real, operate, serve_pure, map_pure, pure_bind, update_eq_self, hp, hc, Watch.note, same]
  generalize closing U j w.seen (update w.view (id, b, i) (some (msg, e))) cl id b p.set p.order i cm = last
  rcases last with _ | x
  · have (l : List (Fin q.order.K)) : l.forM (earlyAt i id b q none) = pure () := by
      induction l with
      | nil => rfl
      | cons n l ih => exact ih
    simp only [this, lawWith_pure, PMF.pure_map]; rfl
  · simp only [bind_pure_comp, lawWith_map, PMF.map_comp]; rfl
theorem midOp_open (o) {s : Sim Γ} {i id b msg e q ω cm padded} (hq : s.pools id = some q) (hω : q.spins b = some ω) (made : s.made (id, b, i) = some (cm, padded)) :
    midOp U Z j o K i (.open id b msg e) s = low (.seed (id, b, i)) >>= fun sd =>
      let last := closing U j s.table (update s.view (id, b, i) (some (msg, e))) s.closed id b q.set q.order i cm
      (List.finRange q.order.K).foldlM (midOpening U Z i id b q ω sd padded last) { s with view := update s.view (id, b, i) (some (msg, e)) } >>= fun s =>
        pure (sd, { s with table := update s.table (.padCommit id i b sd) (some cm)
                           closed := if last.isSome then insert (id, b) s.closed else s.closed }) := by
  simp only [midOp, hq, hω, made]
variable {U Z j g N d a K K'}
/-- A call of a typed oracle by a party: the two sides stay tied, and the simulator changes its table alone. -/
theorem ora_op {L R} (ht : Tie U Z d a K K' L R) (i z) :
    Coupled (fun r r' => After U Z j d a K K' r r' ∧ r'.2.2 = R.2 ∧ ∃ tb, r'.2.1.1 = { R.1.1 with table := tb }) 1 0
      (leftOp U j g d a i (.ora z) L) (nowOp U Z j g N d a K i (.ora z) R) := by
  have e1 : leftOp U j g d a i (.ora z) L = (tabled g (.inr z) L.2).map fun r => (r.1, ((L.1.1.1, L.1.1.2.asked U L.1.1.1 z r.1), L.1.2), r.2) := by
    rw [left_op U j g d a i _ (fun _ _ _ _ e => by cases e)]
    simp only [operate, lawWith_map, link_ora, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp_apply, update_eq_self]; rfl
  have e2 : nowOp U Z j g N d a K i (.ora z) R = (tabled g (.inr z) R.1.1.table).map fun r =>
      (r.1, ({ R.1.1 with table := r.2 }, R.1.2.note R.1.1 { R.1.1 with table := r.2 } (.ora z) r.1), R.2) := by
    rw [now_op]; simp only [midOp, sim_ora g, PMF.map_comp]; rfl
  rw [e1, e2]
  refine coupled_right (ht.ora z) fun r hr => ?_
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨rfl, _, rfl⟩
theorem open_op {t L s s₀ m u i id b h msg e} (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hs : Sane U Z j g N (keyOf d a).pub t s₀ u.1.1) (es : ∃ tb, s = { s₀ with table := tb })
    (ht : Tie U Z d a K K' L ((s, m), u)) (hh : (t.2 i).pools id = some h) (ok : h.stage b = .committed) :
    Coupled (After U Z j d a K K') 1 0 (leftOp U j g d a i (.open id b msg e) L) (nowOp U Z j g N d a K i (.open id b msg e) ((s, m), u)) := by
  obtain ⟨⟨⟨L, w⟩, cl⟩, T⟩ := L; obtain ⟨⟨c, tr⟩, st⟩ := u; obtain ⟨tb, rfl⟩ := es
  obtain ⟨hi, q, hq, e1, e2, e3, e4⟩ := hs.ledgers i id h hh
  obtain ⟨made', view⟩ : s₀.made (id, b, i) ≠ none ∧ s₀.view (id, b, i) = none := by have := (e4 b).1; rwa [ok] at this
  obtain ⟨-, -, joined, lt, hω⟩ := hs.made_tag made' hq
  obtain ⟨⟨cm, padded⟩, made⟩ := Option.ne_none_iff_exists'.1 made'
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 hω
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun c => (Option.ne_none_iff_exists'.2 ⟨q, hq⟩) ((ht.pools id).1.1 c)
  have pq := (ht.pools id).2 p hp q hq
  have qk := hs.pools id q hq
  obtain ⟨y, hy, Y⟩ := qk.blocks b ω hω
  obtain ⟨p1, p2, p3, q₀, hq₀, p4, -⟩ := ht.pending id b i _ made view
  obtain rfl : q = q₀ := Option.mem_unique hq hq₀
  have cm0 : w.cm (id, b, i) = some cm := by have := congrFun ht.ghosts.2.2 (id, b, i); dsimp only [commits] at this; rw [this, made]; rfl
  have vw : w.view = s₀.view := ht.ghosts.2.1
  have cls : cl = s₀.closed := ht.ghosts.1
  rw [left_open U j g d a hp cm0 ⟨pq.same.1, pq.same.2.1⟩, now_op, midOp_open U Z j K _ (s := { s₀ with table := tb }) hq hω made, low, lawWith_call_seq,
    low_seed U Z g N d a c tr st _ p3 p2, PMF.pure_bind]
  have e' : closing U j w.seen (update w.view (id, b, i) (some (msg, e))) cl id b p.set p.order i cm =
      closing U j tb (update s₀.view (id, b, i) (some (msg, e))) s₀.closed id b q.set q.order i cm := by
    rw [vw, cls, pq.same.1, pq.same.2.1]; exact closing_congr ht.seen.1 ..
  dsimp only
  rw [e', bind_pure_comp, lawWith_map, PMF.map_comp]
  generalize hl : closing U j tb (update s₀.view (id, b, i) (some (msg, e))) s₀.closed id b q.set q.order i cm = last
  have facts (x) (hx : x ∈ last) : (id, b) ∉ s₀.closed ∧ ∀ l ∈ q.set.erase i, tb (.padCommit id l b (x.2.2 l)) ≠ none :=
    let ⟨f1, _, _, _, _, _, _, f2, _⟩ := closing_some (hl.trans hx); ⟨f1, fun l hl => (f2 l hl).2.trans_ne (f2 l hl).1⟩
  refine Coupled.map ((coupled_fold _ _ _ (opened_step g N d a (T₀ := T) (c₀ := c) (y₀ := y) (st₀ := st)
    (s₀ := { s₀ with table := tb, view := update s₀.view (id, b, i) (some (msg, e)) })
    (t₀ := { tr with law := update tr.law (.seed (id, b, i)) none }) (mem_sdiff.2 ⟨qk.size.2.2 joined, hi⟩) ⟨Y.team.1, Y.team.2.2⟩
    (fun z l n k o => hs.counted_room hT hy k (by rw [Y.team.2.2]; exact n.2) o)
    fun n => ?_) _ (List.nodup_finRange _) (D := ∅) (by simp) ?_).mono (fun r r' k => .inr ⟨rfl, ?_⟩) le_rfl le_rfl)
  · obtain ⟨en, he, -, -, -, f⟩ := pq.draws i (pq.same.2.2.1 ▸ joined) hi b (pq.same.2.1 ▸ lt) n (by rw [pq.same.2.1]; exact n.2)
    rw [pq.same.1, pq.same.2.1] at f
    obtain ⟨ω', hω', r, hr, f, -⟩ := f made'
    obtain rfl : ω = ω' := Option.some.inj (hω.symm.trans hω')
    have zk := Y.slots n n.2
    have im : (y.2 n).images i = none := by by_contra c; exact (zk.opened i).1 c view
    obtain ⟨r', hr', f'⟩ := p4 n n.2
    cases hr.symm.trans hr'
    refine ⟨_, im, Option.map_eq_none_iff.1 ((zk.drawn i).1.symm.trans im), fun k => ?_, (f view).1, (update_of_ne (fun e => by cases e) ..).trans (f view).2, f'⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 k
    by_contra c; exact (facts x hx).1 (zk.closed c)
  · refine ⟨_, y.2, c.2, rfl, rfl, by rw [reslot_same hy], ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, nofun, ⟨rfl, rfl⟩, fun _ _ => rfl, Grown.refl _,
      fun _ _ => rfl, nofun, by rw [reslot_same hy]; exact hs.msgs.2⟩
    rintro _ ⟨x, hx, l, hl, n, rfl⟩
    exact (ht.table _).trans (if_neg fun k => (facts x hx).2 l hl ((ht.table (.padCommit id l b (x.2.2 l))).trans (if_pos k)))
  · refine tie_opened ht hq made view hω (fun x hx => (facts x hx).2) (by simpa using k) fun k => ht.stop.2 (k.imp_right (Or.imp_left fun k => k.resolve_right fun k => ?_))
    have sec : i ∉ U.1 ∧ w.cm (id, b, i) ≠ none ∧ w.view (id, b, i) = none ∧ (L.vault i).seed (id, b) = (L.vault i).seed (id, b) :=
      ⟨hi, by rw [cm0]; simp, vw ▸ view, rfl⟩
    rcases k with k | ⟨n, k⟩ <;> exact k ((ht.table _).trans (if_pos sec))
theorem tieAt4 : TieAt 4 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, e₀, rfl⟩ : ∃ i run id b e, x = .step i run (.inr (.reveal id b e)) := by
    unfold kind at hx; split at hx <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R _ _ hs ht => ?_
  simp only [control]
  split
  · split_ifs with ok
    · simp only [digest, op, bind_assoc, pure_bind]
      iterate 2 rw [lawWith_call_seq, lawWith_call_seq, left_hash, now_hash, PMF.pure_bind, PMF.pure_bind]
      rw [lawWith_call_seq, lawWith_call_seq]
      refine coupled_bind (ora_op ht _ _) fun r r' ⟨e, e1, e2⟩ => ?_
      rcases e with e | ⟨e, k⟩
      · exact after_halted U Z j g N d a K K' i _ _ e
      obtain ⟨ct, ⟨s, m⟩, u⟩ := r'; subst e1
      rw [lawWith_call_seq, lawWith_call_seq]
      refine coupled_bind (open_op (rows_T hρ) hs e2 k ‹_› ok) fun y y' e' => Coupled.pure ?_
      rcases e' with e' | ⟨e', k⟩
      exacts [.inl e', .inr ⟨by rw [e, e'], k⟩]
    · exact Coupled.pure (.inr ⟨rfl, ht⟩)
  · exact Coupled.pure (.inr ⟨rfl, ht⟩)

end Glaze.Game.Joined.Sess
