import Ml87.Glaze.Groups.Proof.Session.SaneProve
import Ml87.Glaze.Groups.Proof.Session.ScoreFrame
-- A copy of `Ml87.Glaze.Joined.Proof.Session.TieProve` for keys on small groups.
/-! # Sessions: the step Prove keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : Sid} {b n : ℕ} {h : Held Γ} {v : View} {kept : Block Γ (Option (Dig × Chal))}
  {o : Block Γ Score} {x : Dig × Chal} {L : LeftSt Γ} {R : NowSt U Z} {k : Public} {s : Sim Γ} {c : Core U Z} {p : Pool Γ}

theorem Fills.tie {α : Type} {P : α → Table Γ → Prop} {q : Code Γ α} (h : Fills P q R.1.1.table) (T : Tie U Z d a K K' L R) :
    Coupled (After U Z j d a K K') 1 0 (lawWith (leftOp U j g d a i) q L) (lawWith (nowOp U Z j g N d a K i) q R) := by
  induction q generalizing L R with
  | ret a => exact Coupled.pure (.inr ⟨rfl, T⟩)
  | draw l f ih => exact coupled_same _ fun y _ => ih y (h y) T
  | ask y f ih =>
    obtain ⟨z, rfl, h⟩ := h
    have e : leftOp U j g d a i (.ora z) L = leftHost U g d a j (.ora z) L := by
      simp only [leftOp, leftHost, under, reading, watched, real, operate, Joined.ora, serve_map, serve_call, link, Functor.map_map, update_eq_self]; rfl
    refine coupled_bind (coupled_right (p' := nowOp U Z j g N d a K i (.ora z) R) (e ▸ tie_ora T z) fun _ => mem_now_ora) fun r r' ⟨e, k⟩ => ?_
    rcases e with e | ⟨e, T'⟩
    · exact after_halted U Z j g N d a K K' i _ _ e
    · rw [e]; exact ih r'.1 (h _ _ k.1 k.2) T'
/-- The attempt was steered to the pick of the lead. -/
theorem Sane.closedAt (H : Sane U Z j g N k t s c) (hp : s.pools id = some p) (hn : n < p.order.K) {w} (hv : s.view (id, b, lead U p.set j) = some w)
    (pic : Picked g k s id p b n (lead U p.set j) w x) : ∃ z ∈ slotAt c id p.order (p.order.number b n), ∃ f, z.closed = some (some x.2, f) := by
  obtain ⟨a0, cms, root, seeds, sum, pads, a1, a2, a3, a4, a5, a6⟩ := pic
  have P := H.pools id p hp
  obtain ⟨w', cms', root', seeds', b1, b2, b3, b4⟩ := P.closed b (P.closes b w cms root seeds hv a1 a2 a6)
  obtain rfl : w' = w := Option.some.inj (b1.symm.trans hv)
  obtain ⟨rfl, rfl⟩ := Lists.unique H.unique a1 b2
  obtain ⟨pads', b5, z, hz, f, b6, -⟩ := b4 n hn sum a4
  refine ⟨z, hz, f, ?_⟩
  rw [b6, sum_congr rfl fun l hl => Option.some.inj ((b5 l hl).symm.trans (Opens.unique H.unique a2 b3 hl ▸ a3 l hl)), a5, a0]; rfl
theorem left_prove {ct y τ ω E} (hp : L.1.1.1.pools id = some p) (ht : p.tossed = some τ) (h1 : i ∈ p.set ∧ n < p.order.size)
    (h2 : p.spins (n / p.order.K) = some ω) (h3 : p.shares n = some E) :
    let r := ((L.1.1.1.vault i).drawn (id, n)).elim 0 (·.1.1); let w : Claimed Γ := ⟨n, i, ct, x, y, p.links.elim 0 (· (n / 4) i)⟩
    leftOp U j g d a i (.prove id n ct x y) L = if Takes p τ w r ω E then .pure (some w.link, L.put id (proving p w r))
    else .pure (none, ((L.1.1.1, L.1.1.2.halt (if p.links ≠ none then some (.fail i) else none)), L.1.2), L.2) := by
  intro r w
  have same : update L.1.1.1.pools id (some p) = L.1.1.1.pools := by rw [← hp, update_eq_self]
  have e1 : lawWith (linkHost g i) (ask (.link id (n / 4))) (L.1.1.1.pools, L.2) =
      .pure (p.links.map fun u => (p.link τ (n / 4) (u (n / 4)), u (n / 4)), L.1.1.1.pools, L.2) := by
    rw [link_ask]
    simp only [check, poolFor, Ask.pool, hp, Option.elim_some, Pool.serve, ht, if_pos (quartet_lt h1.2), map_pure, lawWith_pure, PMF.pure_map, same]
    cases p.links <;> rfl
  have e2 : lawWith (linkHost g i) (ask (.prove id w r)) (L.1.1.1.pools, L.2) = .pure (decide (Takes p τ w r ω E),
      update L.1.1.1.pools id (some { p with proved := if Takes p τ w r ω E then update p.proved w (some r) else p.proved }), L.2) := by
    rw [link_ask]
    simp only [check, poolFor, Ask.pool, hp, Option.elim_some]
    rw [show (some i : Option (Party Γ.ρ)) = some w.who from rfl, serve_prove ht w r h1]
    simp only [cell, show p.spins (w.n / p.order.K) = some ω from h2, show p.shares w.n = some E from h3, Option.elim_some, pure_bind, map_pure,
      lawWith_pure, PMF.pure_map]
  have e3 : (p.links.map fun u => (p.link τ (n / 4) (u (n / 4)), u (n / 4))).elim 0 (·.2 i) = w.link := by
    simp only [w]; cases p.links <;> rfl
  rw [left_op U j g d a i (.prove id n ct x y) nofun]
  simp only [operate]
  rw [lawWith_seq, e1, PMF.pure_bind, e3, lawWith_map, e2, PMF.pure_map, PMF.pure_map]
  simp only [update_eq_self, Watch.note, hp, Option.mem_def, Option.some.injEq, exists_eq_left']
  by_cases ok : Takes p τ w r ω E
  · simp only [ok, decide_true, if_true, reduceCtorEq, false_and, if_false, Watch.halt, Option.or_none]
  · simp only [ok, decide_false, if_false, Bool.false_eq_true, true_and, same]
theorem tie_prove (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (T : Tie U Z d a K K' L R) (hh : (t.2 i).pools id = some h)
    (st : h.stage b = .scored v kept o) (hn : n < h.order.K) (pk : kept n = some x)
    (pic : ∀ q, R.1.1.pools id = some q → Picked g (keyOf d a).pub R.1.1 id q b n i (v.msg, v.e) x) : Coupled (After U Z j d a K K') 1 0
      (leftOp U j g d a i (.prove id (h.order.number b n) v.ct x (o n)) L) (nowOp U Z j g N d a K i (.prove id (h.order.number b n) v.ct x (o n)) R) := by
  obtain ⟨q, hq, -, a1, vw, a6, a2⟩ := H.scoredAt hh st
  rw [a1] at hn ⊢
  obtain ⟨⟨a4, z, hz, a5⟩, -⟩ := a2 n hn x pk
  obtain ⟨b1, hi, b2, b3, b4⟩ := H.made_tag (H.view_made a6) hq
  have Q := H.pools id q hq
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hq] using (T.pools id).1.1 e
  have P := (T.pools id).2 p hp q hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := P.same
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 b1
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 b4
  obtain ⟨⟨hd, zs⟩, hb, O₀⟩ := Q.blocks b ω hω
  have O : SlotOk _ R.1.1 id q b n ω (zs n) := O₀.slots n hn
  have at₀ := slotAt_of hb hn
  obtain rfl := Option.mem_unique at₀ hz
  obtain ⟨c1, c2⟩ := (O.scored i).2.2 (a5.trans_ne nofun)
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 c2
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun e => c2 ((P.shares (q.order.number b n)).1.1 e)
  obtain ⟨z₁, hz₁, y, hy, c3⟩ := ((P.shares (q.order.number b n)).2 u hu u' hu' τ (s4.trans hτ)).2.1 i _ a4
  rw [s2] at hz₁
  obtain rfl := Option.mem_unique at₀ hz₁
  have D := P.draws i (s3 ▸ b2) hi b (s2 ▸ b3) n (s2 ▸ hn)
  rw [DrawTie, s2] at D
  obtain ⟨e, -, -, he, -, c4⟩ := D
  obtain ⟨ω', hω', r, hr, -, c5⟩ := c4 (H.view_made a6)
  obtain rfl := Option.mem_unique hω' hω
  obtain ⟨z₂, hz₂, c5⟩ := c5 a6
  obtain rfl := Option.mem_unique at₀ hz₂
  have lt : q.order.number b n < q.order.size := q.order.number_lt b3 hn
  rw [now_prove hq b1 lt, left_prove hp (s4.trans hτ) ⟨s1 ▸ Q.size.2.2 b2, s2 ▸ lt⟩ (by rw [s2, q.order.number_div hn, s5]; exact hω) hu, s6]
  rcases hl : q.links with _ | li
  · rw [if_neg fun ⟨_, e, _⟩ => by rw [s6, hl] at e; cases e]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    simp only [ne_eq, not_true, if_false, Watch.halt, Option.or_none]; exact T
  split_ifs with ok no
  · refine Coupled.pure (.inr ⟨rfl, T.plain hp hq (.refl _) P.same ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) P.entries (fun w => ?_)
      (fun _ _ => ⟨fun e => e, rfl⟩) (fun _ _ e => e) fun _ e => update_ne_none _ e⟩)
    by_cases e : w = ⟨q.order.number b n, i, v.ct, x, o n, li (q.order.number b n / 4) i⟩
    · subst e; exact ⟨fun e => absurd e hi, by simp⟩
    · simpa only [Option.elim_some, update_of_ne e] using P.proved w
  · refine Coupled.pure (.inl ⟨.fail i, by simp [Watch.halt, T.stop.1], fun e' => ?_⟩)
    subst e'
    have ld : lead U q.set i = i := if_pos (mem_sdiff.2 ⟨Q.size.2.2 b2, hi⟩)
    have w : lead U hd.team.set hd.team.named = i := by rw [O₀.team.1, O₀.team.2.1, ld]
    obtain ⟨z₃, hz₃, f, hf⟩ := H.closedAt hq hn (ld.symm ▸ vw.1.1) (ld.symm ▸ pic q hq)
    obtain rfl := Option.mem_unique at₀ hz₃
    have bit := O.bit i x.2 y _ a5 hy c5
    refine ⟨_, hd, zs, n, hb, ⟨x.2, f, ((e.1, (ω' i).at n, r.1), r.2), y.1, hf, ?_, by simp only [w]; exact a5, ?_⟩, by simp only [w]; exact c1⟩
    · simp only [w, show hd.tossed = ω' from O₀.tossed.2]; exact c5
    · simp only [w, Option.mem_def.1 hy]
      refine congrArg some (Prod.ext rfl (bit.trans (decide_eq_true fun pr => ok ⟨li, s6.trans hl, _, he, ?_, (if_pos (s3 ▸ b2)).symm⟩)))
      dsimp only
      rw [if_pos (s3 ▸ b2), Option.mem_def.1 hr, c3, add_sub_cancel_left, s2, q.order.number_mod hn]; exact pr
  · exact absurd nofun no

theorem tieAt6 : TieAt 6 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, n, sum, path, seeds, os, rfl⟩ := kind_six hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi _ H T => ?_
  by_cases no : ∀ h v kept o, (t.2 i).pools id = some h → h.stage b = .scored v kept o → ¬ n < h.order.K
  · rw [control_prove_no no]; exact Coupled.pure (.inr ⟨rfl, T⟩)
  push Not at no
  obtain ⟨h, v, kept, o, hh, st, hn⟩ := no
  rw [control_prove hh st hn, lawWith_seq, lawWith_seq]
  refine coupled_bind (coupled_right ((fills_reads _).tie T) ((fills_reads _).sane (rows_T hρ) H)) fun ⟨w, L⟩ ⟨w', R⟩ ⟨e, fine⟩ => ?_
  obtain e | ⟨rfl, T⟩ := e
  · exact after_halted U Z j g N d a K K' i _ _ e
  obtain ⟨H, rb⟩ := fine.resolve_left T.stop.2
  rw [lawWith_seq, lawWith_seq, lawWith_steer (left_hash U j g d a i · L), lawWith_steer (now_hash U Z j g N d a K i · R), PMF.pure_bind, PMF.pure_bind]
  unfold proveEnd
  rcases pk : kept n with _ | x <;> simp only [Option.elim]
  · exact Coupled.pure (.inr ⟨rfl, T⟩)
  split_ifs with e
  · simp only [lawWith_map, op, lawWith_call]
    exact Coupled.map ((tie_prove H T hh st hn pk fun q hq => H.pickedAt hh st hq hn pk rb e).mono
      (fun r r' e => e.imp_right fun e => ⟨by rw [e.1], e.2⟩) le_rfl le_rfl)
  · exact Coupled.pure (.inr ⟨rfl, T⟩)

end Glaze.Game.Joined.Sess
