import Refine.SeedEngineFirm.Proof.HonestSearch.LanesClean
/-! # Each step keeps the state clean -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Dispute (GivenOnce)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {m m' m'' : Mem} {A : ℕ → Prop}
variable {w : ℕ}

theorem Sized.back (s : Stays' m m') (t : (m.points w).There) (h : Sized P m' w) : Sized P m w := by
  unfold Sized at *; rwa [s.1 w t] at h
theorem clean_round (G : Good x) (H : Held x) (S : Settled x) (o : Dispute.OwnLate x.plan) (c : Clean x) (n : x.now = .Working) (b : x.plan.run = false)
    {out} (e : x.round aes k = .ok (.ok out, y)) (T : ∀ w < x.plan.nodes.val.length, Sized x.plan y.mem w) : Clean y := by
  have h := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨lv, ty, -⟩ := (H.2 ns b).2.1 ph
  obtain ⟨a, q, e1, e2, wr⟩ := round_link G n b ty e
  obtain ⟨s, -, -, m, wt, o', l, ls, t, rfl, -⟩ := round_ok G n b ty e
  obtain ⟨-, qu, -⟩ := S ⟨ns, b, .inr (.inl ph)⟩
  dsimp only at e1 e2 wr T
  subst e1 e2
  have sb : sentBy x = x.done := by simp [sentBy, s]
  have bt := batch_tally h b
  have com : (commitIn x.plan (x.done + 1)).isSome → x.done + 2 = rounds x.plan := fun t => by
    obtain ⟨i, ei⟩ := Option.isSome_iff_exists.1 t
    have m := List.mem_filter.1 (List.mem_of_getLast? ei)
    obtain rfl : i = 0 := by have := List.mem_range.1 m.1; omega
    have := of_decide_eq_true m.2; omega
  obtain ⟨fs, -, -⟩ := form_clean x.toParty qu c.wait
  obtain ⟨fw, fq⟩ := form_writes x.toParty
  have keep : ∀ w, ¬ Local (node x.plan w).op → x.toParty.form.mem.points w = x.mem.points w := fun w n => fw.1 w fun t => n (qu _ _ t).2
  have lw := link_writes q
  have at' : ∀ l ∈ x.plan.link, AtLink x.plan 4 x.done → x.done = l.after.val + 4 := fun l hl ⟨_, t, e⟩ => Option.mem_unique t hl ▸ e
  have n1 : ∀ w, AtLink x.plan 4 x.done ∧ Late x.plan w → ¬ (x.toParty.form.mem.points w).There ∧ ¬ Local (node x.plan w).op ∧
      (node x.plan w).op ≠ .Shown := fun w t => by
    have g := late_given h t.1 t.2
    obtain ⟨l, hl, d⟩ := t.1
    exact ⟨keep w (by simp [g, Local]) ▸ c.late l hl (by omega) w t.2, by simp [g, Local], by simp [g]⟩
  have far : ∀ w, Batch.Proof.Safe.IsDrawn x.plan w → a.mem.points w = x.mem.points w := fun w d =>
    (lw.1 w fun t => (drawn_kind d).2.2 (late_given h t.1 t.2)).trans (keep w (drawn_kind d).1)
  have n2 : ∀ w, (commitIn x.plan (x.done + 1)).isSome ∧ DrawnFrom x.plan w .Blind → ¬ (a.mem.points w).There := fun w t =>
    far w (drawn_of t.2) ▸ c.blind (by have := com t.1; omega) w t.2
  have s1 := lw.stays fun w t => (n1 w t).1
  have s2 := wr.stays n2
  have c1 := c.form h o qu fun w hw t => (T w hw).back (s1.trans s2) t
  have all : Writes (fun w => (AtLink x.plan 4 x.done ∧ Late x.plan w) ∨ (commitIn x.plan (x.done + 1)).isSome ∧ DrawnFrom x.plan w .Blind)
      x.toParty.form.mem m := (lw.mono fun _ => .inl).trans (wr.mono fun _ => .inr)
  obtain ⟨q1, q2, q3⟩ := Clean.quiet (x := { x with toParty := x.toParty.form }) h c1 all (fun w t => t.elim (n1 w) fun t => ⟨keep w (drawn_kind (drawn_of t.2)).1 ▸ c.blind (by have := com t.1; omega) w t.2,
    (drawn_kind (drawn_of t.2)).1, (drawn_kind (drawn_of t.2)).2.1⟩) fun r w hw => qu r w (fq r w hw)
  refine ⟨q1, fun j => absurd (ph.symm.trans j) nofun, fun j w d => ?_, fun l hl j w d => ?_, q2, q3, fun _ l hl => ?_, c.view⟩
  · replace j : x.done + 1 + 1 < rounds x.plan := j
    rw [wr.1 w fun t => by have := com t.1; omega, far w (drawn_of d)]
    exact c.blind (by omega) w d
  · replace j : x.done + 1 ≤ l.after.val + 4 := j
    have g := late_given h ⟨l, hl, rfl⟩ (i := 0) d
    rw [wr.1 w fun t => (drawn_kind (drawn_of t.2)).2.2 g, lw.1 w fun t => by have := at' l hl t.1; omega, keep w (by simp [g, Local])]
    exact c.late l hl (by omega) w d
  · obtain ⟨z, hz, k⟩ := link_step (x := { x with toParty := x.toParty.form }) h o c1 s (by simp [ph]) lv q
      (fun w hw t => (T w hw).back (s1.trans s2) t) l hl
    exact ⟨z, hz, k.same h o hl s2.lasts⟩
theorem clean_taken (G : Good x) (H : Held x) (S : Settled x) (O : Once x.plan) (o : Dispute.OwnLate x.plan) (c : Clean x) (n : x.now = .Working)
    (b : x.plan.run = false) {reply a} (e : x.taken reply = .ok a) (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase) : Clean a.2 := by
  have h := G.1.1
  have F := flows h
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨lv, ty, -⟩ := (H.2 ns b).2.1 ph
  obtain ⟨⟨_, _, M⟩, wg⟩ := taken_parts G n e go
  obtain ⟨sent, ok, -, g, o', t, p, f, l, more, -, ea, -, f3, -⟩ := taken_ok G n ty e go
  have hd := (((G.2 ns).2.2 ph).2.2 sent).1
  obtain ⟨-, qu, mv⟩ := S ⟨ns, b, .inr (.inl ph)⟩
  have mv' := moved_after h b hd ok mv
  obtain ⟨pl, -, inl, i1, i2, i3⟩ := after_all h O hd ok
  rw [ea] at wg ⊢
  have sb : sentBy x = x.done + 1 := by simp [sentBy, sent]
  have absent : ∀ w, (node x.plan w).op ≠ .Shown → ¬ (x.mem.points w).There → ¬ ((x.afterPlaces reply).points w).There := fun w ns t => by
    by_cases k : ∃ q ∈ pl, ∃ a ∈ moves (step x.plan q.1), w = a.1.val
    · obtain ⟨q, hq, a, ha, rfl⟩ := k
      rw [mv' _ (inl q hq).1 (inl q hq).2.le a ha]; exact fun t => t rfl
    · rw [i2 w fun q hq a ha => ⟨fun e => k ⟨q, hq, a, ha, e⟩, fun e => ns (e ▸ (F.wires _ (inl q hq).1 a ha).2.2.1)⟩]; exact t
  have la : Lasts x.plan x.mem (x.afterPlaces reply) := by
    refine ⟨fun w t => ?_, fun u t => i1 u fun q hq a ha e => (c.outs _ (inl q hq).1 (by rw [(inl q hq).2]; omega)).2 a ha (e ▸ t)⟩
    by_cases k : ∃ q ∈ pl, ∃ a ∈ moves (step x.plan q.1), w = a.1.val
    · obtain ⟨q, hq, a, ha, rfl⟩ := k
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public h (inl q hq).1)
      obtain ⟨-, w2, sh, rd, -⟩ := F.wires _ (inl q hq).1 a ha
      refine .inr ⟨_, move_mask h (inl q hq).1 ha hu, by rw [(i3 q hq u hu).2 a ha, (i3 q hq u hu).1], M.points _ w2.1
        (fun p hp c hc e => absurd (e ▸ sh) (F.mask_op hp hc).1) (.inr (.inl ⟨sh, by rw [rd, (inl q hq).2]⟩)), M.publics _ (inl q hq).1 (inl q hq).2.le u hu⟩
    · exact .inl (i2 w fun q hq a ha => ⟨fun e => k ⟨q, hq, a, ha, e⟩, fun e =>
        (c.outs _ (inl q hq).1 (by rw [(inl q hq).2]; omega)).1 a ha (e ▸ t)⟩)
  refine ⟨fun r => ⟨(c.wait r).1, fun w hw => absent w (fun e => by simpa [e, Local] using (qu r w hw).2) ((c.wait r).2 w hw)⟩,
    fun j => (by rcases f3 with rfl | rfl | rfl <;> cases j), fun j w d => absent w (drawn_kind (drawn_of d)).2.1 (c.blind (sb ▸ j) w d),
    fun l hl j w d => absent w (by simp [late_given h ⟨l, hl, rfl⟩ (i := 0) d]) (c.late l hl (sb ▸ j) w d), fun p hp r => ⟨fun a ha => ?_, fun u hu => ?_⟩,
    fun w hw u t => ?_, fun _ l hl => ?_, ?_⟩
  · replace r : x.done + 1 < (step x.plan p).round.val := r
    rw [i2 _ fun q hq v hv => ⟨fun e => (F.mask_op (inl q hq).1 hv).1 (e ▸ (F.wires p hp a ha).2.2.1), fun e => by
      have := F.once p hp _ (inl q hq).1 a ha v hv (O p hp _ (inl q hq).1 a ha v hv e); have := (inl q hq).2; subst_vars; omega⟩]
    exact (c.outs p hp (by omega)).1 a ha
  · replace r : x.done + 1 < (step x.plan p).round.val := r
    rw [i1 _ fun q hq v hv e => by
      have := (h.fresh p hp u hu).2 _ (inl q hq).1 (by rw [← UScalar.eq_of_val_eq e]; exact hv); have := (inl q hq).2; subst_vars; omega]
    exact (c.outs p hp (by omega)).2 u hu
  · have t' : (x.mem.points w).There := by_contra fun k => absent w (fun e => by simpa [e, Local] using u.1) k t
    exact (c.sums w hw u t').lasts h la (la.same (u.unmasked h b) t')
  · obtain ⟨z, hz, k⟩ := c.link (by simp [ph]) l hl
    have k' := k.lasts (views' := x.views ++ [g]) h o hl la fun i hi => ⟨by simp; omega, bang_snoc hi⟩
    rw [sb] at k'
    unfold Party.weigh at wg
    rw [show x.link = some z from hz] at wg
    dsimp only at wg
    split at wg
    · next t =>
      obtain ⟨_, t, d⟩ := t
      obtain rfl := Option.mem_unique t hl
      obtain ⟨nd, wg⟩ := need_bind.1 wg
      obtain ⟨y', q, rfl⟩ : ∃ y', linkWeigh x.plan x.rid z (x.afterPlaces reply) = some y' ∧ o' = some y' := by
        cases q : linkWeigh x.plan x.rid z (x.afterPlaces reply) <;> rw [q] at wg <;> cases wg; exact ⟨_, rfl, rfl⟩
      obtain ⟨a, b, c⟩ := z
      obtain rfl : b = [] := k.factors
      obtain ⟨rfl, rfl, th⟩ : a = [] ∧ c = none ∧ _ := nd
      have : y' = ⟨y'.weights, [], none⟩ := by
        obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 q
        rfl
      exact ⟨y', rfl, by rw [this], fun _ => ⟨th, q.trans (congrArg some this)⟩, fun t => by simp [sentBy] at t; omega, fun t => by simp [sentBy] at t; omega⟩
    · next t =>
      cases wg
      exact ⟨z, rfl, k'.factors, fun d => k'.weights (by by_contra n; exact t ⟨l, hl, by dsimp only at d ⊢; omega⟩), k'.coin, k'.rows⟩
  · show g = (x.views ++ [g])[x.done + 1]!
    rw [← lv]; simp
theorem clean_joined (G : Good x) (c : Clean x) (S : Settled x) (n : x.now = .Joining) {reply a} (e : x.joining aes k reply = .ok a) (L : Live a.2) : Clean a.2 := by
  have h := G.1.1
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨st, b, d, -, nl, -⟩ := (G.2 ns).1 ph
  obtain ⟨-, qu, -⟩ := S ⟨ns, b, .inl ph⟩
  unfold Member.joining at e
  split at e
  · obtain ⟨t, e2⟩ := takeRoot_keeps x reply
    cases halts_pure.1 e
    rw [e2]; exact ⟨c.wait, c.join, c.blind, c.late, c.outs, c.sums, c.link, c.view⟩
  split at e
  swap
  · cases halts_pure.1 e; simp [Live] at L
  cases halts_pure.1 (need_bind.1 e).2
  have sb : sentBy x = 0 := by simp [sentBy, st, d]
  generalize hm : (if x.plan.link.isSome then linkStart x.plan x.me _ else _ : Mem) = m
  have wr : Writes (fun w => Batch.Proof.Safe.IsDrawn x.plan w ∧ ¬ DrawnFrom x.plan w .Blind) x.mem m := by
    have one (u : Use) (nu : u ≠ .Blind) (m : Mem) : Writes (fun w => Batch.Proof.Safe.IsDrawn x.plan w ∧ ¬ DrawnFrom x.plan w .Blind) m (Batch.drawn aes x.plan k u x.rid m) := by
      refine ⟨fun w n => ?_, rfl⟩
      simp only [Batch.drawn, drawnOn]
      split
      · next G i t => exact if_neg fun e => n ⟨⟨G, i, .inl t⟩, fun ⟨_, _, t', e'⟩ => by rcases t' with t' | t' <;> cases t.symm.trans t'; exact nu (e.symm.trans e')⟩
      · next G i t => exact if_neg fun e => n ⟨⟨G, i, .inr t⟩, fun ⟨_, _, t', e'⟩ => by rcases t' with t' | t' <;> cases t.symm.trans t'; exact nu (e.symm.trans e')⟩
      · rfl
    have := (one .Source nofun x.mem).trans (one .Mask nofun _)
    subst hm
    split
    · refine this.trans ⟨fun w _ => congrFun (dealt_points (f := enterN) (fun m d => List.foldlRecOn (motive := fun a : Mem => a.points = m.points) _ _ rfl
        fun _ e _ _ => e) _) w, List.foldlRecOn (motive := fun a : Mem => a.publics = _) _ _ rfl fun a e d _ =>
          Eq.trans (show (enterN a d).publics = a.publics from List.foldlRecOn (motive := fun c : Mem => c.publics = a.publics) _ _ rfl fun _ e _ _ => e) e⟩
    · exact this
  obtain ⟨q1, q2, q3⟩ := c.quiet h wr (fun w t => ⟨c.join ph w t.1, (drawn_kind t.1).1, (drawn_kind t.1).2.1⟩) qu
  refine ⟨q1, nofun, fun _ w t => wr.1 w (fun u => u.2 t) ▸ c.join ph w (drawn_of t), fun l hl _ w t => wr.1 w (fun u =>
    (drawn_kind u.1).2.2 (late_given h ⟨l, hl, rfl⟩ (i := 0) t)) ▸ c.late l hl (by omega) w t, q2, fun w hw u t => ?_, fun _ l hl => ?_, c.view⟩
  · obtain ⟨m₀, a1, a2⟩ := q3 w hw u t; exact ⟨m₀, a1, a2⟩
  · refine ⟨.start x.plan, by simp [show x.plan.link = some l from hl], by simp [Linked.start, (batch_of h b).search.plain.1], ?_, ?_, ?_⟩ <;>
      intro t <;> simp [sentBy, d] at t
theorem clean_gift (G : Good x) (S : Settled x) (o : Dispute.OwnLate x.plan) (L : Live x) (c : Clean x) {y} (g : Gift x.toParty y)
    (g1 : ∀ w, (x.mem.points w).There → y.mem.points w = x.mem.points w) (g2 : ∀ u, (x.mem.publics u).There → y.mem.publics u = x.mem.publics u)
    (g3 : ∀ d ∈ dealers x.plan, ∀ w ∈ nats [d.left, d.right, d.claims, d.last], y.mem.points w = x.mem.points w) : Clean (x.on y) := by
  have h := G.1.1
  obtain ⟨-, qu, -⟩ := S L
  obtain ⟨m, e, k1, k2⟩ : ∃ m, x.on y = { x with mem := m } ∧ (∀ w, (node x.plan w).op ≠ .Given → m.points w = x.mem.points w) ∧
      ∀ u, (shown x.plan u).given = false → m.publics u = x.mem.publics u := by
    cases g with
    | give w ring c d v t => exact ⟨_, rfl, fun u n => update_of_ne (fun e : u = w => n (by rw [e]; exact t.2.1)) .., fun _ _ => rfl⟩
    | «show» p c d v t => exact ⟨_, rfl, fun _ _ => rfl, fun u n => update_of_ne (fun e => by simp [e, t.2.1] at n) ..⟩
    | picks p l t => exact ⟨_, rfl, fun _ _ => rfl, fun u n => update_of_ne (fun e => by simp [e, t.2.1.1] at n) ..⟩
    | factors i l m => exact (no_factors h m).elim
    | _ => exact ⟨_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain rfl : y.mem = m := congrArg (·.mem) e
  have la : Lasts x.plan x.mem y.mem := ⟨fun w t => .inl (g1 w t), g2⟩
  rw [e]
  refine ⟨fun r => ⟨(c.wait r).1, fun w hw => k1 w (fun e => by simpa [e, Local] using (qu r w hw).2) ▸ (c.wait r).2 w hw⟩,
    fun j w d => k1 w (drawn_kind d).2.2 ▸ c.join j w d, fun j w d => k1 w (drawn_kind (drawn_of d)).2.2 ▸ c.blind j w d,
    fun l hl j w ⟨d, hd, t⟩ => g3 d hd w (by simpa [nats] using t) ▸ c.late l hl j w ⟨d, hd, t⟩, fun p hp r => ⟨fun a ha =>
      k1 a.2.val (by simp [((flows h).wires p hp a ha).2.2.1]) ▸ (c.outs p hp r).1 a ha, fun u hu => k2 _ (h.fresh p hp u hu).1 ▸ (c.outs p hp r).2 u hu⟩,
    fun w hw u t => ?_, fun j l hl => let ⟨z, hz, k⟩ := c.link j l hl; ⟨z, hz, k.same h o hl la⟩, c.view⟩
  have := k1 w fun e => by simpa [e, Local] using u.1
  exact (c.sums w hw u (this ▸ t)).lasts h la this
theorem reached_clean (T : ∀ x, Member.Reached aes x → ∀ w < x.plan.nodes.val.length, Sized x.plan x.mem w) (h : GivenOnce aes x) :
    Live x → Once x.plan → Dispute.OwnLate x.plan → Clean x := by
  have T' := T _ h.reached
  induction h with
  | start k c s q held P coins x out _ h _ _ e =>
    unfold Member.start at e
    split at e <;> cases e
    refine fun _ _ _ => ⟨fun r => ⟨?_, fun _ _ t => t rfl⟩, fun _ _ _ t => t rfl, fun _ _ _ t => t rfl, fun _ _ _ _ _ t => t rfl,
      fun _ _ _ => ⟨fun _ _ t => t rfl, fun _ _ t => t rfl⟩, fun _ _ _ t => (t rfl).elim, fun j => (j rfl).elim, rfl⟩
    simp only [Member.commit, Member.fresh]
    by_cases lt : r < rounds P + 1
    · rw [bang (by simpa using lt), List.getElem_map]; exact List.nodup_range.filter _
    · rw [getElem!_neg _ r (by simpa using lt)]; exact List.nodup_nil
  | take x k reply a r _ e ih =>
    intro L O o
    have G := reached_good r.reached
    generalize bytes reply.val = reply at e
    unfold Member.take at e
    split at e
    swap
    · cases halts_pure.1 e; exact ih (T _ r.reached) L O o
    rename_i c
    obtain ⟨z, q, rfl⟩ : ∃ z, (if x.now = .Joining then x.joining aes k reply else x.taken reply) = .ok z ∧
        a = if z.2.phase = x.phase then Member.ends z else z := by
      generalize (if x.now = .Joining then x.joining aes k reply else x.taken reply) = r at e
      cases r <;> cases e; exact ⟨_, rfl, rfl⟩
    obtain ⟨go, L, e'⟩ : (z.1 = .ok () ∨ z.2.phase ≠ x.phase) ∧ Live z.2 ∧ (if z.2.phase = x.phase then Member.ends z else z).2 = z.2 := by
      split at L
      · obtain ⟨⟨_, u⟩, e'⟩ := live_ends L; exact ⟨.inl u, e' ▸ L, by rw [if_pos ‹_›, e']⟩
      · exact ⟨.inr ‹_›, L, by rw [if_neg ‹_›]⟩
    rw [e'] at O o ⊢
    split at q
    · rename_i n
      obtain ⟨ns, ph⟩ := now_eq n nofun
      have p : z.2.plan = x.plan := by
        unfold Member.joining at q
        split at q
        · obtain ⟨t, e2⟩ := takeRoot_keeps x reply
          cases halts_pure.1 q; rw [e2]
        split at q
        exacts [by cases halts_pure.1 (need_bind.1 q).2; rfl, by cases halts_pure.1 q; rfl]
      exact clean_joined G (ih (T _ r.reached) ⟨ns, p ▸ L.2.1, .inl ph⟩ (p ▸ O) (p ▸ o)) (reached_settled r.reached) n q L
    · have n := c.2.resolve_left ‹_›
      obtain ⟨ns, ph⟩ := now_eq n nofun
      have p := (taken_phase n q).1
      exact clean_taken G (reached_held r.reached) (reached_settled r.reached) (p ▸ O) (p ▸ o)
        (ih (T _ r.reached) ⟨ns, p ▸ L.2.1, .inr (.inl ph)⟩ (p ▸ O) (p ▸ o)) n (p ▸ L.2.1) q go
  | send x k a r _ e ih =>
    intro L O o
    have G := reached_good r.reached
    replace ih := ih (T _ r.reached)
    unfold Member.send at e
    split at e
    · cases halts_pure.1 e; exact ih L O o
    split at e
    · next c => cases halts_pure.1 e; have := (now_eq (p := .Locked) c.1 nofun).2; simp [Live, this] at L
    split at e
    · rename_i c
      obtain ⟨ns, ph⟩ := now_eq c nofun
      obtain ⟨t, q⟩ := reveal_keeps x
      generalize x.reveal = r at e q
      obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
      · exact absurd rfl L.1
      · have c := ih ⟨ns, L.2⟩ O o; exact ⟨c.wait, c.join, c.blind, c.late, c.outs, c.sums, c.link, c.view⟩
    split at e
    swap
    · cases halts_pure.1 e; exact ih L O o
    rename_i n
    obtain ⟨ns, ph⟩ := now_eq n nofun
    cases q : x.round aes k <;> rw [q] at e <;> cases e
    rename_i z
    obtain ⟨⟨out, eo⟩, e'⟩ := live_ends L
    obtain ⟨_, y⟩ := z
    cases eo
    rw [e'] at L O o T' ⊢
    have p := (round_keeps G n q).1
    exact clean_round G (reached_held r.reached) (reached_settled r.reached) (p ▸ o) (ih ⟨ns, p ▸ L.2.1, .inr (.inl ph)⟩ (p ▸ O) (p ▸ o)) n (p ▸ L.2.1) q (p ▸ T')
  | settle x r ih =>
    intro L O o
    unfold Member.settle at L O o T' ⊢
    obtain ⟨-, e⟩ := live_ends L
    rw [e] at L O o T' ⊢
    split at L
    swap
    · rename_i n; rw [if_neg n] at O o ⊢; exact ih (T _ r.reached) L O o
    rename_i s
    rw [if_pos s] at O o T' ⊢
    exact (ih (T _ r.reached) L O o).form (reached_good r.reached).1.1 o (reached_settled r.reached L).2.1 fun w hw _ => T' w hw
  | close x r ih =>
    unfold Member.close
    split
    swap; · exact ih (T _ r.reached)
    intro L O o
    have ph := (now_eq (p := .Working) ‹_› nofun).2
    have c := ih (T _ r.reached) ⟨L.1, L.2.1, .inr (.inl ph)⟩ O o
    exact ⟨c.wait, nofun, c.blind, c.late, c.outs, c.sums, fun _ => c.link (by simp [ph]), c.view⟩
  | openBatch x r ih =>
    unfold Member.openBatch
    split
    swap; · exact ih (T _ r.reached)
    rename_i t
    intro L O o
    have ph : x.phase = .Working ∨ x.phase = .Closed := t.2.imp (fun t => (now_eq (p := .Working) t nofun).2) fun t => (now_eq (p := .Closed) t nofun).2
    have c := ih (T _ r.reached) ⟨L.1, L.2.1, .inr (ph.imp_right .inl)⟩ O o
    refine ⟨c.wait, nofun, c.blind, c.late, c.outs, fun w hw u t => let ⟨m₀, a⟩ := c.sums w hw u t; ⟨m₀, a⟩, fun _ l hl => ?_, c.view⟩
    obtain ⟨z, hz, k⟩ := c.link (by rcases ph with e | e <;> simp [e]) l hl
    exact ⟨z, hz, k.same (reached_good r.reached).1.1 o hl ⟨fun _ _ => .inl rfl, fun _ _ => rfl⟩⟩
  | gift x y r g g1 g2 g3 ih =>
    intro L O o
    obtain ⟨m, e, -⟩ := gift_grows (reached_good r.reached).1.1 g
    rw [e] at L O o
    exact clean_gift (reached_good r.reached) (reached_settled r.reached) o L (ih (T _ r.reached) L O o) g g1 g2 g3

end Refine.SeedEngineFirm.Proof.Bridge
