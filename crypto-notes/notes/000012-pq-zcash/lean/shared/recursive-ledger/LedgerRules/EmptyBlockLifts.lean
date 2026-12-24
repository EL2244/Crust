import LedgerRules.AnchorLeak
/-! Lifts over empty blocks: the design makes a new release where the tally repeats one; no more shows while the design's release is fixed by the tally's and the anchor. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {cl : Nat → Nat} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {dc : Decl} {x y xs ys : List Ev}
def sts : LEv → List Stamp | .send _ s => [s] | .block _ _ _ ss => ss | .both x y => sts x ++ sts y | _ => []
variable (g dc C x xs) in
/-- of each stamp shown to C: the tally's release, the design's anchor, the design's release -/
def shownR : List (Nat × Nat × Nat) := ((uBase g dc x xs).filter (seen (.chain :: C) ·.1)).flatMap fun u => (sts u.1).map fun s => (s.rel, CoreLeakView.cls (CoreLeakView.run g x) s.anchor, u.2.2 s.rel)
variable (g dc C x xs) in
/-- one release of the tally's is lifted to one anchor once, as far as C sees -/
def relFn : Bool := (shownR g C dc x xs).all fun p => (shownR g C dc x xs).all fun q => decide (p.2.2 = q.2.2 ↔ p.1 = q.1 ∧ p.2.1 = q.2.1)
theorem rel_ev2 {rl rl'} (S : Std on) (K : on .rel = true) : ∀ {x y}, DM R (ev on C x) (ev on C y) →
    (∀ s ∈ sts x, ∀ s' ∈ sts y, s.anchor = s'.anchor → R (0, .rel s.rel) (0, .rel s'.rel) → ρ (.zone 7 (.rel (rl s.rel))) (.zone 7 (.rel (rl' s'.rel)))) →
    DM ρ (relD (cv g cl rl x)) (relD (cv g cl rl' y)) := by
  intro x; induction x with
  | both a b p q =>
    intro y h k; cases y with
    | both a' b' => simp only [ev, cv, relD, dm_cons] at h ⊢; exact ⟨p h.1 fun s i s' j => k s (List.mem_append_left _ i) s' (List.mem_append_left _ j),
        q h.2 fun s i s' j => k s (List.mem_append_right _ i) s' (List.mem_append_right _ j)⟩
    | _ => exact absurd h.symm (leaf_both trivial)
  | send => intro y h k; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, e, q⟩ := cov_send S (by trivial) h; cases e <;> exact .w (k _ (.head _) _ (.head _) (cov_stamp S q).1.1 ((cov_stamp S q).1.2 K))
  | block => intro y h k; cases y with
    | both => exact absurd h (leaf_both trivial)
    | _ => obtain ⟨_, _, _, _, e, _, q⟩ := cov_block S (by trivial) h
           cases e <;> exact dm_of_all2 (MoveVerdicts.map (MoveVerdicts.map (MoveVerdicts.imp q fun _ i _ j q => .w (k _ i _ j (cov_stamp S q).1.1 ((cov_stamp S q).1.2 K)))))
  | _ => intro y h k; cases y with
    | both => exact absurd h (leaf_both trivial)
    | send => obtain ⟨_, _, e, _⟩ := cov_send S (by trivial) h.symm; cases e
    | block => obtain ⟨_, _, _, _, e, _⟩ := cov_block S (by trivial) h.symm; cases e
    | _ => exact .nil
theorem dl_of_R (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    {Q} (B : Bij Q) (h : DM Q (leakNm onA C xs dc) (leakNm onA C ys dc))
    (r : relFn g C dc x xs = true) (r' : relFn g C dc y ys = true) :
    ∃ R' π', DL (CoreLeakView.on g) (.chain :: C) (CoreLeakView.lower g (CoreLeakView.run g x) (.chain :: C)) (CoreLeakView.lower g (CoreLeakView.run g y) (.chain :: C)) R' π' ∧ Lnk Q π' ∧ ∃ R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop,
      All2 (fun u u' => seen (.chain :: C) u.1 = seen (.chain :: C) u'.1 ∧ (seen (.chain :: C) u.1 = true → u.2.1 = u'.2.1 ∧
        DM R (ev onA (.chain :: C) u.1) (ev onA (.chain :: C) u'.1))) (uBase g dc x xs) (uBase g dc y ys) := by
  have S : Std onA := std_anc
  have on := on_A D
  obtain ⟨R, π, d, l1⟩ := dl_of_dm (C := .chain :: C) (T := AllowedLeakage.lower onA xs dc) (T' := AllowedLeakage.lower onA ys dc) S B h
  obtain ⟨a1, a2, a3, a4⟩ := same_0 on a; obtain ⟨b1, b2, b3, b4⟩ := same_0 on b
  replace d := d.du (a1 ▸ a.noOr) (b1 ▸ b.noOr); rw [a1, b1] at d
  have re : ∀ {x xs}, Same0 g dc (.chain :: C) x xs → Ren1 onA (.chain :: C) _ (tTally (uBase0 g dc x xs)) (tTally (uBase g dc x xs)) := fun a => ren1 g S a.ren fun u m v =>
    ⟨let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev _ (List.mem_map_of_mem m); (ok0_rn _).symm.trans (q.2 ((seen_rn _).trans v)),
      fun c f => List.mem_flatMap.2 ⟨u, m, List.mem_filterMap.2 ⟨_, f, rfl⟩⟩⟩
  obtain ⟨R, π, d, l2⟩ := d.ren (bn_bij a.ren) (bn_bij b.ren) (re a) (re b)
  have ht := ht_of2 (g := g) (l := x.reverse) (l' := y.reverse) (by simpa using a.agr) (by simpa using b.agr) (by simp [hb]) (by
    have := DeliverySim.all2_rev (MoveVerdicts.map (S := fun z z' => par z = par z') (f := (·.1)) (h := (·.1)) (MoveVerdicts.imp (MoveVerdicts.comp3 a.ev
      (MoveVerdicts.unmap (MoveVerdicts.and (cov_ev d.b) (MoveVerdicts.flip (cov_ev d.symm.b)))) b.ev) fun z _ z' _ ⟨u, u', p, q, p'⟩ => by
        show par z.1 = par z'.1
        rw [p.1.par, p'.1.par, par_cv _ _ u.2.1, par_cv _ _ u'.2.1]; exact Option.ext fun _ => ⟨par_half S rfl (.head _) q.1, par_half S rfl (.head _) q.2⟩))
    simpa only [a2, b2, List.reverse_reverse] using this)
  simp only [List.reverse_reverse] at ht
  replace ht : CoreLeakView.ht (CoreLeakView.run g x) = CoreLeakView.ht (CoreLeakView.run g y) := funext ht.2
  have O := fun u m v => let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev u m; q.2 v
  have O' := fun u m v => let ⟨_, _, q⟩ := MoveVerdicts.mem b.ev u m; q.2 v
  rw [← ht] at O'
  have ps := pos_0 g O O' d
  have c : CoreLeakView.cls (CoreLeakView.run g x) = CoreLeakView.cls (CoreLeakView.run g y) := funext fun n => by
    have := congrArg (·[n]?) (a.cls.1.trans ((cls_eq S rfl (.head _) d.B d.pi a.cls.2 b.cls.2 (MoveVerdicts.map (MoveVerdicts.imp ps fun u m u' m' q =>
      ⟨q.1, fun v => ⟨O u m v, O' u' m' (q.1 ▸ v), (q.2 v).2⟩⟩)) _).trans (hb ▸ b.cls.1.symm)))
    simp only [List.getElem?_map] at this; unfold CoreLeakView.cls Tab.node
    cases p : (CoreLeakView.run g x).t.nodes[n]? <;> cases q : (CoreLeakView.run g y).t.nodes[n]? <;> simp [p, q] at this ⊢; exact this
  obtain ⟨R', π', d', l3⟩ : ∃ R' π', DL onA (.chain :: C) (tK g (CoreLeakView.cls (CoreLeakView.run g x)) (uBase g dc x xs)) (tK g (CoreLeakView.cls (CoreLeakView.run g x)) (uBase g dc y ys)) R' π' ∧ ∀ a b, π' a b → (¬pd a ∧ ¬pd b) ∨ π a b := by
    refine dl_0K (ρ := fun a b => ∃ p ∈ shownR g C dc x xs, ∃ q ∈ shownR g C dc y ys, a = .zone 7 (.rel p.2.2) ∧ b = .zone 7 (.rel q.2.2) ∧
      p.2.1 = q.2.1 ∧ R (0, .rel p.1) (0, .rel q.1)) S O O' d ?_ (MoveVerdicts.imp ps fun u m u' m' q v => rel_ev2 S rfl (q.2 v).2 fun s i s' j e k =>
        ⟨_, List.mem_flatMap.2 ⟨u, List.mem_filter.2 ⟨m, v⟩, List.mem_map_of_mem i⟩, _, List.mem_flatMap.2 ⟨u', List.mem_filter.2 ⟨m', q.1 ▸ v⟩, List.mem_map_of_mem j⟩,
          rfl, rfl, by dsimp only; rw [c, e], k⟩)
    rintro _ _ _ _ ⟨p, mp, q, mq, rfl, rfl, e, k⟩ ⟨p', mp', q', mq', rfl, rfl, e', k'⟩
    have z : p.1 = p'.1 ↔ q.1 = q'.1 := by simpa using d.B _ _ _ _ (d.pi _ _ k (by simp) (by simp)) (d.pi _ _ k' (by simp) (by simp))
    simp only [relFn, List.all_eq_true, decide_eq_true_eq] at r r'
    simp only [AllowedLeakage.Nm.zone.injEq, AllowedLeakage.Nm.rel.injEq, true_and, r p mp p' mp', r' q mq q' mq', z, e, e']
  replace d' := d'.eqv a3 (c ▸ b3); rw [← on] at d'
  exact ⟨R', π', d', fun a b p => (l3 a b p).imp_right fun p => let ⟨u, v, q, r⟩ := l2 a b p; ⟨u, v, l1 u v q, r⟩, R, ps⟩
theorem hk_of_R (D : DOk g) (a : Same0 g dc (.chain :: C) x xs) (b : Same0 g dc (.chain :: C) y ys) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    {Q} (B : Bij Q) (h : DM Q (leakNm onA C xs dc) (leakNm onA C ys dc)) (r : relFn g C dc x xs = true) (r' : relFn g C dc y ys = true) (xa : Ex0 g dc (.chain :: C) x xs) (xb : Ex0 g dc (.chain :: C) y ys)
    (k : (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = (zs (CoreLeakView.run g y)).map fun z => askOf (exS (.chain :: C) z)) : HK g C x y := by
  obtain ⟨R', π', d', _, R, ps⟩ := dl_of_R D a b hb B h r r'
  have a4 := (same_0 (on_A D) a).2.2.2; have b4 := (same_0 (on_A D) b).2.2.2
  refine ⟨R', π', π', fun X Y τ τ' p q e => ⟨D, d', d'.B, fun _ _ => id, ?_, p, q, e, fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩⟩
  show DM π' (CoreLeakView.extras g _ (.chain :: C) (vK g _ (.chain :: C))) (CoreLeakView.extras g _ (.chain :: C) (vK g _ (.chain :: C)))
  rw [extras_eq _ _ D, extras_eq _ _ D, a4, b4]
  refine .cons DM.nil.toSet (dm_of_all2 (MoveVerdicts.map (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (MoveVerdicts.comp3 (MoveVerdicts.and a.ev xa) ps (MoveVerdicts.and b.ev xb)) (MoveVerdicts.map_eq.2 k)) ?_))))
  rintro ⟨_, e⟩ _ ⟨_, e'⟩ _ ⟨⟨⟨u, j, _⟩, ⟨u', j', _⟩, ⟨⟨⟨s, _⟩, _⟩, p⟩, q, ⟨⟨s', _⟩, _⟩, p'⟩, w⟩
  simp only [exS, s, s', seen_cv, ← q.1] at w p p' q ⊢
  split
  · rename_i v; simp only [v, if_true] at w; obtain ⟨rfl, dq⟩ := q.2 v; replace p := p v; replace p' := p' v
    have no : ∀ {R t z}, DM R (ev onA (.chain :: C) (.no t)) (ev onA (.chain :: C) z) → ∃ t', z = .no t' := fun {R t z} h => by
      by_cases l : leaf z
      · kind z l h; exact ⟨_, rfl⟩
      · cases z <;> first | exact absurd trivial l | exact absurd h (leaf_both trivial)
    by_cases n : ∃ t, u = .no t
    · obtain ⟨t, rfl⟩ := n; obtain ⟨t', rfl⟩ := no dq
      cases e <;> cases e' <;> simp [exOk] at p p'; subst p p'; exact .n _
    · have n' : ¬∃ t, u' = .no t := fun ⟨t, e⟩ => n (no (e ▸ dq.symm))
      have z : ∀ {u : LEv} {e}, (¬∃ t, u = .no t) → exOk (u, j) e = true → e = .nil ∨ ∃ a b c d f, e = .ask a b c d f := fun {u e} n p => by
        cases e <;> cases u <;> simp [exOk] at n p ⊢
      rcases z n p with rfl | ⟨_, _, _, _, _, rfl⟩ <;> rcases z n' p' with rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp [askOf, exD, Doc.list] at w ⊢
      simp [w]
  · exact .nil
variable (g C x) in
/-- C serves no read -/
def noAsk : Bool := (zs (CoreLeakView.run g x)).all fun z => (askOf (exS (.chain :: C) z)).isNone
theorem hk_rel {f F} (D : DOk g) (a : corBase g dc x = true) (b : corBase g dc y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (n : (noAsk g C x && relFn g C dc x x && ruled f F dc C x) = true) (n' : (noAsk g C y && relFn g C dc y y && ruled f F dc C y) = true)
    (h : LeakEq (leakBaseD dc C x) (leakBaseD dc C y)) : HK g C x y := by
  obtain ⟨_, B, h⟩ := dm_number h
  simp only [Bool.and_eq_true] at n n'
  have z : ∀ {x}, noAsk g C x = true → (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} n => by
    refine List.eq_replicate_iff.2 ⟨?_, List.forall_mem_map.2 fun z u => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 n z u)⟩
    have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
  exact hk_of_R D (cor_ex a _).1 (cor_ex b _).1 hb B (dm_ruled n.2 n'.2 h) n.1.2 n'.1.2 (cor_ex a _).2 (cor_ex b _).2
    (by rw [z n.1.1, z n'.1.1, show x.length = y.length by simpa using congrArg List.length hb])
end LedgerRules.Priv.TallyMatch
