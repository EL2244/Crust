import LedgerRules.LeakSideItems
/-! The recursive design's leak: Extra, the items move by move, and lemmas toward the privacy theorem for that leak. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : Nm → Nm → Prop} (k : KK g s s' c π0)
include k
theorem opn_items {j p} (o : Opn c.C c.T j p) : ∃ a b, p.me = 2 * a ∧ ClN s a ∧ ClN s' b ∧ c.al.op (2 * a) (2 * b) ∧
    (qK s a).ext.coin = (qK s' b).ext.coin ∧ ((qK s a).ext.coin = 0 → π0 (.plnW (2 * a) 0) (.plnW (2 * b) 0)) ∧
    (j = false → CoreLeakView.spends s a = true → Au g s c.C (s.t.plan a).p = true → c.ac (s.t.plan a).p (s'.t.plan b).p) := by
  obtain ⟨z, m, i, a, v, e, me, n⟩ := opn_pos k o
  obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 z m
  obtain ⟨b, _, h, h', op, _, u, w, ac⟩ := opn_pair k m m' q v e
  exact ⟨a, b, me, h, h', op, u, w, fun f sp au => ac sp (n f) au⟩
theorem op_items {r r'} (h : c.al.op r r') : ∃ a b, r = 2 * a ∧ r' = 2 * b ∧ ClN s a ∧ ClN s' b ∧ (qK s a).ext.coin = (qK s' b).ext.coin ∧
    ((qK s a).ext.coin = 0 → π0 (.plnW (2 * a) 0) (.plnW (2 * b) 0)) := by
  obtain ⟨j, p, o, rfl⟩ := h.1.2.1
  obtain ⟨a, b, e, u, u', op, w, z, _⟩ := opn_items k o
  exact ⟨a, b, e, op_uniq k h (e ▸ op), u, u', w, z⟩
theorem op_num {a b} (h : c.al.op (2 * a) (2 * b)) : (ax s a).cap = (ax s' b).cap ∧ x1K s g.win a = x1K s' g.win b := by
  obtain ⟨j, p, o, e0⟩ := h.1.2.1
  obtain ⟨z, m, i, a', v, e, me, _⟩ := opn_pos k o; obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 z m
  obtain ⟨b', e', _, _, op, _⟩ := opn_pair k m m' q v e
  obtain rfl : a = a' := by omega
  obtain rfl : b = b' := by have := op_uniq k h op; omega
  exact opn_num k q v e e'
theorem op_same {a b} (u : ClN s a) (u' : ClN s' b) (h : c.al.op (2 * a) (2 * b)) :
    (qK s a).cap = (qK s' b).cap ∧ (qK s a).pub = (qK s' b).pub ∧ CoreLeakView.spends s a = CoreLeakView.spends s' b := by
  have Q := q_facts k.x u; have Q' := q_facts k.y u'
  have o := h.1.2.2.1; rw [actsK k.x, actsK k.y] at o
  have cp : (qK s a).cap = (qK s' b).cap := by
    have := (dm_open (h.1.2.2.2 (k.x.one _).1 (k.y.one _).1).2).1
    have p := ((fitsK k.x).1.wn.cap _ h.1.1 (k.x.one _).1).1; have q := ((fitsK k.y).1.wn.cap _ h.2.1 (k.y.one _).1).1
    rw [← Q.2.2.2.2.2.2.2.2.1, ← Q'.2.2.2.2.2.2.2.2.1, ← p, ← q]; exact this
  refine ⟨cp, ?_, ?_⟩
  · rw [← (k.x.cl a u).2.2.2.1, ← (k.y.cl b u').2.2.2.1]; unfold Plan.net
    rw [cp, ← sum_perm (Q.2.2.2.2.2.1.map _), ← sum_perm (Q'.2.2.2.2.2.1.map _), sum_all2 o fun x y z => by rw [z.1, (dm_open z.2.2.1).1]]
  · unfold CoreLeakView.spends; rw [← Q.2.2.2.2.2.1.any_eq, ← Q'.2.2.2.2.2.1.any_eq]; exact any_all2 o fun _ _ z => z.1
theorem gnd_half {r r' t} (h : c.al.op r r') (e : c.X.gnd r = some t) : c.Y.gnd r' = some t := by
  obtain ⟨a, b, rfl, rfl, u, u', w, z⟩ := op_items k h
  obtain ⟨c0, l, i⟩ := ((k.x.cl a u).2.1 t).1 e
  refine ((k.y.cl b u').2.1 t).2 ⟨w ▸ c0, op_n h ▸ l, ?_⟩
  have := (k.B _ _ _ _ (k.sub _ _ (op_oa h l).2.1) (z c0)).1 (by simp [Cx.orig, k.x.sk.2.2.2.2.2, i])
  have y := k.y.sk.2.2.2.2.2; simp only [Cx.orig, y] at this; injection this
theorem sd_K : c.Sd := by
  intro m r t x' sc o a
  have S := stdK k; have F := (fitsK k.x).1; have F' := (fitsK k.y).1
  obtain ⟨j, j', rfl, sd, sh, q⟩ : ∃ j j', x' = (3 * j' + 2, 0) ∧ ((c.X.at_ r t).n, j + 1) ∈ s.seeds ∧ Sh c.C c.T (.seed (4 * (j + 1))) ∧
      c.Rb (2, .rcm (4 * (j + 1))) (2, .rcm (4 * (j' + 1))) := by
    rcases a.1 with ⟨_, _, _, _, e, _⟩ | ⟨j, j', e, e', a⟩ | ⟨_, _, e, _⟩ <;> rcases k.x.sd _ r t o with w | ⟨i, w, v⟩ <;> rw [e] at w <;>
      simp only [Prod.mk.injEq] at w <;> (try omega)
    exact ⟨j, j', e', (show i = j by omega) ▸ v, a.1, a.2.2⟩
  obtain ⟨u, ⟨l, sp⟩, c1, c2, c3⟩ := F.wf.srcO m r t sc o
  refine ⟨fun m' h => ?_, fun ⟨r', t', e', h⟩ => ?_⟩
  · have p : .clW m.cls ∈ vis c.on c.C c.T := by have := h.1.2.2; simp [opened] at this; exact this.1.1
    obtain ⟨y, my, p1, p2⟩ := (posK k).2.mem ((c.X.at_ r t).n, j + 1) (by
      simp only [sdK, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
      exact ⟨sd, visK k (by simp) q.2.1, visK k (by simp) (c1 ▸ p)⟩)
    have e1 := (k.B _ _ _ _ p1 (k.sub _ _ (k.d.pi _ _ (dm_open h.1.2.1).2.1 (by simp) (by simp)))).1 (by simp [c1])
    have e2 := (k.B _ _ _ _ p2 (k.sub _ _ (k.d.pi _ _ q.1 (by simp) (by simp)))).1 rfl
    simp only [sdK, List.mem_eraseDups, List.mem_filter] at my; simp at e1 e2
    obtain ⟨_, v, w⟩ := k.y.seeds y my.1; rw [e1] at v w
    exact ⟨(w j' (by omega)).symm, v⟩
  by_cases kn : ∃ a, m.key = some a ∧ (∀ a', ¬c.al.ky 0 a a') ∧ ∀ p', ¬c.al.pa a.1 p'
  · exact .inr kn
  refine .inl ⟨_, _, (nt_pr S k.d F F' h sp ?_).2, c1.symm⟩
  have kk := key_known kn; rw [(pkn_inj c.X c2).1] at kk
  have T : c.T = s.t.out.reverse ++ [.notes (lastK g s c.C)] := by rw [T_eq k.x, zs_fst k.x]
  have v0 : ∀ {a}, (∀ i, a ≠ .cm i) → a ∈ vis c.on c.C c.T → a ∈ (leakN (CoreLeakView.on g) c.C s.t.out.reverse).words ∨
      ∃ n ∈ lastK g s c.C, a = .clW n.cls ∨ a = .rcm n.grp ∨ ∃ b, n.key = some b ∧ a = .key b.1 b.2 := fun n m => by
    rw [T] at m; refine (vis_snoc.1 m).imp (fun m => k.x.on.1 ▸ vis_words S n m) fun ⟨n, u, z, w⟩ => ⟨n, u, ?_⟩
    rcases e : n.key with _ | ⟨p, i⟩ <;> simp [opening, e, keyD, Doc.tup, Doc.list, Doc.words] at w ⊢ <;> grind
  have mem : (c.X.at_ r t).n ∈ lastK g s c.C := by
    simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨_, ⟨sd, ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · obtain ⟨z, mz, v, f⟩ := sh; rw [T, List.mem_append, List.mem_singleton] at mz
      rcases mz with mz | rfl
      · exact k.x.on.1 ▸ vis_words S (by simp) (sh_vis (a := (2, _)) ⟨z, mz, v, f⟩ (by simp [ev, Doc.tup, Doc.list, Doc.words]))
      · cases List.mem_singleton.1 f
    · have := (h.1.2.2.2 _ (.inr rfl)).elim (·.2.1) (·.2.1); simp only [n1, sp, Bool.false_eq_true, if_false] at this
      exact (v0 (by simp) this).resolve_right (by simp)
    · cases e : (c.X.at_ r t).n.key with
      | none => rfl
      | some a =>
        simp only [e, Option.all_some, pak, Bool.or_eq_true, List.contains_iff_mem] at kk ⊢
        rcases or_assoc.2 kk with z | z
        · rcases v0 (by simp) (z.elim id (paks_vis S)) with z | ⟨n, u, z⟩
          · exact .inl z
          · simp at z; simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true] at u
            obtain ⟨y, u, rfl⟩ := u; simpa [z] using u.2.2
        · exact .inr ((v0 (by simp) z).resolve_right (by simp))
  have w : ∀ {a}, (2, a) ∈ (opening (c.X.at_ r t).n).words → a ∈ vis c.on c.C c.T := fun m => by rw [T]; exact vis_snoc.2 (.inr ⟨_, mem, _, m⟩)
  simp only [opened, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨⟨w (by simp [opening, Doc.tup, Doc.list, Doc.words]), w (by simp [opening, Doc.tup, Doc.list, Doc.words])⟩, kk⟩
theorem extraK {Rk : Term → Term → Prop} (hk : ∀ i, Rk (c.X.hk i) (c.Y.hk i)) (ad : Ad c s s' Rk) (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) : c.ExtraR Rk := by
  have F := (fitsK k.x).1; have F' := (fitsK k.y).1
  have af : ∀ {p p' q'}, c.ac p p' → c.ac p q' → p' = q' := fun a b => by
    have := (k.B _ _ _ _ ((k.ac _ _).1 a).1 ((k.ac _ _).1 b).1).1 rfl; injection this
  have ow : ∀ a b, c.X.own (2 * a) = (s.t.plan a).p ∧ c.Y.own (2 * b) = (s'.t.plan b).p := fun a b =>
    ⟨by rw [(k.x.one _).2.2.2, show 2 * a / 2 = a by omega], by have := (k.y.one (2 * b)).2.2.2; rwa [show 2 * b / 2 = b by omega] at this⟩
  refine { C := k.C, sd := sd_K k, fresh := fresh_of fun r => ?_, hk, adv := fun m a b => ?_, u := fun r r' h => ?_, run := fun r r' h => ?_, kc := fun r r' _ _ _ ⟨j, j', l⟩ => ?_,
           rh := fun r r' h => ⟨(k.x.one r).2.1, fun t o => op_uniq k ((k.rh _ _).1.1 h) (o.elim (k.rh _ _).1.1 id)⟩,
           lk := fun r j r' j' h => absurd h ((k.rh r r').2.2.2 j j').1, cd := fun r j r' j' h => absurd h ((k.rh r r').2.2.2 j j').2,
           pa := fun p p' h => ?_, ac := fun p p' h => ⟨fun _ => af h, fun a a' y e => ?_, fun r r' y tf e => ?_⟩, tf := fun r r' h => ?_,
           pf := fun r r' => (k.rh r r').2.1.1, kf := fun r r' h => absurd h (k.rh r r').2.2.1 }
  · obtain ⟨x, m, e⟩ := z r
    refine ⟨x, m, fun x' a => ?_⟩
    rcases a.1 with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp only at e <;> omega
  · rw [k.x.sk.2.2.2.1] at a; rw [k.x.sk.2.2.1] at b
    rcases sc_src k.x.ok a with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨y, u, rfl, _⟩ <;> (try (rw [e] at b; cases b))
    obtain ⟨y', u', n, q⟩ := ad y u
    exact ⟨_, _, n, rfl, rfl, show c.symm.X.src _ = _ from k.y.sk.2.2.1 ▸ src_adv k.y.ok (got_cls k.y.ok u'), q⟩
  · obtain ⟨a, b, rfl, rfl, u, u', w, _⟩ := op_items k h
    have := (q_facts k.y u').2.2.2.2.2.2.2.2.2.1; simp only [Cx.symm] at this
    rw [(q_facts k.x u).2.2.2.2.2.2.2.2.2.1, this]; exact w
  · have gn : c.X.gnd r = c.Y.gnd r' := Option.ext fun t => ⟨gnd_half k h, gnd_half k.symm h.symm⟩
    obtain ⟨a, b, rfl, rfl, u, u', w, _⟩ := op_items k h
    obtain ⟨cp, pb, _⟩ := op_same k u u' h
    have X := k.x.cl a u; have Y := k.y.cl b u'; have o := k.x.one (2 * a); have o' := k.y.one (2 * b)
    have c' := (q_facts k.y u').2.2.2.2.2.2.2.2.1; simp only [Cx.symm] at Y o' c'
    have ru := run_eq k.C (op_n h) gn (by simp [LeakWd.feo, LeakWd.fe, o.1, o'.1, c', (q_facts k.x u).2.2.2.2.2.2.2.2.1, cp])
      fun t l => ⟨(op_oa h l).1, (dm_open (op_oa h l).2.2.1).1⟩
    refine ⟨o.1.trans o'.1.symm, by rw [X.2.2.2.2.1, Y.2.2.2.2.1, LeakWd.c, LeakWd.c, op_n h, k.C], gn, ?_, fun j _ => by rw [X.2.2.2.2.2 j, Y.2.2.2.2.2 j, ru, pb, w, (op_num k h).2]⟩
    unfold RhoOK; rw [o.2.1, o'.2.1]; exact (k.rh _ _).1.2 h
  · have h : c.al.op r r' := let z := l.1.resolve_left ((k.rh r r').2.2.2 j j').1; ⟨z.1, z.2.1⟩
    obtain ⟨a, b, rfl, rfl, _⟩ := op_items k h
    have o' := (k.y.one (2 * b)).2.2.1; simp only [Cx.symm] at o'
    rw [(k.x.one _).2.2.1, o', show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]; exact (op_num k h).1
  · refine (k.ac _ _).2 ⟨k.sub _ _ (k.d.pi _ _ h.1.1 (by simp) (by simp)), ?_, ?_⟩ <;> simp only [Au, Bool.or_eq_true, List.contains_iff_mem]
    · exact .inr (visK k (by simp) h.1.2.1)
    · exact .inr (visK k.symm (by simp) h.2.2.1)
  · have ak : ∀ {b}, c.R (2, kn 3 a) (2, kn 3 b) → b = a' := fun q => by
      have := (k.d.B _ _ _ _ (k.d.pi _ _ q (by simp) (by simp)) (k.d.pi _ _ y.1.2.1 (by simp) (by simp))).1 rfl
      simp [kn] at this; exact Prod.ext this.1 this.2
    rcases y.1.2.2.2.1 rfl with ⟨r, t, ⟨q, o, rfl⟩, sp, ky⟩ | hx
    · obtain ⟨i, j, me, u, u', op, _, _, ac⟩ := opn_items k o; rw [me] at sp ky
      have oa := op_oa op sp.1
      have sp' : c.Y.sp (2 * j) t := ⟨op_n op ▸ sp.1, oa.1.symm.trans sp.2⟩
      have p1 := (k.x.cl i u).2.2.1 t sp; have p2 := (k.y.cl j u').2.2.1 t sp'
      obtain ⟨b, kb⟩ := Option.isSome_iff_exists.1 ((F'.wf.scA _ t op.2.1 sp'.1).2 sp'.2)
      have dm : DM c.Rb (akD (c.X.at_ (2 * i) t).n.key) (akD (c.symm.X.at_ (2 * j) t).n.key) := oa.2.2.2 sp.2
      simp only [LeakWd.acc, ky, kb, akD, dm_w, Option.getD_some] at dm p1 p2
      obtain rfl := ak dm.1
      rw [(ow i j).1, e] at p1
      have sn : CoreLeakView.spends s i = true := by
        unfold CoreLeakView.spends; rw [← (q_facts k.x u).2.2.2.2.2.1.any_eq, ← actsK k.x]
        exact List.any_eq_true.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 sp.1), sp.2⟩
      exact (p2.trans (ow i j).2).trans (af (p1 ▸ ac rfl sn (p1 ▸ ((k.ac _ _).1 h).2.1)) h)
    · have m := (k.hx a).1.1 hx
      obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 _ m
      obtain ⟨_, _, ac, ky⟩ := host_pair k m m' q rfl
      obtain ⟨b, _, rfl, kz⟩ := ky a rfl
      rw [← ak kz.1.2.1]; exact af (e ▸ ac) h
  · obtain ⟨q, o, rfl⟩ := y.1.2
    obtain ⟨i, j, me, u, u', op, _, _, ac⟩ := opn_items k o
    obtain rfl := op_uniq k ⟨y.1.1, y.2.1⟩ (me ▸ op); rw [me] at tf e; rw [(k.x.cl i u).1] at tf; rw [(ow i j).1] at e
    exact (ow i j).2.trans (af (e ▸ ac rfl (by simpa using tf) (e ▸ ((k.ac _ _).1 h).2.1)) h)
  · obtain ⟨a, b, rfl, rfl, u, u', _⟩ := op_items k ⟨h.1.1, h.2.1⟩
    have := (k.y.cl b u').1; simp only [Cx.symm] at this
    rw [(k.x.cl a u).1, this, (op_same k u u' ⟨h.1.1, h.2.1⟩).2.2]
end LedgerRules.Priv.TallyMatch
