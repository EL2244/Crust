import LedgerRules.AlignedKnowledge
import LedgerRules.PlainRunForms
/-! The table. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles} {k : Nat} {u v : KW p}
section
variable (hP : P.Ok) (ow : P.own = false) (h : inPlain p.x = true) (nt : taped p.w = false) (F : Forms p)
include hP ow h nt F
theorem out_words {n r f e} (ln : n ≤ p.ms.length) (o : Out p n r f e) : ∃ k < n, ∃ x c, p.w.plan? r = some x ∧ x.plan.q.chg (symOps p.lt) P = some c ∧
    (∀ a, a ∈ x.plan.q.hd.As ∨ a ∈ x.plan.q.hd.memo ∨ a = (atFee c f).cm (symOps p.lt) ∨
      (∃ y ∈ (wired x.plan).map (pairOf p x.p e), a = y.1 ∨ a = y.2) → a ∈ (ent p k).words) ∧
    ∀ m, (ChgOf p r m ∨ ∃ t, OutAt p r t m) → acct p m.pk = none → m.rcm ∈ (ent p k).words := by
  have g := pl_of h
  obtain ⟨k, j, v, k', an, l, s, V⟩ := o
  obtain ⟨y, x, c, nd, keep, cl, hy, fin, c1, _, yp, _⟩ := ver_at g hP ow nt V
  have kk := via_lt F s V
  obtain ⟨w, y', z, s, hy', mz, ez⟩ : ∃ w y' z, PackAt p k j w ∧ p.w.pack? w = some y' ∧ z ∈ (id y'.pack : Pack Term) ∧ (id y.pack : Pack Term).map (·.1) = [z.1] := by
    rcases s with s | ⟨_, rfl | ⟨w, y', _, s, a, b, c⟩⟩
    · exact ⟨_, _, _, s, hy, by erw [yp]; exact .head _, by erw [yp]; rfl⟩
    · omega
    · cases hy.symm.trans b; obtain ⟨z, m, e⟩ := c _ (by erw [yp]; exact .head _); exact ⟨w, y', z, s, a, m, by erw [yp, e]; rfl⟩
  obtain ⟨u, a, lt, _, w1, w2⟩ := pack_words h s hy'
  obtain ⟨b, ht, an⟩ := z; erw [yp] at ez; cases ez
  have ux := keep k u (Nat.le_of_lt kk) a
  refine ⟨k, l, x, c, fin, c1, fun a m => w1 a (mem_list.2 ⟨_, mem_map_of_mem mz, by simpa [dPack, Doc.bag, Doc.list, Doc.words] using body_words (n := ht) (an := an) m⟩), fun m s n => ?_⟩
  obtain ⟨_, kb, _, _, _, _, hx, B, mk, src⟩ := out_key hP ow h nt s
  cases fin.symm.trans hx
  have hk := (B.hk.2 u k (B.new k u a (List.getElem?_eq_some_iff.1 (plan?_iff.1 ux)).1) a _ mk n).2.1
  have : ∀ z : Note Term, z.pk = m.pk → z ∈ madeAll (KCo p) x.plan (UInt64.ofNat f).toNat → z.rcm ∈ (ent p k).words := fun z e mz' =>
    w2 _ mz z (mem_madeBy.2 ⟨r, x, ux, by rw [id_of hP a ux, cl]; rfl, mz'⟩)
      (Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (show z.pk ∈ _ from e ▸ hk)))) _ note_words.2.2
  rcases src with s | s
  · exact this (atFee m _) rfl (mem_append_right _ (mem_map_of_mem (Option.mem_toList.2 s)))
  · exact this m rfl (mem_append_left _ s)
theorem vis_K (n) (ln : n ≤ p.ms.length) (ν a) (s : Shown p n ν) (v : Val p ν a) : ∃ k < n, a ∈ (ent p k).words := by
  have pr : ∀ {r t m f e}, OutAt p r t m → Out p n r f e → ∃ k < n, m.cm (symOps p.lt) ∈ (ent p k).words ∧ m.psi ∈ (ent p k).words := fun o t => by
    obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt F ln t
    obtain ⟨_, _, a, j, s, y, sp, rfl⟩ := o
    cases (s.rec_eq hx).2
    exact ⟨k, l, w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), .inl (by simp [pairOf, sp])⟩))),
      w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), .inr (by simp [pairOf, sp])⟩)))⟩
  cases v with
  | A t y =>
    obtain ⟨_, _, o⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt F ln o
    cases (t.rec_eq hx).2; exact ⟨k, l, w _ (.inl (mem_of_getElem? y))⟩
  | nf e t y sp =>
    obtain ⟨_, _, o, q⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt F ln o
    obtain ⟨rfl, rfl⟩ := t.rec_eq hx
    exact ⟨k, l, w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), q.imp (by rintro rfl; simp [pairOf, sp]) (by rintro rfl; simp [pairOf, sp])⟩)))⟩
  | cm o => obtain ⟨_, _, t⟩ := s; exact let ⟨k, l, a, _⟩ := pr o t; ⟨k, l, a⟩
  | pad o =>
    rcases s with ⟨_, _, t⟩ | ⟨k, l, m, t⟩
    · exact let ⟨k, l, _, a⟩ := pr o t; ⟨k, l, a⟩
    · cases o.one t.choose_spec.2.2; exact ⟨k, l, note_ent h t ▸ note_words.2.1⟩
  | rcm o =>
    rcases s with ⟨_, _, m, t, o', e⟩ | ⟨k, l, m, t⟩
    · cases o.one o'; obtain ⟨k, l, _, _, _, _, _, w⟩ := out_words hP ow h nt F ln t; exact ⟨k, l, w _ (.inr ⟨_, o⟩) e⟩
    · cases o.one t.choose_spec.2.2; exact ⟨k, l, note_ent h t ▸ note_words.2.2⟩
  | cmF f o =>
    obtain ⟨_, t⟩ := s; obtain ⟨k, l, x, c, hx, c1, w, _⟩ := out_words hP ow h nt F ln t
    obtain ⟨_, _, s, c2⟩ := o
    cases (s.rec_eq hx).2; cases c1.symm.trans c2; exact ⟨k, l, w _ (.inr (.inr (.inl rfl)))⟩
  | rcmF o =>
    obtain ⟨_, _, m, t, o', e⟩ := s; obtain ⟨k, l, x, c, hx, c1, _, w⟩ := out_words hP ow h nt F ln t
    have := w _ (.inl o') e
    obtain ⟨_, _, s, c2⟩ := o; obtain ⟨_, _, s', c3⟩ := o'
    cases (s.rec_eq hx).2; cases (s'.rec_eq hx).2; cases c3.symm.trans c2; exact ⟨k, l, this⟩
  | memo r i =>
    obtain ⟨⟨_, _, t⟩, _, _, s, il⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt F ln t
    obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, I⟩, _⟩ := shapes_K hP ow (pl_of h) nt _ _ _ s
    cases (s.rec_eq hx).2
    have e := congrArg Hd.memo I.hd
    rw [e] at il
    exact ⟨k, l, w _ (.inr (.inl (e ▸ mem_map_of_mem (by simpa using il))))⟩
  | rel t =>
    obtain ⟨k', rfl, ⟨k, l, j, v, r, f, an, e, s, V⟩ | ⟨l, v, _, x⟩ | ⟨_, k, l, j, v, y, s, hy, rl⟩⟩ := s
    · obtain ⟨y, _, _, _, _, _, hy, _, _, _, _, rl, _⟩ := ver_at (pl_of h) hP ow nt V
      rcases s with s | ⟨_, rfl | ⟨_, _, _, s, a, b, c⟩⟩
      · obtain ⟨_, _, _, w, _⟩ := pack_words h s hy; exact ⟨k, l, rl ▸ w⟩
      · omega
      · cases hy.symm.trans b; obtain ⟨_, _, _, w, _⟩ := pack_words h s a; exact ⟨k, l, rl ▸ c ▸ w⟩
    · obtain ⟨_, _, _, _, _, e⟩ := ent_any h x; exact ⟨k', l, e ▸ .head _⟩
    · obtain ⟨_, _, _, w, _⟩ := pack_words h s hy
      exact ⟨k, l, rl ▸ w⟩
  | pk a =>
    obtain ⟨k, l, x | ⟨r, t, m, o, e⟩⟩ := s
    · obtain ⟨_, v, e, _⟩ := ent_any h x; cases v; exact ⟨k, l, e ▸ .head _⟩
    · have := find?_some (p := fun a => pkOf (KCo p) (env p) a == m.pk) e
      exact ⟨k, l, note_ent h o ▸ beq_iff_eq.1 this ▸ note_words.1⟩
end
variable {h : Nat}
variable (G : inPlain p.x = true) (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (F : Forms p) (S : Shapes p) (M : More p)
include hP hv hl
theorem sound_p : LedgerRules.Sound (env p) p.w := Safe.sound (N := .plain (hGap_sound _ two hP R (Safe.ord_of p.ord) (numInj_sym p.lt) hl) hv)
  ⟨nc_sym _ _, numInj_sym _, hP⟩ (Subset.refl _) (run_inv p.ok) (envOk_sym p.ord)
theorem cred_pk {a i} {n : Note Term} (m : (a, n, i) ∈ p.w.credits) : n.pk = pkOf (design P two R Term (symOps p.lt)) (env p) a := by
  obtain ⟨b, _, _, _, x, _⟩ := (run_inv p.ok).credit _ m
  exact ((sound_p hP hv hl).credit _ m _ x).1
theorem cred_acct {a i} {n : Note Term} (m : (a, n, i) ∈ p.w.credits) : acct p n.pk ≠ none := fun e => by
  obtain ⟨b, _, _, _, x, _⟩ := (run_inv p.ok).credit _ m
  exact find?_eq_none.1 e a b (beq_iff_eq.2 ((sound_p hP hv hl).credit _ m _ x).1.symm)
include G
include F
/-- a name without source is a known seal or an older plan's -/
theorem src_ok (a : Upto p k u) : ∀ y ∈ u.names, y.src = none → Der (· ∈ u.K) y.nid ∨ ∃ r < u.plans.length, ∃ n : Note Term,
    n.cm (symOps p.lt) = y.nid ∧ ((∃ t, OutAt p r t n) ∨ ∃ m, ChgOf p r m ∧ n.psi = m.psi) := by
  refine upto_ind (fun u => ∀ y ∈ u.names, y.src = none → Der (· ∈ u.K) y.nid ∨ ∃ r < u.plans.length, ∃ n : Note Term,
    n.cm (symOps p.lt) = y.nid ∧ ((∃ t, OutAt p r t n) ∨ ∃ m, ChgOf p r m ∧ n.psi = m.psi)) nofun (fun _ u _ v _ b i => ?_) a
  obtain ⟨xs, e, o, _⟩ := b.grow.names
  have up : ∀ {x}, Der (· ∈ u.K) x → Der (· ∈ v.K) x := Der.mono fun _ m => .base (b.le.1.K.subset m)
  rw [e]
  refine nameS_ok (fun _ _ s _ _ => s) _ _ (fun x m z => ?_) fun y m z => (i y m z).imp up fun ⟨r, l, t⟩ => ⟨r, Nat.lt_of_lt_of_le l b.le.1.plen, t⟩
  rcases (o x m).src z with ⟨n, c | ⟨hd, c⟩, q⟩ | ⟨n, mn, y, my, c | c⟩
  · have := dq_note.1 fun x m => up (der_of_known (can_iff.1 c x m))
    exact .inl (q ▸ (closedV (lt := p.lt)).h3 ((closedV (lt := p.lt)).h2 this.2.2 this.1) this.2.1 (.num _))
  · obtain ⟨r, x, s, id, c⟩ := mem_madeBy.1 c
    obtain ⟨_, _, _, po⟩ := (run_inv b.pre).plan r x s
    obtain ⟨cl, D, ss, sg, tx⟩ := po.of_id id
    cases (LedgerRules.ite_some sg).2
    obtain ⟨_, _, s'⟩ := (Upto.below b.pre).closed r x s cl
    have sh : Shut p r x.p x.plan := ⟨_, s', cl, rfl, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, I⟩ := F.plan _ _ _ sh
    obtain ⟨n0, c0, _⟩ := I.chg
    have c := I.made hd n0 tx.symm c0 ▸ mem_madeBy.2 ⟨r, _, s', id, c⟩
    refine .inr ⟨r, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 (plan?_iff.1 s)).1 b.le.1.plen, n, q, (mem_append.1 c).imp (fun c => ?_) fun c => ?_⟩
    · obtain ⟨⟨a', j⟩, m', rfl⟩ := mem_map.1 c
      obtain ⟨t, et⟩ := mem_iff_getElem?.1 (mem_filter.1 m').1
      exact ⟨t, _, _, a', j, sh, et, by simpa using (mem_filter.1 m').2, rfl⟩
    · cases mem_singleton.1 c; exact ⟨n0, ⟨_, _, sh, c0⟩, rfl⟩
  · obtain ⟨t, mt, q⟩ := mem_map.1 c
    obtain ⟨l, r, x⟩ := append_of_mem my
    obtain ⟨y', s, c⟩ := mem_flatMap.1 (((sound_p hP hv hl).led n (b.le.2.nodes.subset mn)).born l y r x t mt)
    exact .inl (q ▸ seal_K b.post mn (x ▸ mem_append_left _ s) _ c)
  · obtain ⟨t, mt, q⟩ := mem_map.1 c
    exact .inl (q ▸ seal_K b.post mn my t mt)
include S M
omit G hv hl in
theorem shown_born {r t k0} (b : Born p k0 r) (s : Shown p h (.rcm r t) ∨ Shown p h (.cm r t)) : k0 < h := by
  rcases s with (⟨_, _, _, o, _⟩ | ⟨k, l, _, i, x, _⟩) | ⟨_, _, o⟩
  · exact out_born hP F S M o b
  · have := M.time _ _ _ b (.inr ⟨i, x⟩); omega
  · exact out_born hP F S M o b
/-- from its plan on, an output is named as the plan's -/
theorem out_src {r t i k0} {n : Note Term} (b : Born p k0 r) (o : OutAt p r t n) (e : noteAt p.w (.out r i) = some n) (a : Upto p k u) (l : k0 < k)
    (l' : k ≤ p.ms.length) : Hsrc u (n.cm (symOps p.lt)) ∧ Hnote u (n.cm (symOps p.lt)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ := id b
  obtain ⟨u0, m, v0, c⟩ := at_ex x
  refine upto_from (fun u => Hsrc u _ ∧ Hnote u _) (fun _ u _ v _ b i => ?_) c.post ?_ d u l' a
  · obtain ⟨xs, e, _⟩ := b.grow.names
    have := And.intro (i.1.name xs) (i.2.name xs); unfold Hsrc Hnote nids at this ⊢; rwa [e]
  obtain ⟨xs, en, _, pl, _⟩ := c.grow.names
  have D := c.did (pl_of G)
  have : (∃ a b d e f, m = .plan a b d e f) ∧ r = u0.plans.length ∧ ∃ x, v0.plan? r = some x ∧ x.closed = false := by
    show _ ∧ _ ∧ ∃ x, ((sk v0).plans[r]?).join = some x ∧ _
    generalize sk v0 = s, ent p k0 = z at D
    cases D; exact ⟨⟨_, _, _, _, _, rfl⟩, rfl, _, by simp; rfl, rfl⟩
  obtain ⟨⟨_, _, _, _, _, rfl⟩, rfl, y, ey, cy⟩ := this
  obtain ⟨sr, has⟩ := pl _ _ _ _ _ rfl
  have e0 : noteAt v0 (.out u0.plans.length i) = some n := by
    obtain ⟨z, s, t⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, q, w⟩ := grew_run c.rest (pl_of G) ey cy
    cases q.symm.trans s
    rcases w with rfl | ⟨_, _, _, w, _⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, ey, t⟩
    · have : z.outs = y.outs := w.trans ((map_congr_left fun z _ => Option.map_id').trans (map_id' _))
      exact Option.bind_eq_some_iff.2 ⟨_, ey, this ▸ t⟩
  obtain ⟨z, mz, ez, z1, z2⟩ := has i n e0
  refine ⟨?_, by have := Hnote.of_mem z1 z2 xs u0 mz; rw [ez] at this; unfold Hnote nids at this ⊢; rw [en]; exact this⟩
  unfold Hsrc nids; rw [en]
  refine ⟨(show n.cm (symOps p.lt) = z.nid from ez.symm) ▸ (nids_pre xs u0).2 z mz,
    nameS_ok (P := fun y => y.nid = _ → y.src.isSome = true) (fun _ _ a _ _ => a) _ _ (fun x m _ => sr x m) fun y m q => ?_⟩
  refine Option.isSome_iff_ne_none.2 fun no => ?_
  rcases src_ok G hP hv hl F c.pre y m no with d | ⟨r, l, n', q', ⟨_, o'⟩ | ⟨_, o', w⟩⟩
  · have nb : ∀ {ν}, ν = N.rcm _ t ∨ ν = N.cm _ t → ¬ Shown p k0 ν := fun e s =>
      Nat.lt_irrefl _ (shown_born hP F S M b (e.imp (· ▸ s) (· ▸ s)))
    refine (opq_K S hP (.cm o) (fun _ _ e => by cases e; exact nb (.inl rfl)) nofun).secret (fun ⟨μ, s, w⟩ => ?_)
      (q ▸ known_der (pl_of G) hP hl F S M c.pre d)
    have g := val_tg S w
    generalize e : n.cm (symOps p.lt) = a at w
    rw [cm_eq] at g
    cases w <;> first | tagne g | skip
    · obtain ⟨rfl, rfl⟩ := psi_inj S o ‹_› (congrArg _ (cm_inj e)); exact nb (.inr rfl) s
    · have := out_ne_chg S o ‹ChgOf ..›; exact this (congrArg Note.psi (cm_inj e) :)
  · cases cm_inj (q'.trans q); exact Nat.ne_of_lt l (psi_inj S o' o rfl).1
  · cases cm_inj (q'.trans q); exact out_ne_chg S o o' w
theorem got_ne {i m} {n : Note Term} (e : p.w.got[i]? = some n) (x : noteAt p.w m = some n) (ac : acct p n.pk ≠ none) : m = .got i := by
  obtain ⟨j, l, u, b, tip, v, y, a, lu, _⟩ := got_at (pl_of G) pre_all e
  have d : DV p j n.rcm := know_K (pl_of G) hP hl F S M j j _ (.inr ⟨Nat.le_refl _, by
    rw [inp_eq a.mv]; exact (by simp [Doc.tup, Doc.list, Doc.words, dNote, Doc.ws, dn] : n.rcm ∈ (Doc.tup 5 [.n tip, dNote n]).words)⟩)
  have da := deliver_at (pl_of G) a
  cases m with
  | got i' =>
    obtain ⟨j', _, u', _, _, v', y', a', lu', _⟩ := got_at (pl_of G) pre_all x
    have da' := deliver_at (pl_of G) a'
    have pre : ∀ {j u m v e}, At p j u m v e → nids v <+: nids p.w := fun {j _ _ v _} a => by
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le a.lt
      refine upto_from (nids v <+: nids ·) (fun _ u _ v _ b i => ?_) a.post (prefix_refl _) d _ (Nat.le_of_eq e.symm) (e ▸ pre_all)
      obtain ⟨xs, e, _⟩ := b.grow.names
      have := i.trans (nids_pre xs u).1; unfold nids at this ⊢; rwa [e]
    cases (plain_read G).2.1 _ _ _ _ _ _ _ _ a.ev.1 a'.ev.1 (by rw [da.2.2.1, da'.2.2.1, ← idx_pre (pre a) da.1, ← idx_pre (pre a') da'.1])
    cases Upto.eq a.pre a'.pre
    rw [← lu, ← lu']
  | chg r f =>
    obtain ⟨m, o, rfl⟩ := chg_at x
    obtain ⟨_, _, _, _, o', no⟩ := rcmF_shown S o d
    cases o.same o'; exact absurd no ac
  | out r i' =>
    obtain ⟨k0, b, sh⟩ := M.opn _ _ _ x
    obtain ⟨r', t, n', s, o, e'⟩ := rcm_val S (Classical.not_not.1 fun c => (opq_h (.head _) (sec_coin S _ _)).secret c (sh ▸ d))
    obtain ⟨q, pl, k1, _, _, _, _, _, _, st, s1, _, _, _, e1⟩ := out_shape S o
    rw [e1] at e'; simp only [hT_inj, List.cons.injEq, Term.coin.injEq] at e'
    obtain rfl : k1 = k0 := by omega
    cases b.eq s1.ck.1
    obtain ⟨t', o'⟩ := note_out F st x
    exact absurd (out_src G hP hv hl F S M b o' x a.post (Nat.lt_succ_of_lt (shown_born hP F S M b (.inl s))) a.lt).1 da.2.1
/-- a delivered note has no twin under another value -/
theorem got_twin {i : Nat} {m} {n n' : Note Term} (e : p.w.got[i]? = some n) (x : noteAt p.w m = some n') (ac : acct p n.pk ≠ none)
    (e1 : n'.pk = n.pk) (e2 : n'.rcm = n.rcm) (e3 : n'.psi = n.psi) : n' = n := by
  obtain ⟨j, l, u, b, tip, v, y, a, lu, _⟩ := got_at (pl_of G) pre_all e
  have d : DV p j n'.rcm := e2 ▸ know_K (pl_of G) hP hl F S M j j _ (.inr ⟨Nat.le_refl _, by
    rw [inp_eq a.mv]; exact (by simp [Doc.tup, Doc.list, Doc.words, dNote, Doc.ws, dn] : n.rcm ∈ (Doc.tup 5 [.n tip, dNote n]).words)⟩)
  have da := deliver_at (pl_of G) a
  cases m with
  | got i' =>
    obtain ⟨j', _, u', _, _, v', y', a', lu', _⟩ := got_at (pl_of G) pre_all x
    have da' := deliver_at (pl_of G) a'
    have pre : ∀ {j u m v e j' u' m' v' e' s}, At p j u m v e → At p j' u' m' v' e' → j ≤ j' → Hnote v s → Hnote v' s := fun {j _ _ v _ j' _ _ v' _ s} a a' l i => by
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ l)
      refine upto_from (Hnote · s) (fun _ u _ v _ b i => ?_) a.post i d _ (e ▸ a'.lt) (e ▸ a'.post)
      obtain ⟨xs, e, _⟩ := b.grow.names
      have := i.name xs; unfold Hnote nids at this ⊢; rwa [e]
    rcases Nat.le_total j j' with c | c
    · exact (da'.2.2.2.2 _ (pre a a' c da.2.2.2.1) e1.symm e2.symm e3.symm).symm
    · exact da.2.2.2.2 _ (pre a' a c da'.2.2.2.1) e1 e2 e3
  | chg r f =>
    obtain ⟨m, o, rfl⟩ := chg_at x
    obtain ⟨_, _, _, _, o', no⟩ := rcmF_shown S o d
    cases o.same o'; exact absurd (e1 ▸ no) ac
  | out r i' =>
    obtain ⟨k0, b, sh⟩ := M.opn _ _ _ x
    obtain ⟨r', t, n2, s, o, e'⟩ := rcm_val S (Classical.not_not.1 fun c => (opq_h (.head _) (sec_coin S _ _)).secret c (sh ▸ d))
    obtain ⟨q, pl, k1, _, _, _, _, _, _, st, s1, _, _, _, e4⟩ := out_shape S o
    rw [e4] at e'; simp only [hT_inj, List.cons.injEq, Term.coin.injEq] at e'
    obtain rfl : k1 = k0 := by omega
    cases b.eq s1.ck.1
    obtain ⟨t', o'⟩ := note_out F st x
    have z := out_src G hP hv hl F S M b o' x a.post (Nat.lt_succ_of_lt (shown_born hP F S M b (.inl s))) a.lt
    exact da.2.2.2.2 _ z.2 e1 e2 e3
theorem note_same {m m'} {n n' : Note Term} (x : noteAt p.w m = some n) (y : noteAt p.w m' = some n') (ac : acct p n.pk ≠ none) (a : Used p m) (b : Used p m')
    (e1 : n.pk = n'.pk) (e2 : n.rcm = n'.rcm) (e3 : n.psi = n'.psi) : n = n' := by
  have oc : ∀ {r i r' f} {n n' : Note Term}, noteAt p.w (.out r i) = some n → noteAt p.w (.chg r' f) = some n' → n.rcm ≠ n'.rcm := fun x y q => by
    obtain ⟨_, _, e⟩ := M.opn _ _ _ x; obtain ⟨m, o, rfl⟩ := chg_at y
    obtain ⟨_, _, _, _, _, _, e'⟩ := chg_shape S o
    exact absurd (hT_inj.1 (e.symm.trans (q.trans e'))).1 (by decide)
  cases m with
  | got => exact (got_twin G hP hv hl F S M x y ac e1.symm e2.symm e3.symm).symm
  | out r i => cases m' with
    | got => exact got_twin G hP hv hl F S M y x (e1 ▸ ac) e1 e2 e3
    | chg => exact (oc x y e2).elim
    | out r' i' =>
      obtain ⟨k, s, e⟩ := M.opn _ _ _ x; obtain ⟨k', t, e'⟩ := M.opn _ _ _ y
      rw [e, e'] at e2; simp only [hT_inj, List.cons.injEq, Term.coin.injEq] at e2
      obtain rfl : k = k' := by omega
      cases s.eq t; obtain rfl : i = i' := by omega
      exact Option.some.inj (x.symm.trans y)
  | chg r f => cases m' with
    | got => exact got_twin G hP hv hl F S M y x (e1 ▸ ac) e1 e2 e3
    | out => exact (oc y x e2.symm).elim
    | chg r' f' =>
      obtain ⟨_, o, rfl⟩ := chg_at x; obtain ⟨_, o', rfl⟩ := chg_at y
      cases rcmF_inj S o o' e2
      obtain ⟨_, _, _, _, _, _, s⟩ := a _ _ rfl; obtain ⟨_, _, _, _, _, _, t⟩ := b _ _ rfl
      cases F.one _ s _ t (.inr rfl); exact Option.some.inj (x.symm.trans y)
theorem ref_inj {m m'} {n : Note Term} (x : noteAt p.w m = some n) (y : noteAt p.w m' = some n) (ac : acct p n.pk ≠ none) (a : Used p m) (b : Used p m') :
    m = m' := by
  have oc : ∀ {r i r' f}, noteAt p.w (.out r i) = some n → noteAt p.w (.chg r' f) = some n → False := fun x y => by
    obtain ⟨_, _, e⟩ := M.opn _ _ _ x; obtain ⟨m, o, rfl⟩ := chg_at y
    obtain ⟨_, _, _, _, _, _, e'⟩ := chg_shape S o
    exact absurd (hT_inj.1 (e.symm.trans e')).1 (by decide)
  cases m' with
  | got => exact got_ne G hP hv hl F S M y x ac
  | out r' i' => cases m with
    | got => exact (got_ne G hP hv hl F S M x y ac).symm
    | chg => exact (oc y x).elim
    | out r i =>
      obtain ⟨k, s, e⟩ := M.opn _ _ _ x; obtain ⟨k', t, e'⟩ := M.opn _ _ _ y
      rw [e] at e'; simp only [hT_inj, List.cons.injEq, Term.coin.injEq] at e'
      obtain rfl : k = k' := by omega
      rw [s.eq t, show i = i' by omega]
  | chg r' f' => cases m with
    | got => exact (got_ne G hP hv hl F S M x y ac).symm
    | out => exact (oc x y).elim
    | chg r f =>
      obtain ⟨_, o, rfl⟩ := chg_at x; obtain ⟨_, o', e⟩ := chg_at y
      cases rcmF_inj S o o' (congrArg Note.rcm e :)
      obtain ⟨_, _, _, _, _, _, s⟩ := a _ _ rfl; obtain ⟨_, _, _, _, _, _, t⟩ := b _ _ rfl
      cases F.one _ s _ t (.inr rfl); rfl
omit G hv S M in
theorem out_lt {r f e} (o : Out p h r f e) : e < 2 ^ 62 := by
  obtain ⟨_, _, _, _, _, _, _, x⟩ := o
  obtain ⟨_, _, _, _, nd, _, _, _, en, _, _, rfl, _⟩ := F.ver _ _ _ _ _ _ x
  have := (node_spec hP hl en).1; have := Nat.div_le_self (nd.chain.length - 1 - P.lag) P.E
  unfold Par.x; omega
theorem nf_inj {r t e r' t' e' a} (s : Shown p h (.nf r t e)) (s' : Shown p h (.nf r' t' e')) (x : Val p (.nf r t e) a) (y : Val p (.nf r' t' e') a) :
    r = r' ∧ t = t' ∧ e = e' := by
  cases x with | @nf _ q pl _ a j _ sh w sp =>
  generalize z : nfT p q j a.nt e = b at y
  cases y with | @nf _ q' pl' _ a' j' _ sh' w' sp' =>
  simp only [nf_eq hP, kyT, vrT, hT_inj, List.cons.injEq, Term.seed.injEq, true_and, and_true] at z
  obtain ⟨⟨⟨rfl, z0⟩, _, z1, z2⟩, z3⟩ := z
  obtain rfl : j = j' := by injection z0 with z0; exact Int.ofNat_inj.1 z0
  obtain ⟨_, _, o, c⟩ := s; obtain ⟨_, _, o', c'⟩ := s'
  have := out_lt hP hl F o; have := out_lt hP hl F o'
  obtain ⟨_, m⟩ := M.fund _ _ _ _ _ _ sh w sp; obtain ⟨_, m'⟩ := M.fund _ _ _ _ _ _ sh' w' sp'
  obtain ⟨k, _, _, _, _, ord, u⟩ := S _ _ _ sh; obtain ⟨k', _, _, _, _, ord', u'⟩ := S _ _ _ sh'
  obtain ⟨i, _, oi, ci⟩ := u.idx w; obtain ⟨i', _, oi', ci'⟩ := u'.idx w'
  obtain ⟨_, ins, _, _, _, _, _, _, _, ev, rfl, I⟩ := u.born; obtain ⟨_, ins', _, _, _, _, _, _, _, ev', rfl, I'⟩ := u'.born
  obtain ⟨_, n, ei, na⟩ := I.sp _ _ _ _ oi w (ci.1 sp); obtain ⟨_, n', ei', na'⟩ := I'.sp _ _ _ _ oi' w' (ci'.1 sp')
  have f : (ins.map (·.2))[i]? = some n := by rw [getElem?_map, ei]; rfl
  have f' : (ins'.map (·.2))[i']? = some n' := by rw [getElem?_map, ei']; rfl
  have a1 := (plain_read G).1 i' ev ev' f
  have a2 := (plain_read G).1 i ev' ev f'
  have en := note_same G hP hv hl F S M na na' (cred_acct hP hv hl m) a1.1 a2.1 ((cred_pk hP hv hl m).trans (cred_pk hP hv hl m').symm) z1 z2
  cases ref_inj G hP hv hl F S M na (en ▸ na') (cred_acct hP hv hl m) a1.1 a2.1
  obtain ⟨rfl, rfl⟩ := a1.2 f'
  cases u.ck.1.eq u'.ck.1
  cases F.one _ I.ev.2 _ I'.ev.2 rfl
  exact ⟨rfl, u.nodup oi oi', nT_eq (by omega) (by omega) z3⟩
theorem inj_K {ν μ a} (s : Shown p h ν) (s' : Shown p h μ) (x : Val p ν a) (y : Val p μ a) : ν = μ := by
  have g := (val_tg S x).symm.trans (val_tg S y)
  cases ν <;> cases μ <;> first | tagne g | skip
  case A.A => obtain ⟨rfl, rfl⟩ := a_inj S x y; rfl
  case nf.nf => obtain ⟨rfl, rfl, rfl⟩ := nf_inj G hP hv hl F S M s s' x y; rfl
  all_goals (obtain ⟨b, e, z⟩ : ∃ b, a = b ∧ Val p _ b := ⟨a, rfl, y⟩; clear y; cases x; cases z)
  case cm.cm _ o _ o' => obtain ⟨rfl, rfl⟩ := psi_inj S o o' (congrArg _ (cm_inj e)); rfl
  case cm.cmF _ o _ o' => exact (out_ne_chg S o o' (congrArg Note.psi (cm_inj e) :)).elim
  case cmF.cm _ o _ o' => exact (out_ne_chg S o' o (congrArg Note.psi (cm_inj e.symm) :)).elim
  case cmF.cmF _ o _ o' =>
    cases rcmF_inj S o o' (congrArg Note.rcm (cm_inj e) :)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, u⟩ := s; obtain ⟨_, _, _, _, _, _, _, _, _, _, u'⟩ := s'
    cases F.one _ (mem_of_getElem? u) _ (mem_of_getElem? u') (.inr rfl); rfl
  case pad.pad _ o _ o' => obtain ⟨rfl, rfl⟩ := psi_inj S o o' e; rfl
  case rcm.rcm _ o _ o' => obtain ⟨rfl, rfl⟩ := rcm_inj S o o' e; rfl
  case rcmF.rcmF _ o _ o' => rw [rcmF_inj S o o' e]
  case pk.pk => rw [pk_eq hP, pk_eq hP] at e; rw [pkT_inj e]
  all_goals (injection e with e1 e2; first | omega | (congr 1 <;> omega))
theorem credit_K {a i tip ok} (x : p.x[k]? = some (.credit a (.got i) tip ok)) : ent p k = .n 1 := by
  refine (F.ent _ _ x).resolve_right fun ⟨j, l, m, _, n, y, e, e'⟩ => ?_
  obtain ⟨u, mv, v, b⟩ := at_ex x
  have D := b.did (pl_of G)
  have : ∃ n, noteAt u (.got i) = some n ∧ (a, n, tip) ∈ (sk v).credits := by
    generalize sk v = s, ent p k = z at D
    cases D; exact ⟨_, ‹_›, .head _⟩
  obtain ⟨n', s, t⟩ := this
  cases e'.symm.trans (note_up (pl_of G) b.pre s)
  cases got_ne G hP hv hl F S M e' e (cred_acct hP hv hl (b.le.2.credits.subset t))
  exact Nat.ne_of_lt l (((plain_read G).2.2 j k _ _ _ _ y).2 _ _ _ x)
theorem table_design (ow : P.own = false) (nt : taped p.w = false) : Table p where
  txid _ _ _ _ s d := tree_K hP F S s ((Der.hash d).resolve_left (not_val S (by simp only [tg]; decide)) _ (by rw [args_list]; simp))
  vis _ l := vis_K hP ow G nt F _ l
  know := know_K (pl_of G) hP hl F S M
  inj _ _ _ _ := inj_K G hP hv hl F S M
  opq _ _ _ := opq_K S hP
  credit _ _ _ _ _ := credit_K G hP hv hl F S M
  tree _ _ _ _ := tree_K hP F S
  seen _ _ _ v d k := seen_K S hP v d (k.imp_right fun ⟨b, _, e⟩ => ⟨b, e⟩)
end LedgerRules.Criterion.UnseenPacks
