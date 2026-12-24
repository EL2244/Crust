import DevicePrivacy.LedgerRules.ViewEntryForms
import DevicePrivacy.LedgerRules.PrivacyTableFacts
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Plain runs of the recursive design: Forms, Shapes, More. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
theorem Shut.rec_eq {r q pl x} (s : Shut p r q pl) (h : p.w.plan? r = some x) : q = x.p ∧ pl = x.plan := by
  obtain ⟨_, a, _, rfl, rfl⟩ := s; cases h.symm.trans a; exact ⟨rfl, rfl⟩
theorem OutAt.one {r t n n'} (a : OutAt p r t n) (b : OutAt p r t n') : n = n' := by
  obtain ⟨_, _, _, _, ⟨_, h, _, rfl, rfl⟩, w, _, rfl⟩ := a; obtain ⟨_, _, _, _, s, w', _, rfl⟩ := b
  cases (s.rec_eq h).2; cases w.symm.trans w'; rfl
variable (hP : P.Ok) (ow : P.own = false) (h : inPlain p.x = true) (nt : taped p.w = false)
include h in
theorem ent_any {k e} (x : p.x[k]? = some e) : EntIs p (fun _ _ => True) k (ent p k) e :=
  let ⟨_, _, _, a⟩ := at_ex x; ent_gen h a fun _ _ _ _ => trivial
include h in
theorem note_ent {k r t n} (a : NoteAt p k r t n) : ent p k = dNote n := by
  obtain ⟨i, x, e, _⟩ := a; rw [(ent_any h x).2, e]; rfl
include hP ow h nt
theorem out_key {r n} (s : ChgOf p r n ∨ ∃ t, OutAt p r t n) : ∃ x k iq ck gr hks, p.w.plan? r = some x ∧ Bn p r x k iq ck gr hks ∧
    n.pk ∈ x.req.outs.map Prod.fst ++ [x.req.chg] ∧ (x.plan.q.chg (symOps p.lt) P = some n ∨ n ∈ Plan.outs x.plan) := by
  rcases s with ⟨_, _, ⟨x, hx, cl, rfl, rfl⟩, c⟩ | ⟨t, _, _, a, j, ⟨x, hx, cl, rfl, rfl⟩, w, s, rfl⟩ <;>
    obtain ⟨k, iq, ck, gr, hks, B⟩ := birth hP ow (pl_of h) nt hx <;> obtain ⟨ord, dg, _, C⟩ := B.cf cl <;> refine ⟨x, k, iq, ck, gr, hks, hx, B, ?_⟩
  · obtain ⟨n', c1, c2, _⟩ := C.chg hP
    cases c.symm.trans c1; exact ⟨mem_append_right _ (c2 ▸ .head _), .inl c⟩
  · have l : t < ord.length := by
      have := (List.getElem?_eq_some_iff.1 w).1; rwa [(C.get hP).1, length_map, (C.get hP).2.1] at this
    refine ⟨?_, .inr (C.outs hP ▸ mem_map.2 ⟨_, mem_filter.2 ⟨mem_of_getElem? w, by simp [s]⟩, rfl⟩)⟩
    rcases C.at hP (getElem?_eq_getElem l) w with ⟨_, _, s', _⟩ | ⟨_, y, _, b, rfl⟩
    · cases s.symm.trans s'
    · exact mem_append_left _ (mem_map_of_mem (mem_of_getElem? b))
theorem out_words {n r f e} (o : Out p n r f e) : ∃ k < n, ∃ x c, p.w.plan? r = some x ∧ x.plan.q.chg (symOps p.lt) P = some c ∧
    (∀ a, a ∈ x.plan.q.hd.As ∨ a ∈ x.plan.q.hd.memo ∨ a = (atFee c f).cm (symOps p.lt) ∨
      (∃ y ∈ (wired x.plan).map (pairOf p x.p e), a = y.1 ∨ a = y.2) → a ∈ (ent p k).words) ∧
    ∀ m, (ChgOf p r m ∨ ∃ t, OutAt p r t m) → acct p m.pk = none → m.rcm ∈ (ent p k).words := by
  have g := pl_of h
  obtain ⟨k, j, v, k', an, l, s, V⟩ := o
  obtain ⟨y, x, c, nd, keep, cl, hy, fin, c1, _, yp, _⟩ := ver_at g hP ow nt V
  obtain ⟨u, a, lt, _, w1, w2⟩ := pack_words h s hy
  have kk : k' < k := by
    obtain ⟨k2, l2, z⟩ := pack_from g a lt hy; exact made_once g z (.inl ⟨_, _, _, _, V⟩) ▸ l2
  have ux := keep k u (Nat.le_of_lt kk) a
  rw [yp] at w1 w2
  refine ⟨k, l, x, c, fin, c1, fun a m => w1 a (body_words m), fun m s n => ?_⟩
  obtain ⟨_, kb, _, _, _, _, hx, B, mk, src⟩ := out_key hP ow h nt s
  cases fin.symm.trans hx
  have hk := (B.hk.2 u k (B.new k u a (List.getElem?_eq_some_iff.1 (plan?_iff.1 ux)).1) a _ mk n).2.1
  have : ∀ z : Note Term, z.pk = m.pk → z ∈ madeAll (KCo p) x.plan (UInt64.ofNat f).toNat → z.rcm ∈ (ent p k).words := fun z e mz =>
    w2 _ (.head _) z (mem_madeBy.2 ⟨r, x, ux, by rw [id_of hP a ux, cl]; rfl, mz⟩)
      (Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (show z.pk ∈ _ from e ▸ hk)))) _ note_words.2.2
  rcases src with s | s
  · exact this (atFee m _) rfl (mem_append_right _ (mem_map_of_mem (Option.mem_toList.2 s)))
  · exact this m rfl (mem_append_left _ s)
theorem vis_K (n ν a) (s : Shown p n ν) (v : Val p ν a) : ∃ k < n, a ∈ (ent p k).words := by
  have pr : ∀ {r t m f e}, OutAt p r t m → Out p n r f e → ∃ k < n, m.cm (symOps p.lt) ∈ (ent p k).words ∧ m.psi ∈ (ent p k).words := fun o t => by
    obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt t
    obtain ⟨_, _, a, j, s, y, sp, rfl⟩ := o
    cases (s.rec_eq hx).2
    exact ⟨k, l, w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), .inl (by simp [pairOf, sp])⟩))),
      w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), .inr (by simp [pairOf, sp])⟩)))⟩
  cases v with
  | A t y =>
    obtain ⟨_, _, o⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt o
    cases (t.rec_eq hx).2; exact ⟨k, l, w _ (.inl (mem_of_getElem? y))⟩
  | nf e t y sp =>
    obtain ⟨_, _, o, q⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt o
    obtain ⟨rfl, rfl⟩ := t.rec_eq hx
    exact ⟨k, l, w _ (.inr (.inr (.inr ⟨_, mem_map_of_mem (mem_of_getElem? y), q.imp (by rintro rfl; simp [pairOf, sp]) (by rintro rfl; simp [pairOf, sp])⟩)))⟩
  | cm o => obtain ⟨_, _, t⟩ := s; exact let ⟨k, l, a, _⟩ := pr o t; ⟨k, l, a⟩
  | pad o =>
    rcases s with ⟨_, _, t⟩ | ⟨k, l, m, t⟩
    · exact let ⟨k, l, _, a⟩ := pr o t; ⟨k, l, a⟩
    · cases o.one t.choose_spec.2.2; exact ⟨k, l, note_ent h t ▸ note_words.2.1⟩
  | rcm o =>
    rcases s with ⟨_, _, m, t, o', e⟩ | ⟨k, l, m, t⟩
    · cases o.one o'; obtain ⟨k, l, _, _, _, _, _, w⟩ := out_words hP ow h nt t; exact ⟨k, l, w _ (.inr ⟨_, o⟩) e⟩
    · cases o.one t.choose_spec.2.2; exact ⟨k, l, note_ent h t ▸ note_words.2.2⟩
  | cmF f o =>
    obtain ⟨_, t⟩ := s; obtain ⟨k, l, x, c, hx, c1, w, _⟩ := out_words hP ow h nt t
    obtain ⟨_, _, s, c2⟩ := o
    cases (s.rec_eq hx).2; cases c1.symm.trans c2; exact ⟨k, l, w _ (.inr (.inr (.inl rfl)))⟩
  | rcmF o =>
    obtain ⟨_, _, m, t, o', e⟩ := s; obtain ⟨k, l, x, c, hx, c1, _, w⟩ := out_words hP ow h nt t
    have := w _ (.inl o') e
    obtain ⟨_, _, s, c2⟩ := o; obtain ⟨_, _, s', c3⟩ := o'
    cases (s.rec_eq hx).2; cases (s'.rec_eq hx).2; cases c3.symm.trans c2; exact ⟨k, l, this⟩
  | memo r i =>
    obtain ⟨⟨_, _, t⟩, _, _, s, il⟩ := s; obtain ⟨k, l, x, c, hx, _, w, _⟩ := out_words hP ow h nt t
    obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, I⟩, _⟩ := shapes_K hP ow (pl_of h) nt _ _ _ s
    cases (s.rec_eq hx).2
    have e := congrArg Hd.memo I.hd
    rw [e] at il
    exact ⟨k, l, w _ (.inr (.inl (e ▸ mem_map_of_mem (by simpa using il))))⟩
  | rel t =>
    obtain ⟨k', rfl, ⟨k, l, j, v, r, f, an, e, s, V⟩ | ⟨l, v, _, x⟩ | ⟨_, k, l, j, v, y, s, hy, rl⟩⟩ := s
    · obtain ⟨y, _, _, _, _, _, hy, _, _, _, _, rl, _⟩ := ver_at (pl_of h) hP ow nt V
      obtain ⟨_, _, _, w, _⟩ := pack_words h s hy
      exact ⟨k, l, rl ▸ w⟩
    · obtain ⟨_, _, _, _, _, e⟩ := ent_any h x; exact ⟨k', l, e ▸ .head _⟩
    · obtain ⟨_, _, _, w, _⟩ := pack_words h s hy
      exact ⟨k, l, rl ▸ w⟩
  | pw t =>
    obtain ⟨k', rfl, k, l, v, r, f, an, e, ⟨_, x, s⟩, V⟩ := s
    obtain ⟨y, _, _, _, _, _, hy, _, _, _, _, _, _, _, _, _, _, yp⟩ := ver_at (pl_of h) hP ow nt V
    have E := ent_any h x
    rw [EntIs, if_pos s, hy] at E; obtain ⟨_, _, E⟩ := E
    exact ⟨k, l, E ▸ mem_append_right _ (mem_list.2 ⟨_, .tail _ (.tail _ (.head _)), mem_append_right _ (by rw [yp]; exact .head _)⟩)⟩
  | pk a =>
    obtain ⟨k, l, x | ⟨r, t, m, o, e⟩⟩ := s
    · obtain ⟨_, v, e, _⟩ := ent_any h x; cases v; exact ⟨k, l, e ▸ .head _⟩
    · have := find?_some (p := fun a => pkOf (KCo p) (env p) a == m.pk) e
      exact ⟨k, l, note_ent h o ▸ beq_iff_eq.1 this ▸ note_words.1⟩
theorem forms_of : Forms p :=
  have g := pl_of h
  { len := lens
    plan := fun r q pl s => let ⟨_, _, _, _, _, ord, S⟩ := shapes_K hP ow g nt r q pl s
      let ⟨_, a, b, c, d, e, f, g, h, _, _, I⟩ := S.born; ⟨a, b, c, d, e, f, g, h, ord, I⟩
    one := fun e m e' m' => by
      obtain ⟨k, x⟩ := getElem?_of_mem m; obtain ⟨k', x'⟩ := getElem?_of_mem m'
      have eq : k = k' → e = e' := fun q => Option.some.inj (x.symm.trans (q ▸ x'))
      split
      · exact fun q => eq (uniq g x x' rfl (by rw [q]; rfl))
      · exact fun q => eq (uniq g x x' rfl (by rw [q]; rfl))
      · exact fun q => eq (q.elim (fun q => uniq g x x' rfl (by rw [q]; rfl)) fun q => prove_once h x (q ▸ x'))
      · exact fun q => nomatch eq (uniq g x x' rfl (by rw [q]; rfl))
      · trivial
    once := fun _ _ _ => made_once g
    agg := fun _ _ _ _ _ => agg_at g
    ver := fun k v r f an e V => let ⟨y, x, c, nd, _, cl, a, b, d, z⟩ := ver_at g hP ow nt V
      ⟨y, _, _, c, nd, a, ⟨x, b, cl, rfl, rfl⟩, ⟨_, _, ⟨x, b, cl, rfl, rfl⟩, d⟩, z⟩
    pack := fun k j v y s hy => let ⟨_, a, l, _⟩ := pack_words h s hy; pack_from g a l hy
    kind := fun k e m x y => by obtain ⟨_, _, _, a⟩ := at_ex x; cases y.symm.trans a.mv; exact kind_at g a
    ent := fun k e x => by
      obtain ⟨u, _, _, a⟩ := at_ex x
      exact ent_gen h a fun b c d _ l => by cases a.last l; rw [owedD, owed_congr (u := u) b c d]; rfl
    free := fun y n => eq_nil_iff_forall_not_mem.2 fun m q => by
      obtain ⟨r, x, a, b, _⟩ := mem_madeBy.1 q
      rw [id_of hP pre_all a] at b
      exact n r _ _ ⟨x, a, (ite_some b).1, rfl, rfl⟩ (Option.some.inj (ite_some b).2).symm
    hostile := fun n ⟨r, s⟩ f => by
      obtain ⟨_, kb, _, _, _, _, _, B, mk, _⟩ := out_key hP ow h nt s
      have k := (Upto.hk g pre_all).1
      have : hostileKey (env p) p.w n = (acct p n.pk).isNone := by
        show (p.w.hkeys.contains n.pk || (acct p n.pk).any _) = _
        cases e : acct p n.pk with
        | none => simpa using B.hk.1.subset (B.hk.2 _ _ (B.ev.elim fun _ x => lens.1 ▸ (List.getElem?_eq_some_iff.1 x).1) pre_all _ mk e).1
        | some a => simpa [k.2.2] using fun m => nomatch e.symm.trans (k.2.1 _ m)
      exact ⟨this, this⟩
    vis := vis_K hP ow h nt }
theorem more_of : More p :=
  have g := pl_of h
  have bn : ∀ {k r x k' iq ck gr hks}, Born p k r → Bn p r x k' iq ck gr hks → k = k' :=
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ B => B.ev.elim fun _ y => uniq g x y rfl rfl
  { fund := by
      rintro r _ _ t a j ⟨x, hx, cl, rfl, rfl⟩ w s
      obtain ⟨k, iq, ck, gr, hks, B⟩ := birth hP ow g nt hx
      obtain ⟨ord, dg, _, C⟩ := B.cf cl
      have l : t < ord.length := by
        have := (List.getElem?_eq_some_iff.1 w).1; rwa [(C.get hP).1, length_map, (C.get hP).2.1] at this
      rcases C.at hP (getElem?_eq_getElem l) w with ⟨y, b, _, e, rfl⟩ | ⟨_, y, _, b, rfl⟩
      · obtain ⟨_, _, b2, _, i, c⟩ := B.ins.2 _ y b; exact ⟨i, e ▸ b2 ▸ c⟩
      · cases s
    opn := fun r i n e => by
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨k, iq, ck, gr, hks, B⟩ := birth hP ow g nt hx
      obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 ((B.note hx i).symm.trans e)
      obtain ⟨_, _, _, c⟩ := B.outs.2 i y b
      exact ⟨k, B.ev.elim fun _ x => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x⟩, c ▸ rfl⟩
    owed := fun k e x => let ⟨_, _, _, a⟩ := at_ex x; ent_gen h a fun _ _ _ _ => ⟨_, rfl, fun _ => owed_up g a.pre⟩
    time := fun k r k' b s => by
      obtain ⟨u, y, a, e⟩ : ∃ u y, Upto p k' u ∧ u.plan? r = some y := by
        rcases s with ⟨_, _, _, _, V⟩ | ⟨i, x⟩
        · obtain ⟨_, x, _, _, keep, _⟩ := ver_at g hP ow nt V
          obtain ⟨_, _, V⟩ := V; obtain ⟨u, _, _, a⟩ := at_ex V
          exact ⟨u, x, a.pre, keep _ _ (Nat.le_refl _) a.pre⟩
        · obtain ⟨u, _, _, a⟩ := at_ex x
          obtain ⟨j, l, _, _, _, _, z⟩ := join_before h x
          exact let ⟨y, e, _⟩ := joined g z a.pre l; ⟨u, y, a.pre, e⟩
      obtain ⟨x, hx, _⟩ := a.plan g e
      obtain ⟨_, _, _, _, _, B⟩ := birth hP ow g nt hx
      exact bn b B ▸ B.new _ u a (List.getElem?_eq_some_iff.1 (plan?_iff.1 e)).1
    born := fun k k' r ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, y⟩ => uniq g x y rfl rfl
    hk := fun k r n b s e => by
      obtain ⟨_, kb, _, _, _, _, _, B, mk, _⟩ := out_key hP ow h nt s
      exact bn b B ▸ (B.hk.2 _ _ (B.ev.elim fun _ x => lens.1 ▸ (List.getElem?_eq_some_iff.1 x).1) pre_all _ mk e).2.2 }
omit h nt in
theorem forms_K {mde} (g : p.good mde inPlain = true) : Forms p ∧ Shapes p ∧ More p := by
  simp only [Play.good, Bool.and_eq_true, Bool.not_eq_true'] at g
  exact ⟨forms_of hP ow g.2 g.1.1.2, shapes_K hP ow (pl_of g.2) g.1.1.2, more_of hP ow g.2 g.1.1.2⟩
end DevicePrivacy.LedgerRules.Criterion
#print axioms LedgerRules.Criterion.forms_K
