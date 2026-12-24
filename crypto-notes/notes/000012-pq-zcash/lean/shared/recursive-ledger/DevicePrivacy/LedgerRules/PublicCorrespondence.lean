import DevicePrivacy.LedgerRules.RunsInStep
import DevicePrivacy.LedgerRules.PrivacyStrangerPublic
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! What is public corresponds in two plays that are alike before the last answer. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv
theorem ed_map {α β} [DecidableEq α] [DecidableEq β] {f : α → β} (i : ∀ a b, f a = f b → a = b) :
    ∀ n (l : List α), l.length < n → (l.map f).eraseDups = l.eraseDups.map f ∧ l.eraseDups.eraseDups = l.eraseDups
  | _ + 1, [], _ => ⟨rfl, rfl⟩
  | n + 1, a :: l, h => by
    have ih := ed_map i n (l.filter fun b => !b == a) (by have := List.length_filter_le (fun b => !b == a) l; simp at h; omega)
    simp only [List.map_cons, List.eraseDups_cons, List.filter_map, ← ih.1]
    refine ⟨?_, by rw [List.filter_eq_self.2 fun b m => (List.mem_filter.1 (List.mem_eraseDups.1 m)).2, ih.2]⟩
    congr 4; funext b; by_cases e : b = a
    · simp [e]
    · exact congrArg (!·) ((beq_false_of_ne (mt (i _ _) e)).trans (beq_false_of_ne e).symm)
theorem PR.app {α β} {Q : α → β → Prop} {m m'} (k : PR Q (.list m) (.list m')) : ∀ {l l'}, PR Q (.list l) (.list l') → PR Q (.list (l ++ m)) (.list (l' ++ m'))
  | [], [], _ => k | _ :: _, _ :: _, .cons a b => .cons a (PR.app k b)
theorem PR.len {α β} {Q : α → β → Prop} {l l'} (h : PR Q (.list l) (.list l')) : l.length = l'.length := by
  obtain ⟨z, _, rfl, e⟩ := h.unlist; simp [dlist_inj e]
theorem PR.init {α β} {Q : α → β → Prop} {a b} : ∀ {l l'}, PR Q (.list (l ++ [a])) (.list (l' ++ [b])) → PR Q (.list l) (.list l')
  | [], [], _ => .nil | _ :: _, _ :: _, .cons x y => .cons x (PR.init y)
  | [], _ :: _, h | _ :: _, [], h => by simpa using h.len
theorem PR.get {α β} {Q : α → β → Prop} {l l' a b} (h : PR Q (.list l) (.list l')) (d : PR Q a b) (k : Nat) :
    PR Q ((l[k]?).getD a) ((l'[k]?).getD b) ∧ PR Q ((l.reverse[k]?).getD a) ((l'.reverse[k]?).getD b) := by
  obtain ⟨z, q, rfl, e⟩ := h.unlist
  simp only [dlist_inj e, ← List.map_reverse, List.getElem?_map]
  constructor
  · cases g : z[k]?; exact d; exact q _ (List.mem_of_getElem? g)
  · cases g : z.reverse[k]?; exact d; exact q _ (List.mem_reverse.1 (List.mem_of_getElem? g))
theorem words_dmap {α β} (f : α → β) : ∀ d, (dmap f d).words = d.words.map f := by
  intro d; induction d <;> simp_all [dmap, Doc.words]
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w v : World (KC P two R lt)} {w' v' : World (KC P two R lt')}
variable (accts roles) in
def Acs (m : Move (KC P two R lt)) (m' : Move (KC P two R lt')) : Prop := ∀ z ∈ m.input.words.zip m'.input.words,
  (acctOf (KC P two R lt) (symEnv accts roles lt) z.1).isNone = (acctOf (KC P two R lt') (symEnv accts roles lt') z.2).isNone
abbrev okW (y : PackRec (KC P two R lt)) : Bool := coinsOk (c := KC P two R lt) y.oks (List.map (·.1) y.pack.1)
variable (S w w') in
def EvR (e e' : Ev) : Prop := (∀ i l i' l', e = .offer i l → e' = .offer i' l' → ∃ y y', w.pack? i = some y ∧ w'.pack? i' = some y' ∧ okW y = okW y' ∧ OkR lt P (C2 S) y.oks y'.oks) ∧
  ∀ b p t vs fs ok b' p' t' vs' fs' ok', e = .block b p t vs fs false ok → e' = .block b' p' t' vs' fs' false ok' → ok = ok'
variable (roles S w w') in
structure Weak (A : Prop) : Prop where
  got : PR (C2 S) (dl dNote w.got) (dl dNote w'.got)
  hk : A → ∃ z : List (W2 S), w.hkeys = z.map W2.l ∧ w'.hkeys = z.map W2.r ∧ z.eraseDups = z
  evs : rigid roles w.ev = true → rigid roles w'.ev = true → w.ev.reverse.length = w'.ev.reverse.length ∧
    ∀ (k : Nat) e e', w.ev.reverse[k]? = some e → w'.ev.reverse[k]? = some e' → EvR S w w' e e'
theorem got_cases (m : Move (KC P two R lt)) : (∃ n t, mtag m = 5 ∧ gotOf m = [n] ∧ m.input = .tup 5 [t, dNote n]) ∨ mtag m ≠ 5 ∧ gotOf m = [] := by
  cases m with | deliver => exact .inl ⟨_, _, rfl, rfl, rfl⟩ | _ => exact .inr ⟨nofun, rfl⟩
variable (on : ∀ c, P.off c = false) (hv : P.vt = .empty)
include on hv
theorem Strong.verdict (h : Strong accts roles S w w') (c : rigid roles w.ev = true) {m m' d d' b p t vs fs b' p' t' vs' fs' ok'}
    (cs : Cs (symEnv accts roles lt) w v m (.block b p t vs fs false true) d) (cs' : Cs (symEnv accts roles lt') w' v' m' (.block b' p' t' vs' fs' false ok') d')
    (pi : PR (C2 S) m.input m'.input) : ok' = true := by
  obtain ⟨_, _, _, _, rfl, r, a⟩ := cs.verdict rfl; obtain ⟨_, _, _, _, rfl, r', a'⟩ := cs'.verdict rfl
  have .cons _ (.cons p0 (.cons (.set p1) (.cons p2 _))) := pi
  cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
  obtain ⟨_, q, tr⟩ := h.tw.steps hv p2 h.tw.kf h.tw.b.good r
  cases r'.symm.trans q
  exact let ⟨_, _, a⟩ := a.1 rfl; a'.2 (h.acc on c p1 tr a)
theorem Weak.next {A A' m m'} (k : Weak roles S w w' A) (h : Strong accts roles S w w') (x : Nx (symEnv accts roles lt) w v m) (x' : Nx (symEnv accts roles lt') w' v' m')
    (le : Le w v) (le' : Le w' v') (pi : PR (C2 S) m.input m'.input) (a : A' → A ∧ Acs accts roles m m') : Weak roles S v v' A' := by
  refine ⟨?_, fun q => ?_, fun c c' => ?_⟩
  · rw [x.got, x'.got]; unfold dl; erw [List.map_append, List.map_append]; refine PR.app ?_ k.got
    rcases got_cases m with ⟨_, _, t, e, i⟩ | ⟨t, e⟩ <;> rcases got_cases m' with ⟨_, _, t', e', i'⟩ | ⟨t', e'⟩ <;> rw [e, e']
    · erw [i, i'] at pi; have .cons _ (.cons _ p) := pi; exact p
    · exact absurd (pi.mtag.symm.trans t) t'
    · exact absurd (pi.mtag.trans t') t
    · exact .nil
  · obtain ⟨z, e, e', i⟩ := k.hk (a q).1
    have ml := fun l => ed_map (oh_l h.tw.u lt).inj _ l (Nat.lt_succ_self _); have mr := fun l => ed_map (oh_r h.tw.u h.tw.o).inj _ l (Nat.lt_succ_self _)
    obtain ⟨y, f, f'⟩ : ∃ y : List (W2 S), keysOf (symEnv accts roles lt) m = y.map W2.l ∧ keysOf (symEnv accts roles lt') m' = y.map W2.r := by
      have ac := (a q).2; have u := pi.up h.tw.u
      unfold keysOf
      by_cases g : mtag m = 0
      · erw [ite_eq_left g, ite_eq_left (pi.mtag.symm.trans g)]
        unfold Acs at ac; erw [← u.2] at ac ⊢; generalize dmap (up S) m.input = D at u ac ⊢; erw [← u.1] at ac ⊢
        simp only [words_dmap, List.filter_map, List.zip_map'] at ac ⊢
        exact ⟨_, rfl, congrArg _ (List.filter_congr fun y q => (ac _ (List.mem_map_of_mem q)).symm)⟩
      · exact ⟨[], ite_eq_right g, ite_eq_right fun q => g (pi.mtag.trans q)⟩
    refine ⟨(z ++ y).eraseDups, ?_, ?_, (ml _).2⟩
    · rw [← (ml _).1, List.map_append, ← f, ← e]; exact x.hkeys.elim id fun g => by rw [g.1, g.2, List.append_nil, e, (ml _).1, i]
    · rw [← (mr _).1, List.map_append, ← f', ← e']; exact x'.hkeys.elim id fun g => by rw [g.1, g.2, List.append_nil, e', (mr _).1, i]
  · obtain ⟨e, d, ev, -, cs⟩ := x.cs; obtain ⟨e', d', ev', -, cs'⟩ := x'.cs
    erw [ev] at c; erw [ev'] at c'
    replace c := (Bool.and_eq_true_iff.1 c).2; replace c' := (Bool.and_eq_true_iff.1 c').2
    refine snoc2 (ev ▸ List.reverse_cons) (ev' ▸ List.reverse_cons) (k.evs c c').1 (fun i a b p q => ((k.evs c c').2 i a b p q).imp_left
      fun g _ _ _ _ s t => let ⟨y, y', g1, g2, g3⟩ := g _ _ _ _ s t; ⟨y, y', pack?_iff.2 (pre_get le.packs (pack?_iff.1 g1)),
        pack?_iff.2 (pre_get le'.packs (pack?_iff.1 g2)), g3⟩) ⟨fun _ _ _ _ s t => ?_, ?_⟩
    · obtain ⟨y, _, _, rfl, rfl, p, -, o, -⟩ := cs.off (.inr ⟨_, _, s⟩); obtain ⟨y', _, _, rfl, rfl, p', -, o', -⟩ := cs'.off (.inr ⟨_, _, t⟩)
      cases s; cases t
      have .cons _ (.cons (.cons p1 _) _) := pi
      refine ⟨y, y', pack?_iff.2 (p ▸ List.getElem?_concat_length), pack?_iff.2 (p' ▸ List.getElem?_concat_length), Bool.eq_iff_iff.2 ⟨?_, ?_⟩, fun hd z od m r => ?_⟩
      rotate_right
      · rw [o] at m; rw [o']; obtain ⟨m1, m2⟩ := mem_oksIn.1 m; refine mem_oksIn.2 ⟨h.a.kc c hd z od m1 r, ?_⟩
        obtain ⟨e, me, ee⟩ := List.mem_map.1 m2; obtain ⟨i, me⟩ := List.mem_iff_getElem?.1 me; obtain ⟨e', me', re⟩ := (pr_pack.1 p1).get me
        exact List.mem_map.2 ⟨e', List.mem_of_getElem? me', (h.tw.u _ _ _ _ re.hd.m r).1 ee⟩
      all_goals (unfold okW; rw [o, o']; erw [coins_in, coins_in])
      · obtain ⟨_, a, b⟩ := lift_pack h.tw.u p1; rw [a, b]; exact h.coins c
      · obtain ⟨_, a, b⟩ := lift_pack h.tw.u.flip p1.c2flip; rw [a, b]; exact h.symm.coins c'
    · rintro _ _ _ _ _ ok _ _ _ _ _ ok' rfl rfl
      exact Bool.eq_iff_iff.2 ⟨fun q => h.verdict on hv c (q ▸ cs) cs' pi, fun q => h.symm.verdict on hv c' (q ▸ cs') cs pi.c2flip⟩
theorem both (u : BiU S) (o : OrdPair lt lt' (C2 S)) (t : StrictTotal lt) (t' : StrictTotal lt') : ∀ n {ms ms'} {w : World (KC P two R lt)} {w' : World (KC P two R lt')},
    ms.length = n → run (symEnv accts roles lt) (World.start _) ms = some w → run (symEnv accts roles lt') (World.start _) ms' = some w' →
    noDisk w.ev.reverse = true → noDisk w'.ev.reverse = true → PR (C2 S) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) →
    PR (C2 S) (.list (w.view.tail.map (·.wire lt))) (.list (w'.view.tail.map (·.wire lt'))) →
    Weak roles S w w' (∀ y ∈ ms.zip ms', Acs accts roles y.1 y.2) ∧ (w.view.length = n ∧ w'.view.length = n) ∧
    (∃ x x', Strong accts roles S x x' ∧ Le x w ∧ Le x' w' ∧ x.ev = w.ev.tail) ∧
    (PR (C2 S) (.list (w.view.map (·.wire lt))) (.list (w'.view.map (·.wire lt'))) → Strong accts roles S w w') := by
  intro n
  induction n <;> intro ms ms' w w' l r r' nd nd' pi pv <;> have ln := pi.len <;> rw [List.length_map, List.length_map] at ln <;>
    have tw := tw_of (sane (hv ▸ rfl) r nd) (sane (hv ▸ rfl) r' nd') u o
  · cases List.length_eq_zero_iff.1 (ln.symm.trans l); cases List.length_eq_zero_iff.1 l
    have a := one r; have a' := one r'
    cases r; cases r'
    have s : Strong accts roles S (World.start (KC P two R lt)) (World.start (KC P two R lt')) := by
      refine ⟨tw .nil, rfl, rfl, fun _ _ _ x y => ?_, ⟨t, a, nofun, nofun, fun _ _ _ _ => nofun⟩, ⟨t', a', nofun, nofun, fun _ _ _ _ => nofun⟩⟩
      cases List.mem_singleton.1 (List.mem_of_getElem? x); cases List.mem_singleton.1 (List.mem_of_getElem? y)
      refine ⟨rfl, rfl, ?_, .nil, rfl⟩
      have := pr_st (P := P) (two := two) (R := R) (S := S) (arch (ops2 lt) P (hGap P two R) []).st
      have e1 : _ = mapSt W2.l (mapWin W2.l) _ := congrArg Arch.st (arch_nat (P := P) (oh_l u lt) two R [])
      have e2 : _ = mapSt W2.r (mapWin W2.r) _ := congrArg Arch.st (arch_nat (P := P) (oh_r u o) two R [])
      erw [← e1, ← e2] at this
      exact this
    exact ⟨⟨.nil, fun _ => ⟨[], rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, fun _ _ _ q => nomatch List.mem_of_getElem? q⟩⟩, ⟨rfl, rfl⟩, ⟨_, _, s, .refl _, .refl _, rfl⟩, fun _ => s⟩
  rename_i n ih
  have sn : ∀ {α : Type} {l : List α}, l.length = n + 1 → ∃ (a : List α) (b : α), l = a ++ [b] ∧ a.length = n := fun {_ l} e => by
    rcases l.eq_nil_or_concat with rfl | ⟨a, b, rfl⟩
    · cases e
    · exact ⟨a, b, by simp, by simpa using e⟩
  obtain ⟨ms', m', rfl, l2⟩ := sn (ln.symm.trans l); obtain ⟨ms, m, rfl, l1⟩ := sn l
  rw [List.map_append, List.map_append] at pi
  obtain ⟨x, r0, s⟩ := run_split r; obtain ⟨x', r0', s'⟩ := run_split r'
  obtain ⟨_, s, e⟩ := run_cons s; cases e; obtain ⟨_, s', e⟩ := run_cons s'; cases e
  have le := (step_ok (run_inv r0) s).le; have le' := (step_ok (run_inv r0') s').le
  have nx := step_nx (run_inv r0) s; have nx' := step_nx (run_inv r0') s'
  obtain ⟨e, d, ev, vw, cs⟩ := nx.cs; obtain ⟨e', d', ev', vw', cs'⟩ := nx'.cs
  have sub : ∀ {a b : List Ev}, a <:+ b → noDisk b.reverse = true → noDisk a.reverse = true := fun q k =>
    List.all_eq_true.2 fun y m => List.all_eq_true.1 k y (List.mem_reverse.2 (q.subset (List.mem_reverse.1 m)))
  erw [vw, vw'] at pv
  obtain ⟨wk, ⟨l0, l0'⟩, -, st⟩ := ih l1 r0 r0' (sub le.ev nd) (sub le'.ev nd') pi.init (by
    change PR _ (.list (x.view.map _)) (.list (x'.view.map _)) at pv
    generalize x.view = a at pv; generalize x'.view = b at pv
    cases a <;> cases b <;> cases pv <;> first | assumption | exact .nil)
  replace st := st pv
  refine ⟨wk.next on hv st nx nx' le le' pi.last fun q => ?_, ⟨(congrArg List.length vw).trans (congrArg (· + 1) l0), (congrArg List.length vw').trans (congrArg (· + 1) l0')⟩,
    ⟨x, x', st, le, le', (congrArg List.tail ev).symm⟩, fun q => ?_⟩
  · rw [List.zip_append (l1.trans l2.symm)] at q; exact ⟨fun y m => q y (List.mem_append_left _ m), q (m, m') (List.mem_append_right _ (.head _))⟩
  · have tw := tw q
    erw [vw, vw'] at q
    have .cons pd _ := q
    exact st.next cs cs' pi.last pd on tw (one r) (one r') (nx.t.trans ((congrArg (· + 1) st.t).trans nx'.t.symm)) ev ev' le le'
/-- For runs without a stolen disk in which strangers and helpers read public packs only (needed for the last two fields). -/
theorem pub_K (p q : KP P two R accts roles) (np : noDisk p.x = true) (nq : noDisk q.x = true) (cp : rigid roles p.w.ev = true) (cq : rigid roles q.w.ev = true)
    (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) : Pub p q (C2 (Z (p.seen 1) (q.seen 1))) ∧ PubOrd p q (C2 (Z (p.seen 1) (q.seen 1))) := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 e
  have .cons pi pv := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z (p.seen 1) (q.seen 1) = S at u o pi pv ⊢
  rw [List.append_nil, List.append_nil] at pi; rw [List.drop_one, List.drop_one] at pv
  obtain ⟨wk, ⟨l, l'⟩, ⟨x, x', st, le, le', ev⟩, -⟩ := both on hv u o p.ord q.ord _ rfl p.ok q.ok np nq pi pv
  have evs := (wk.evs cp cq).2
  have tl : ∀ {α : Type} {l : List α} {k : Nat}, k + 1 < l.length → l.reverse[k]? = l.tail.reverse[k]? := fun {_ l k} h => by
    cases l; cases h; rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]; rfl
  have old : ∀ {an n n'}, (an = 0 ∨ ∃ j, j + 1 < p.ms.length ∧ ∃ par ep vs fs hon, p.x[j]? = some (.block an par ep vs fs hon true)) →
      p.w.nodes[an]? = some n → q.w.nodes[an]? = some n' → NdR S n n' := fun {an n n'} h a a' => by
    have lt : an < x.nodes.length := by
      rcases h with rfl | ⟨j, h, _, _, _, _, _, b⟩
      · exact st.a.one.blk.1
      · rw [Play.x, tl (by rw [(one p.ok).len.1, l]; exact h), ← ev] at b
        exact st.a.one.blk.2 _ _ _ _ _ _ (List.mem_reverse.1 (List.mem_of_getElem? b))
    have b := List.getElem?_eq_getElem lt; have b' := List.getElem?_eq_getElem (st.len ▸ lt)
    cases a.symm.trans (pre_get le.nodes b); cases a'.symm.trans (pre_get le'.nodes b')
    exact st.nodes _ _ _ b b'
  refine ⟨?_, o, fun _ _ e => (m_inj on e).1, fun an n n' h a a' => ?_, fun k _ _ y _ _ y' s t a a' => ?_⟩
  rotate_left
  · obtain ⟨-, -, -, s, -⟩ := old (h.imp_right fun ⟨j, l, r⟩ => ⟨j, by omega, r⟩) a a'
    obtain ⟨ch, e1, e2⟩ : ∃ ch : List (Blk (W2 S)), n.chain = ch.map (mapBlk W2.l) ∧ n'.chain = ch.map (mapBlk W2.r) :=
      (pr_dl.1 s).ind (M := fun a b => ∃ ch : List (Blk (W2 S)), a = ch.map (mapBlk W2.l) ∧ b = ch.map (mapBlk W2.r)) ⟨[], rfl, rfl⟩
        fun _ _ _ _ r _ ⟨ch, i, j⟩ => let ⟨y, i', j'⟩ := lift_blk u r; ⟨y :: ch, by rw [i, i']; rfl, by rw [j, j']; rfl⟩
    unfold arOf; erw [e1, e2, arch_nat (oh_l u p.lt), arch_nat (oh_r u o)]
    refine ⟨by simp [mapAr], fun j b b' s t => ?_⟩
    simp only [mapAr, List.getElem?_map] at s t
    obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 s; obtain ⟨_, g', rfl⟩ := Option.map_eq_some_iff.1 t; cases g.symm.trans g'
    rw [show (mapAn W2.l z).word (symOps p.lt) P = _ from (ancOf_hom (oh_l u p.lt).hom P ..).symm,
      show (mapAn W2.r z).word (symOps q.lt) P = _ from (ancOf_hom (oh_r u o).hom P ..).symm]
    exact Subtype.property (p := fun p : Term × Term => C2 S p.1 p.2) _
  · obtain ⟨_, _, b, b', k⟩ := (evs k _ _ s t).1 _ _ _ _ rfl rfl
    cases a.symm.trans b; cases a'.symm.trans b'; exact k.2
  refine ⟨by simpa using pi.len, fun k => ?_, fun k h => ?_, fun an n n' h a a' => ?_, fun i => ?_, fun h i a b s t => ?_,
    fun k _ _ y _ _ y' s t a a' => ?_, fun k _ _ _ _ _ _ _ _ _ _ _ _ s t => (evs k _ _ s t).2 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl⟩
  · simp only [inp, List.getD_eq_getElem?_getD]; exact (pi.get .nil k).1
  · have := (pv.get .nil k).2
    have wr : ∀ (l : Term → Term → Bool) (d : Option (Doc Term)), (d.map (·.wire l)).getD .nil = (d.getD .nil).wire l := fun _ d => by cases d <;> rfl
    simp only [← List.map_reverse, List.getElem?_map, wr] at this
    simp only [ent, List.getD_eq_getElem?_getD]; rw [tl (l := p.w.view) (l ▸ h), tl (l := q.w.view) (l' ▸ h)]; exact this
  · obtain ⟨r, -, s, -⟩ := old h a a'
    obtain ⟨y, e1, e2⟩ := lift_st u s
    refine ⟨r, ?_⟩
    unfold anchor; erw [e1, e2]; simp only [mapSt, List.head?_map]
    cases y.ancs.head? with | none => exact .num 0 | some z => exact z.2.2
  · have := (wk.got.get (.n 0) i).1
    erw [List.getElem?_map, List.getElem?_map] at this; exact this
  · obtain ⟨z, e1, e2, -⟩ := wk.hk fun y m z k => by
      obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m; have m := List.getElem?_zip_eq_some.1 m
      exact h j _ _ (by simp only [inp, List.getD_eq_getElem?_getD, List.getElem?_map, m.1, m.2]; exact k)
    rw [e1, List.getElem?_map] at s; rw [e2, List.getElem?_map] at t
    cases g : z[i]? <;> rw [g] at s t <;> cases s; cases t; exact Subtype.property (p := fun p : Term × Term => C2 S p.1 p.2) _
  · obtain ⟨_, _, b, b', k⟩ := (evs k _ _ s t).1 _ _ _ _ rfl rfl
    cases a.symm.trans b; cases a'.symm.trans b'; exact k.1
end DevicePrivacy.LedgerRules.Criterion
#print axioms LedgerRules.Criterion.pub_K
