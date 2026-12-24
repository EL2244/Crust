import AccountVoids.LiteralStepImage
import AccountVoids.Voids
/-! Literal voids: the privacy clauses pass from D to D' on honest runs. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LiteralVoids
open LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.VoidMachine LedgerRules.ChainCircuits List
variable {P : Par} {D' D : Design} {a : List Acct} {C : List Role} {s : Acct} {ok : Ords} {mde : Mode} {B Q : List Ev → Bool} {L : Leak}
theorem Img.pair {p : Play D' a C} {k lt t mv mw f} (i : Img s _ (D Term (symOps lt)) (symEnv a C p.lt) (kn (symEnv a C lt) k) f mv mw) (l : ∀ x y, lt (f x) (f y) = p.lt x y) (z) :
    Pair f p (⟨lt, t, p.ms.map mv, mw p.w, z⟩ : Play D a C) := by
  have x : (mw p.w).ev.reverse = p.x := congrArg reverse (i.ev _)
  refine ⟨l, x, Prod.ext (congrArg (map Ev.req) x) (map_map.trans (map_congr_left fun m _ => i.disk m)), map_map.trans ((map_congr_left fun m _ => i.inp m).trans map_map.symm), i.view _, fun mde B => ?_⟩
  simp only [Play.good, Play.named, Play.x, taped, i.fair, i.ev, all_map]
  congr 4; funext m; have := i.named m; dsimp only [Function.comp]; generalize mv m = n at this; cases m <;> cases n <;> exact this
def Nil (p : Play D a C) : Prop := ∀ m ∈ p.ms, m.input = .nil
theorem Nil.of {p r : Play D a C} (n : Nil p) {k} (h : OEq p.lt r.lt (p.seen k) (r.seen k)) : Nil r := fun m z => by
  have .cons i _ := oeq_pr h
  obtain ⟨y, s, e, e'⟩ := i.unlist; rw [append_nil] at e e'
  obtain ⟨d, w, e2⟩ := mem_map.1 (dlist_inj e' ▸ mem_map_of_mem (l := r.ms) z)
  have := s d w; rw [(forall_mem_map (l := p.ms) (P := (· = (Doc.nil : Doc Term)))).2 n d.1 (e ▸ mem_map_of_mem w), e2] at this; generalize m.input = j at this; cases this; rfl
theorem named_eq (p : Play D a C) : p.named = ((a.all fun x => a.all fun b => a.contains (x.1, b.2)) && p.ms.all fun m => TwoOrders.kindM m != 0 ||
    m.input.words.all fun x => (acctOf (D Term (symOps p.lt)) (symEnv a C p.lt) x).isNone) := by
  unfold Play.named; congr 2; funext m; cases m <;> rfl
theorem wl {x : Term} : ∀ {l : List (Doc Term)}, x ∈ (Doc.list l).words ↔ ∃ d ∈ l, x ∈ d.words
  | [] => by simp [Doc.list, Doc.words] | _ :: _ => by simp [Doc.list, Doc.words, wl]
/-- the party of s is asked nothing -/
def idE (s : Acct) : Ev → Bool
  | .plan _ p .. | .pressX p | .reveal (.seed p) => p != s.1 | .ask _ b .. | .credit b .. | .reveal (.pak b) | .reveal (.host b) => b.1 != s.1 | _ => true
def PI {c : Core Term} (E : Env Term) (s : Acct) (w : World c) : Prop := ∃ G, Inv E w G ∧ ∀ b ∈ G.B, b.x.p ≠ s.1
section
variable {c c' : Core Term} {E : Env Term} {w v : World c}
theorem PI.pl (h : PI E s w) (r x) (e : w.plan? r = some x) : x.p ≠ s.1 := let ⟨_, i, k⟩ := h; let ⟨b, m, _, o⟩ := i.plan r x e; o.same.1 ▸ k b m
theorem plan_p {p d t q tp x} (h : step E w (.plan p d t q tp) = some v) (e : v.plan? w.plans.length = some x) : x.p = p := by
  obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
  dsimp only at h; split at h
  · cases h; simp [World.plan?, World.emit] at e
  · split at h <;> cases h
    · simp [World.plan?, World.emit] at e
    · rw [(TwoOrders.fold_name ..).choose_spec] at e; simp [World.plan?, World.emit] at e; rw [← e]
theorem PI.step {m} (h : PI E s w) (k : @TermBytesModel.MOk ⟨Term.lt, s, {}⟩ _ w m) (z : step E w m = some v) : PI E s v := by
  obtain ⟨G, i, b⟩ := h; refine ⟨_, (step_ok i z).inv, ?_⟩
  cases m with
  | plan => exact forall_mem_append.2 ⟨b, forall_mem_map.2 fun x e => plan_p z (Option.mem_toList.1 e) ▸ k⟩
  | _ => exact b
theorem mok {E'} {u : World c'} {n e} (h : PI E s w) (t : TwoOrders.Tells E' u n e.req) (i : idE s e = true) {m : Move c} (q : (∃ z : c = c', HEq n m) ∨ m = cv n) : @TermBytesModel.MOk ⟨Term.lt, s, {}⟩ _ w m := by
  have k := t.kind
  rcases q with ⟨rfl, q⟩ | rfl <;> (try obtain rfl := eq_of_heq q) <;> cases n <;> first | trivial | exact h.pl _ | (cases e <;> first | (obtain ⟨_, t⟩ := t; cases t; exact bne_iff_ne.1 i) | (cases t; exact bne_iff_ne.1 i) | (cases t; rename_i x; cases x <;> first | trivial | exact bne_iff_ne.1 i) | cases t | (obtain ⟨_, t⟩ := t; cases t))
end
variable (P D' D a C s ok mde B Q) in
structure Fit : Prop where
  lit : Lit P s D' D
  jo : ∀ o, (D Term o).joint = false
  cl : ∀ x, B x = true → PaymentKeys.calm x = true ∧ PaymentKeys.noHk x = true
  push : ∀ l, StrictTotal l → ∃ m, StrictTotal m ∧ (∀ x y, m (f P s x) (f P s y) = l x y) ∧ (ok l → ok m)
  pull : ∀ l m, (∀ x y, m (f P s x) (f P s y) = l x y) → ok m → ok l
  id : ∀ x, B x = true → Q x = true → x.all (idE s) = true
  serv : ∀ p : Play D a C, Serv (symEnv a C p.lt) p.w
  q : ∀ x, Q x = true → x.all aggE = true ∧ opens s x = true
  vd : ∀ (u : Play D a C) (x : List Ev) v b t op l k y, ok u.lt → B x.reverse = true → Q x.reverse = true → u.w.ev = .agg v b t op l k :: y → .agg v b t op l true :: y <:+ x → fair .any u.w = true → k = true
  fl : ∀ q u : Play D a C, ok q.lt → ok u.lt → q.good mde B = true → Q q.x = true → u.act = q.act → Q u.x = true
variable (F : Fit P D' D a C s ok mde B Q)
include F
theorem nil_of {p : Play D a C} (h : p.good mde B = true) : Nil p := by
  obtain ⟨_, _, nm, b⟩ := good_fair h; rw [named_eq] at nm
  have : ∀ (ms : List (Move (D Term (symOps p.lt)))) {w}, run (symEnv a C p.lt) (World.start _) ms.reverse = some w → ms ⊆ p.ms → w.ev ⊆ p.x → ∀ m ∈ ms, m.input = .nil := fun ms => by
    induction ms with | nil => exact fun _ _ _ => nofun | cons m ms i => ?_
    intro w r s1 s2; rw [TwoOrders.run_snoc] at r; obtain ⟨z, r, s⟩ := bind_some r; obtain ⟨e, _, ev, _, t⟩ := TwoOrders.step_said s
    have me : e ∈ p.x := s2 (ev ▸ .head _)
    refine forall_mem_cons.2 ⟨?_, i r (fun _ y => s1 (.tail _ y)) fun _ y => s2 (ev ▸ .tail _ y)⟩
    cases m with
    | plan _ _ _ q =>
      have k := TwoOrders.plan_keys s ev; have z := all_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 nm).2 _ (s1 (.head _)))
      refine congrArg Doc.list (filterMap_eq_nil_iff.2 fun y m => ?_); cases y with | acct => rfl | word y => ?_
      have := (k _ m).2 (all_eq_true.1 (F.cl _ b).2 e me); rw [TwoOrders.pkey, Option.isNone_iff_eq_none.1 (z y (wl.2 ⟨.w y, mem_filterMap.2 ⟨_, m, rfl⟩, .head _⟩))] at this; cases this
    | _ => exact TwoOrders.input_nil (F.jo _) s t ((TwoOrders.req_calm e).1.trans (all_eq_true.1 (F.cl _ b).1 e me)) nofun
  exact fun m z => this p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (by simp) (by simp [Play.x]) m (mem_reverse.2 z)
theorem key (lt) : pkOf (D' Term (symOps lt)) (symEnv a C lt) s = .adv 0 := (F.lit.pk ..).trans ((if_pos rfl).trans (if_pos rfl))
omit F in
theorem le (K x) (h : Term.known K x = true) : kap P s K x = true := Bool.or_eq_true_iff.2 (.inl h)
theorem up (u : Play D a C) (g : B u.x = true ∧ Q u.x = true) (n : Nil u) : ∃ p : Play D' a C, Pair (f P s) p u := by
  obtain ⟨mv, mw, i⟩ := img F.lit a C (fun x y => u.lt (f P s x) (f P s y)) u.lt fun _ _ => rfl
  have e : ∀ m ∈ u.ms, mv (cv m) = m := fun m h => have k := cv_nil (n m h); (i.cv _ k.1).trans (k.2.2.trans k.2.1)
  have : ∀ ns w', run (symEnv a C u.lt) (World.start _) (reverse ns) = some w' → ns ⊆ u.ms → w'.ev ⊆ u.x →
      ∃ w, run (symEnv a C _) (World.start _) (ns.map cv).reverse = some w ∧ mw w = w' ∧ PI (symEnv a C _) s w := fun ns => by
    induction ns with
    | nil => intro w h _ _; cases h; exact ⟨_, rfl, i.start, _, inv_start, nofun⟩
    | cons m ms ih =>
      intro v h s1 s2; rw [TwoOrders.run_snoc] at h; obtain ⟨w, z, h⟩ := bind_some h; obtain ⟨x, _, b, _, t⟩ := TwoOrders.step_said h
      obtain ⟨w, r, rfl, pi⟩ := ih w z (fun _ y => s1 (.tail _ y)) fun _ y => s2 (b ▸ .tail _ y)
      have me := s2 (b ▸ .head _ : x ∈ v.ev); have mk := mok pi t (all_eq_true.1 (F.id _ g.1 g.2) x me) (.inr rfl)
      have := i.step w _ mk; rw [e m (s1 (.head _)), step_mono le (F.serv ⟨_, u.ord, _, _, z⟩) h (by rw [b]; exact all_eq_true.1 (F.q _ g.2).1 x me)] at this
      obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 this.symm
      exact ⟨v, by rw [map_cons, TwoOrders.run_snoc, r]; exact y, rfl, pi.step mk y⟩
  obtain ⟨w, r, q, -⟩ := this u.ms.reverse u.w (by rw [reverse_reverse]; exact u.ok) (by simp) (by simp [Play.x])
  rw [← map_reverse, reverse_reverse] at r
  have e' : (u.ms.map cv).map mv = u.ms := map_map.trans ((map_congr_left e).trans (map_id' _))
  have := Img.pair (p := ⟨_, pull_ord_f u.ord, _, _, r⟩) (t := u.ord) i (fun _ _ => rfl) (e'.symm ▸ q ▸ u.ok)
  simp only [e', q] at this; exact ⟨_, this⟩
/-- from D' to D, with the next move -/
theorem down (p : Play (D') a C) (k : ok p.lt) (g : p.good mde (fun x => B x && Q x) = true) : ∃ u : Play D a C, Pair (f P s) p u ∧ ok u.lt ∧ ∀ m : Move _, ∃ n : Move _, n.input = dmap (f P s) m.input ∧
    n.formed (symEnv a C u.lt) u.w = m.formed (symEnv a C p.lt) p.w ∧ (step (symEnv a C u.lt) u.w n).isSome = (step (symEnv a C p.lt) p.w m).isSome := by
  obtain ⟨lt, t, l, k'⟩ := F.push _ p.ord; replace k := k' k
  obtain ⟨mv, mw, i⟩ := img F.lit a C p.lt lt l
  obtain ⟨fr, -, -, g⟩ := good_fair g; obtain ⟨gb, gq⟩ := Bool.and_eq_true_iff.1 g; obtain ⟨ag, op⟩ := F.q _ gq; obtain ⟨e0, y0, q0⟩ := opens_ev op
  have kz : ∀ (ms : List (Move (D' Term (symOps p.lt)))) {w y}, run (symEnv a C p.lt) (World.start _) ms.reverse = some w → w.ev = y ++ [.reveal (.pk s)] →
      kap P s (mw w).K = Term.known (mw w).K := fun ms w y z e => funext fun x => Bool.eq_iff_iff.2 ⟨fun h => (Bool.or_eq_true_iff.1 h).elim id fun h => by
    obtain ⟨V, v, _⟩ := first_view ms z e
    have m : .adv 0 ∈ w.K := TwoOrders.view_K ms z (.w (.adv 0)) (by rw [v, key F]; simp) (.head _)
    simp only [i.K, map_map, Function.comp_def, finv_f, map_id', Bool.and_eq_true, beq_iff_eq] at h
    rw [i.K, ← h.1]; exact known_dn m h.2, le _ _⟩
  replace kz := fun ms {w y} z e => step_agree (E := symEnv a C lt) (w := mw w) (kz ms (y := y) z e)
  have : ∀ ms w, run (symEnv a C p.lt) (World.start _) (reverse ms) = some w → w.ev <:+ p.w.ev → fair .any w = true → run (symEnv a C lt) (World.start _) (ms.map mv).reverse = some (mw w) ∧ PI (symEnv a C p.lt) s w := fun ms => by
    induction ms with
    | nil => intro w h _ _; cases h; exact ⟨congrArg some i.start.symm, _, inv_start, nofun⟩
    | cons m ms ih =>
      intro v h sf fv; rw [TwoOrders.run_snoc] at h; obtain ⟨w, z, h⟩ := bind_some h; obtain ⟨e, _, b, _, te⟩ := TwoOrders.step_said h
      have fw := TwoOrders.fair_le (step_ok (run_inv z) h).le fv
      obtain ⟨z', pi⟩ := ih w z ((b ▸ suffix_cons .. : w.ev <:+ v.ev).trans sf) fw
      have mk := mok pi te (all_eq_true.1 (F.id _ gb gq) e (mem_reverse.2 (sf.subset (b ▸ .head _)))) (.inl ⟨rfl, .rfl⟩)
      refine ⟨?_, pi.step mk h⟩
      have h' := (i.step w m mk).trans (congrArg _ h); rw [map_cons, TwoOrders.run_snoc, z']; show step _ _ _ = _
      obtain ⟨y, ey⟩ : ∃ y, v.ev = y ++ [.reveal (.pk s)] := (suffix_concat_iff.1 (q0 ▸ sf)).elim (fun n => nomatch b.symm.trans n) fun ⟨y, n, _⟩ => ⟨y, n⟩
      generalize mv m = n at h'
      cases y with
      | nil => cases first_mv h' ((i.ev v).trans ey); exact h'
      | cons _ y =>
        have s1 := (kz _ z (cons.inj (b.symm.trans ey)).2 n).1; erw [h'] at s1
        obtain ⟨v', s1⟩ := Option.isSome_iff_exists.1 s1.symm
        rw [s1]; refine (step_mono le (F.serv ⟨_, t, _, _, z'⟩) s1 ?_).symm.trans h'
        obtain ⟨e', _, b', _, t'⟩ := TwoOrders.step_said s1; obtain ⟨e2, _, b2, _, t2⟩ := TwoOrders.step_said h'
        rw [b']; cases e' <;> try rfl
        have kd := t'.kind; cases n <;> cases kd
        rw [i.ev, i.ev] at b2; have m2 := all_eq_true.1 ag e2 (mem_reverse.2 (sf.subset (b2 ▸ .head _)))
        have := Eq.trans t' (Eq.symm t2); cases e2 <;> cases this; cases (show _ = true from m2)
        exact F.vd ⟨lt, t, _, v', (TwoOrders.run_snoc _ _).trans (Option.bind_eq_some_iff.2 ⟨_, z', s1⟩)⟩ p.w.ev _ _ _ _ _ _ _ k gb gq b' (by rw [i.ev, ← b2]; exact sf)
          ((agg_fair s1).trans ((i.fair ..).trans fw))
  have r0 := p.ok; rw [← reverse_reverse p.ms] at r0
  obtain ⟨z, pi⟩ := this p.ms.reverse p.w r0 (suffix_refl _) (fairAny fr)
  have kk := kz _ r0 q0; rw [← map_reverse, reverse_reverse] at z
  exact ⟨_, Img.pair (t := t) i l z, k, fun m => ⟨mv m, i.inp m, (kk _).2.symm.trans (i.nxt _ _ pi.pl).2, (kk _).1.symm.trans (i.nxt _ _ pi.pl).1⟩⟩
variable {p q : Play D' a C} {u v : Play D a C}
theorem oeq_tr (x : Pair (f P s) p u) (y : Pair (f P s) q v) (o : Q u.x = true) (o' : Q v.x = true) {k} (k1 : k ≤ 1) (m m') :
    OEq p.lt q.lt (p.seen k m) (q.seen k m') ↔ OEq u.lt v.lt (u.seen k (m.map (dmap (f P s)))) (v.seen k (m'.map (dmap (f P s)))) := by
  obtain ⟨l, e⟩ := seen_z (x.x ▸ (F.q _ o).2) k1 m; obtain ⟨l', e'⟩ := seen_z (y.x ▸ (F.q _ o').2) k1 m'
  rw [key F] at e e'; rw [x.seen, y.seen]; exact oeq (fun h => z_last h e e') x.lt y.lt
omit F in
theorem wfs {d d' : Doc Term} (h : (d.words ++ d'.words).all Term.wf = true) : ((dmap (f P s) d).words ++ (dmap (f P s) d').words).all Term.wf = true := by
  rw [dmap_w, dmap_w, ← map_append, all_map]; exact all_eq_true.2 fun x m => wf_f (all_eq_true.1 h x m)
/-- TRANSFER, for every class and leak -/
theorem priv_v (h : PrivAtO D ok mde B L a C) : PrivAtO (D') ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l
  obtain ⟨u, x, k, m⟩ := down F p k g; obtain ⟨v, y, k', m'⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l
  obtain ⟨A, Bc⟩ := h u v k k' g.1 g'.1 l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨t, t0, t1, t2, t3, t4⟩ := A ((oeq_tr F x y g.2 g'.2 (Nat.le_refl _) [] []).1 e)
    have o := F.fl v t k' t0 g'.1 g'.2 t1; obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, o⟩ ((nil_of F g.1).of ‹_›)
    exact ⟨t', F.pull _ _ d.lt t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ UnseenMerges.good_and.2 ⟨t2, o⟩, by rw [← x.x, ← d.x]; exact t3, (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t4⟩
  · obtain ⟨n0, a0, b0, c0⟩ := m m0; obtain ⟨n1, a1, b1, c1⟩ := m' m1
    rw [← c0, ← c1]; exact Bc n0 n1 (a0 ▸ a1 ▸ wfs wf) (b0.trans f0) (b1.trans f1) (a0 ▸ a1 ▸ (oeq_tr F x y g.2 g'.2 (Nat.zero_le _) [_] [_]).1 e)
theorem count_v (h : CountAtO D ok mde B L a C) : CountAtO (D') ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l e
  obtain ⟨u, x, k, -⟩ := down F p k g; obtain ⟨v, y, k', -⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l
  obtain ⟨φ, f1, f2⟩ := h u v k k' g.1 g'.1 l ((oeq_tr F x y g.2 g'.2 (Nat.le_refl _) [] []).1 e)
  have fr : ∀ d, FrO ok mde (fun x => B x && Q x) L p p d → FrO ok mde B L u u (dmap (f P s) d) := fun _ ⟨t, t0, t1, t2, t3, t4, t5⟩ => by
    obtain ⟨t', d, t0, -⟩ := down F t t0 t2; rw [← d.good, UnseenMerges.good_and] at t2
    exact ⟨t', t0, d.act.trans (t1.trans x.act.symm), t2.1, by rw [x.x, d.x]; exact t3, (oeq_tr F x d g.2 t2.2 (Nat.zero_le _) [] []).1 t4, t5 ▸ d.seen 0 []⟩
  refine ⟨fun d => dmap (finv P s) (φ (dmap (f P s) d)), fun d m => ?_, fun d d' m m' z => ?_⟩
  · obtain ⟨t, t0, t1, t2, t3, t4, t5⟩ := f1 _ (fr d m)
    have o := F.fl v t k' t0 g'.1 g'.2 t1; obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, o⟩ ((nil_of F g.1).of ‹_›)
    exact ⟨t', F.pull _ _ d.lt t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ UnseenMerges.good_and.2 ⟨t2, o⟩, by rw [← y.x, ← d.x]; exact t3, (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t4,
      (dmap2 finv_f _).symm.trans (congrArg _ ((d.seen 0 []).symm.trans t5))⟩
  · have im : ∀ d, FrO ok mde (fun x => B x && Q x) L p p d → dmap (f P s) (dmap (finv P s) (φ (dmap (f P s) d))) = φ (dmap (f P s) d) := fun d m => by
      obtain ⟨t, t0, t1, t2, _, t4, t5⟩ := f1 _ (fr d m); obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, F.fl v t k' t0 g'.1 g'.2 t1⟩ ((nil_of F g.1).of t4)
      rw [← t5, show t.seen 0 = _ from d.seen 0 [], dmap2 finv_f]
    have := congrArg (dmap (f P s)) z; rw [im d m, im d' m'] at this
    rw [← dmap2 (finv_f (P := P) (s := s)) d, f2 _ _ (fr d m) (fr d' m') this, dmap2 finv_f]
theorem whole_v (h : WholeAtO D ok mde B L a C) : WholeAtO (D') ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l n i i'
  obtain ⟨u, x, k, -⟩ := down F p k g; obtain ⟨v, y, k', -⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l
  have nl : ∀ {p : Play (D') a C} {u : Play D a C}, Pair (f P s) p u → (∀ m ∈ p.ms, m.input = .nil) → u.ms.length = p.ms.length ∧ ∀ m ∈ u.ms, m.input = .nil := fun x i =>
    ⟨by simpa using congrArg length x.inp, fun m h => by
      have := x.inp ▸ mem_map_of_mem (f := Move.input) h; rw [map_map] at this; obtain ⟨n, b, e⟩ := mem_map.1 this; rw [← e, Function.comp, i n b]; rfl⟩
  obtain ⟨t, t0, t1, t2, t3⟩ := h u v k k' g.1 g'.1 l ((nl x i).1.trans (n.trans (nl y i').1.symm)) (nl x i).2 (nl y i').2
  have o := t2 ▸ g'.2; obtain ⟨t', d⟩ := up F t ⟨t2 ▸ (good_fair g'.1).2.2.2, o⟩ ((nil_of F g.1).of ‹_›)
  exact ⟨t', F.pull _ _ d.lt t0, d.act.symm.trans (t1.trans y.act), d.x.symm.trans (t2.trans y.x), (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t3⟩
end LedgerRules.LiteralVoids
