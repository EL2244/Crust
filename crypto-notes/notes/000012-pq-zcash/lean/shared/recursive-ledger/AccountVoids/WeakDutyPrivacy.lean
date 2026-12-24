import AccountVoids.LiteralPrivacy
import AccountVoids.StepMonotone
/-! Literal voids: the privacy clauses pass from D to D' on honest runs without a served ask, under weaker duties. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LiteralVoids.VoidPrivacy
open LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.VoidMachine LedgerRules.ChainCircuits List
variable {P : Par} {D' D : Design} {a : List Acct} {C : List Role} {s : Acct} {ok : Ords} {mde : Mode} {B Q : List Ev → Bool} {L : Leak}
def noAbs : Ev → Bool | .absorb .. => false | _ => true
theorem not_serve {c : Core Term} {E} {w : World c} {m e} (t : TwoOrders.Tells E w m e.req) (h : noAbs e = true) (a b d) : m ≠ .serve a b d := by
  rintro rfl; cases e <;> first | (cases h; done) | cases t
variable (P D' D a C s ok mde B Q) in
structure Fit : Prop where
  lit : Lit P s D' D
  jo : ∀ o, (D Term o).joint = false
  cl : ∀ x, B x = true → PaymentKeys.calm x = true ∧ PaymentKeys.noHk x = true
  push : ∀ l, StrictTotal l → ∃ m, StrictTotal m ∧ (∀ x y, m (f P s x) (f P s y) = l x y) ∧ (ok l → ok m)
  pull : ∀ l m, (∀ x y, m (f P s x) (f P s y) = l x y) → ok m → ok l
  id : ∀ x, B x = true → Q x = true → x.all (idE s) = true
  jo' : ∀ o, (D' Term o).joint = false
  ns : ∀ x, Q x = true → x.all noAbs = true
  q : ∀ x, Q x = true → x.all aggE = true ∧ opens s x = true
  vd : ∀ (u : Play D a C) (x : List Ev) v b t op l k y, ok u.lt → B x.reverse = true → Q x.reverse = true → u.w.ev = .agg v b t op l k :: y → .agg v b t op l true :: y <:+ x → Nil u → u.good .any (fun _ => true) = true → k = true
  fl : ∀ q u : Play D a C, ok q.lt → ok u.lt → q.good mde B = true → Q q.x = true → u.act = q.act → Nil q → Nil u → Q u.x = true
variable (F : Fit P D' D a C s ok mde B Q)
include F
theorem nil_gen {D : Design} (jo : ∀ o, (D Term o).joint = false) {p : Play D a C} (h : p.good mde B = true) : Nil p := by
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
    | _ => exact TwoOrders.input_nil (jo _) s t ((TwoOrders.req_calm e).1.trans (all_eq_true.1 (F.cl _ b).1 e me)) nofun
  exact fun m z => this p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (by simp) (by simp [Play.x]) m (mem_reverse.2 z)
theorem nil_of {p : Play D a C} (h : p.good mde B = true) : Nil p := nil_gen F F.jo h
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
      have := i.step w _ mk; rw [e m (s1 (.head _)), step_mono2 le (not_serve t (all_eq_true.1 (F.ns _ g.2) x me)) h (by rw [b]; exact all_eq_true.1 (F.q _ g.2).1 x me)] at this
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
  have np := nil_gen F F.jo' (UnseenMerges.good_and.1 g).1
  obtain ⟨fr, tp, nm, g⟩ := good_fair g; obtain ⟨gb, gq⟩ := Bool.and_eq_true_iff.1 g; obtain ⟨ag, op⟩ := F.q _ gq; obtain ⟨e0, y0, q0⟩ := opens_ev op
  have kz : ∀ (ms : List (Move (D' Term (symOps p.lt)))) {w y}, run (symEnv a C p.lt) (World.start _) ms.reverse = some w → w.ev = y ++ [.reveal (.pk s)] →
      kap P s (mw w).K = Term.known (mw w).K := fun ms w y z e => funext fun x => Bool.eq_iff_iff.2 ⟨fun h => (Bool.or_eq_true_iff.1 h).elim id fun h => by
    obtain ⟨V, v, _⟩ := first_view ms z e
    have m : .adv 0 ∈ w.K := TwoOrders.view_K ms z (.w (.adv 0)) (by rw [v, key F]; simp) (.head _)
    simp only [i.K, map_map, Function.comp_def, finv_f, map_id', Bool.and_eq_true, beq_iff_eq] at h
    rw [i.K, ← h.1]; exact known_dn m h.2, le _ _⟩
  replace kz := fun ms {w y} z e => step_agree (E := symEnv a C lt) (w := mw w) (kz ms (y := y) z e)
  have : ∀ ms w, run (symEnv a C p.lt) (World.start _) (reverse ms) = some w → w.ev <:+ p.w.ev → fair .any w = true → ms ⊆ p.ms → run (symEnv a C lt) (World.start _) (ms.map mv).reverse = some (mw w) ∧ PI (symEnv a C p.lt) s w := fun ms => by
    induction ms with
    | nil => intro w h _ _ _; cases h; exact ⟨congrArg some i.start.symm, _, inv_start, nofun⟩
    | cons m ms ih =>
      intro v h sf fv sb; rw [TwoOrders.run_snoc] at h; obtain ⟨w, z, h⟩ := bind_some h; obtain ⟨e, _, b, _, te⟩ := TwoOrders.step_said h
      have fw := TwoOrders.fair_le (step_ok (run_inv z) h).le fv
      obtain ⟨z', pi⟩ := ih w z ((b ▸ suffix_cons .. : w.ev <:+ v.ev).trans sf) fw fun _ y => sb (.tail _ y)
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
        obtain ⟨e', _, b', _, t'⟩ := TwoOrders.step_said s1; obtain ⟨e2, _, b2, _, t2⟩ := TwoOrders.step_said h'; rw [i.ev, i.ev] at b2
        rw [s1]; refine (step_mono2 le (not_serve t2 (all_eq_true.1 (F.ns _ gq) e2 (mem_reverse.2 (sf.subset (b2 ▸ .head _))))) s1 ?_).symm.trans h'
        rw [b']; cases e' <;> try rfl
        have kd := t'.kind; cases n <;> cases kd
        have m2 := all_eq_true.1 ag e2 (mem_reverse.2 (sf.subset (b2 ▸ .head _)))
        have := Eq.trans t' (Eq.symm t2); cases e2 <;> cases this; cases (show _ = true from m2)
        have nl : ∀ n ∈ ms.map mv, n.input = .nil := forall_mem_map.2 fun m u => by rw [i.inp, np m (sb (.tail _ u))]; rfl
        refine F.vd ⟨lt, t, _, v', (TwoOrders.run_snoc _ _).trans (Option.bind_eq_some_iff.2 ⟨_, z', s1⟩)⟩ p.w.ev _ _ _ _ _ _ _ k gb gq b' (by rw [i.ev, ← b2]; exact sf)
          (fun n u => (mem_cons.1 (mem_reverse.1 u)).elim (fun e => by rw [e]; rfl) (nl n)) ?_
        rw [named_eq, Bool.and_eq_true] at nm
        simp only [Play.good, named_eq, nm.1, (agg_fair s1).trans ((i.fair ..).trans fw), taped, b', i.ev, any_cons, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨any_eq_false.2 fun x u => any_eq_false.1 tp x (sf.subset (b ▸ .tail _ u)), all_eq_true.2 fun n u => (mem_cons.1 (mem_reverse.1 u)).elim (fun e => by rw [e]; rfl) fun u => by rw [nl n u]; exact Bool.or_true _⟩
  have r0 := p.ok; rw [← reverse_reverse p.ms] at r0
  obtain ⟨z, pi⟩ := this p.ms.reverse p.w r0 (suffix_refl _) (fairAny fr) (by simp)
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
    have o := F.fl v t k' t0 g'.1 g'.2 t1 (nil_of F g'.1) ((nil_of F g.1).of t4); obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, o⟩ ((nil_of F g.1).of ‹_›)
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
    have o := F.fl v t k' t0 g'.1 g'.2 t1 (nil_of F g'.1) ((nil_of F g.1).of t4); obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, o⟩ ((nil_of F g.1).of ‹_›)
    exact ⟨t', F.pull _ _ d.lt t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ UnseenMerges.good_and.2 ⟨t2, o⟩, by rw [← y.x, ← d.x]; exact t3, (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t4,
      (dmap2 finv_f _).symm.trans (congrArg _ ((d.seen 0 []).symm.trans t5))⟩
  · have im : ∀ d, FrO ok mde (fun x => B x && Q x) L p p d → dmap (f P s) (dmap (finv P s) (φ (dmap (f P s) d))) = φ (dmap (f P s) d) := fun d m => by
      obtain ⟨t, t0, t1, t2, _, t4, t5⟩ := f1 _ (fr d m); obtain ⟨t', d⟩ := up F t ⟨(good_fair t2).2.2.2, F.fl v t k' t0 g'.1 g'.2 t1 (nil_of F g'.1) ((nil_of F g.1).of t4)⟩ ((nil_of F g.1).of t4)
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
end LedgerRules.LiteralVoids.VoidPrivacy
