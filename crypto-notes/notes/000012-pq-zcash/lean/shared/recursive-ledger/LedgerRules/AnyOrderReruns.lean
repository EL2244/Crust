import LedgerRules.TxidLocalClause
/-! Loc, Wire and reruns under any order, for designV and the node designN. -/
set_option linter.unusedVariables false
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort List
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {D : Design} {mde : Mode} {B : List Ev → Bool} {Rd : Doc Term → Term → Prop}
/-- the class has no stolen disk; offers only with pending lifts off; Rd covers the rows written, or nothing hostile is played -/
structure Fit (P : Par) (B : List Ev → Bool) (Rd : Doc Term → Term → Prop) : Prop where
  nd : ∀ x, B x = true → noDisk x = true
  off : ∀ x, B x = true → P.pend = false ∨ noOffer x = true
  rd : (∀ x, B x = true → PaymentKeys.calm x = true) ∨ ∀ d x, RdK P d x → Rd d x
theorem Fit.calm (h : ∀ x, B x = true → PaymentKeys.calm x = true) : Fit P B Rd := ⟨fun x b => calm_disk (h x b), fun x b => .inr (all_eq_true.2 fun e m => by
  have := all_eq_true.1 (h x b) e m; split; cases this; rfl), .inl h⟩
theorem Fit.act (nd : ∀ x, B x = true → noDisk x = true) (hp : P.pend = false) : Fit P B (RdK P) := ⟨nd, fun _ _ => .inl hp, .inr fun _ _ => id⟩
def subs : Doc Term → List (Doc Term) | .cons a b => .cons a b :: (subs a ++ subs b) | _ => []
theorem DSub.subs {a b d} (h : DSub (.cons a b) d) : .cons a b ∈ subs d := by
  induction h with | rfl => exact .head _ | l _ _ i => exact .tail _ (mem_append_left _ i) | r _ _ i => exact .tail _ (mem_append_right _ i)
open Classical in
/-- RdK has at most one word for each row-shaped part of what the coalition wrote, and 0 -/
theorem rd_size (a b) : ∃ l : List Term, l.length ≤ 1 + (subs a).countP (fun e => decide (∃ r, e = dRow r)) ∧ ∀ x, RdK P (.cons a b) x → x ∈ l := by
  refine ⟨.num 0 :: ((subs a).filter fun e => decide (∃ r, e = dRow r)).map fun e => if h : ∃ r, e = dRow r then rowNf o0 P h.choose else .num 0,
    by simp [countP_eq_length_filter, Nat.add_comm], fun x ⟨_, _, ls, w, r, e, s, m, k⟩ => ?_⟩
  cases e; subst k
  have h : ∃ r', dRow r = dRow r' := ⟨r, rfl⟩
  have : DSub (dRow r) a := DSub.trans (by exact .r _ (.r _ (.l _ (.r _ (.r _ (.r _ (.r _ (.r _ (.r _ (.l _ (DSub.rfl.list (mem_map_of_mem m)))))))))))) s
  exact .tail _ (mem_map.2 ⟨dRow r, mem_filter.2 ⟨this.subs, decide_eq_true h⟩, by rw [dite_eq_left h, ← (Laws.row _ _).1 h.choose_spec]⟩)
/-- Loc without fairness: the class alone -/
def LocS (D : Design) (accts : List Acct) (roles : List Role) (B : List Ev → Bool) (Rd : Doc Term → Term → Prop) : Prop := ∀ (p : Play D accts roles) (lt : Term → Term → Bool), B p.x = true → StrictTotal lt →
  (∀ a b, (a ∈ (p.seen 1).words ∨ Rd (p.seen 1) a) → (b ∈ (p.seen 1).words ∨ Rd (p.seen 1) b) → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ (∀ mde, fair mde q.w = fair mde p.w) ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
theorem LocS.loc [Keys D] (h : LocS D accts roles B Rd) (mde) : Loc D accts roles mde B Rd := fun p lt g t ag =>
  let ⟨q, a, b, x, f, r⟩ := h p lt (Bool.and_eq_true_iff.1 g).2 t ag
  ⟨q, a, b, x, (good_eq x (f mde) (by simpa using dlist_inj (Doc.cons.inj r.1).1)).trans g, r⟩
instance : Keys (designV P two R em) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
instance {cap} : Keys (designN P two R em cap) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem loc_of (d : Dials P two) {C : List Ev → Bool} {J : (Term → Term → Bool) → Doc Term → Prop} (f : Fit P B Rd)
    (s1 : ∀ p : Play D accts roles, C p.x = true → ∃ u : KP P two R accts roles, GP (J u.lt) u p ∧ ∀ v : KP P two R accts roles, v.x = u.x → v.ms.map Move.input = u.ms.map Move.input →
      (∀ a ∈ (p.seen 1).words, ∀ b ∈ (p.seen 1).words, v.lt a b = u.lt a b) → (∀ i ∈ u.ms.map Move.input, J u.lt i ↔ J v.lt i) ∧ ∃ q : Play D accts roles, GP (J v.lt) v q) :
    LocS D accts roles (fun x => B x && C x) Rd := fun p lt g t ag => by
  obtain ⟨b, c⟩ := Bool.and_eq_true_iff.1 g
  obtain ⟨u, a, k⟩ := s1 p c; rw [a.lt] at ag
  obtain ⟨v, rfl, v1, v2, v3, v4, v5⟩ := a.rerun (Q := fun x => x ∈ (p.seen 1).words ∨ Rd (p.seen 1) x) d.ok d.vt d.lag (f.nd _ b) t ag (fun _ => .inl)
    (f.rd.imp (· _ b) fun h x r => .inr (h _ x r)) (f.off _ b)
  have ag' := fun a x b y => ag a b (.inl x) (.inl y)
  obtain ⟨j, q, e⟩ := k v v2 v3 ag'
  obtain ⟨n, w⟩ := a.back e v2 v3 j v5
  have x := e.ev.1.trans (v2.trans a.ev.1.symm)
  exact ⟨q, e.lt, e.ev.2.1.trans (v1.trans a.ev.2.1.symm), x, fun mde => by rw [e.ev.2.2, v4, a.ev.2.2], seen_eq n (w _ q.ord) (by rw [e.lt, a.lt]; exact ag'), w⟩
variable {u : KP P two R accts roles}
theorem srt_iff {lt t b st} : RefuseUnsorted.Srt lt P em (.tup 3 [t, dBlk b, st]) ↔ RefuseUnsorted.srt lt P em b = true :=
  ⟨fun h => h.elim (fun h => absurd rfl (h _).1) fun h => h.elim (fun ⟨_, _, _, e, h⟩ => RefuseUnsorted.blk_inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).2).1 ▸ h) (fun ⟨_, _, e, _⟩ => by cases e),
    fun h => .inr (.inl ⟨_, _, _, rfl, h⟩)⟩
theorem dor_if {lt k st} (h : RefuseUnsorted.Srt lt P em (.tup 4 [dPack k, st])) : RefuseUnsorted.dor lt P em k = true :=
  h.elim (fun h => absurd rfl (h _).2) fun h => h.elim (fun ⟨_, _, _, e, _⟩ => by cases e) fun ⟨_, _, e, h⟩ => (Laws.pack ..).1 (Doc.cons.inj (Doc.cons.inj e).2).1 ▸ h
theorem gp_V {p : RefuseUnsorted.SP P two R em accts roles} (a : RefuseUnsorted.Pair u p) : GP (fun i => ¬ RefuseUnsorted.Srt u.lt P em i) u p := ⟨a.lt, a.ev, a.len,
  fun k x y b c => (a.inp k x y b c).imp (fun h => ⟨h.1, not_not.2 h.2⟩) fun ⟨_, _, _, h, e, f⟩ => ⟨by rw [e, srt_iff, RefuseUnsorted.srt_junk h]; exact nofun, _, _, _, e, f⟩,
  fun k x y b c => (a.ent k x y b c).imp (fun h => ⟨h.1, not_not.2 h.2⟩) fun ⟨_, _, _, h, e, f⟩ => ⟨by rw [e, srt_iff, RefuseUnsorted.srt_junk h]; exact nofun, _, _, _, e, f⟩⟩
theorem GP.nil {J} {p : Play D accts roles} (a : GP J u p) : (∀ m ∈ u.ms, m.input = .nil) ↔ ∀ m ∈ p.ms, m.input = .nil := by
  have ti : ∀ {l x y}, TI l P x y → (x = .nil ↔ y = .nil) := fun h => by cases h <;> first | rfl | exact ⟨nofun, nofun⟩
  have k : ∀ (k : Nat) x y, u.ms[k]? = some x → p.ms[k]? = some y → (x.input = .nil ↔ y.input = .nil) := fun k x y b c =>
    (a.inp k x y b c).elim (ti ·.1) fun ⟨_, _, _, _, e, f⟩ => by rw [e, f]; exact ⟨nofun, nofun⟩
  refine ⟨fun h m i => ?_, fun h m i => ?_⟩ <;> obtain ⟨j, l, rfl⟩ := getElem_of_mem i
  · exact (k j _ _ (getElem?_eq_getElem (a.len.1 ▸ l)) (getElem?_eq_getElem l)).1 (h _ (getElem_mem _))
  · exact (k j _ _ (getElem?_eq_getElem l) (getElem?_eq_getElem (a.len.1.symm ▸ l))).2 (h _ (getElem_mem _))
theorem GP.named [Keys D] {J} {p : Play D accts roles} (a : GP J u p) (e : acctOf (D Term symOps) (symEnv accts roles) = acctOf (design P two R Term symOps) (symEnv accts roles)) : p.named = u.named := by
  rw [named_iff, named_iff, e]; generalize (fun x => Option.isNone _) = f; congr 1
  rw [← Function.id_comp (nmI f), ← all_map, ← all_map]; congr 1
  refine ext_getElem (by simp [a.len.1]) fun k h h' => ?_
  simp only [length_map] at h h'; simp only [getElem_map]
  rcases a.inp k _ _ (getElem?_eq_getElem h') (getElem?_eq_getElem h) with ⟨t, _⟩ | ⟨_, _, _, _, x, y⟩
  · generalize u.ms[k].input = x, p.ms[k].input = y at t; cases t <;> rfl
  · rw [x, y]; rfl
theorem dor_ag {l l' k} (t : StrictTotal l) (t' : StrictTotal l') (h : ∀ x ∈ (pS l P k).words, ∀ y ∈ (pS l P k).words, l' x y = l x y) (z : RefuseUnsorted.dor l P em k = true) : RefuseUnsorted.dor l' P em k = true :=
  (RefuseUnsorted.dor_iff t').2 (((RefuseUnsorted.dor_iff t).1 z).imp_left fun s => by
    have e : kS (symOps l') P = kS (symOps l) P := by krfl
    have := TwoOrders.Srt.congr (Q := (· ∈ (pS l P k).words)) (lt' := l') (fun a b x y => h a x b y) (dq_dl.1 (show DQ (· ∈ (pS l P k).words) (pS l P k) from fun _ => id)) s
    show TwoOrders.Srt l' (kS (symOps l') P) k; rw [e]; exact this)
theorem rises_ag {l l'} : ∀ {x : List Term}, (∀ a ∈ x, ∀ b ∈ x, l' a b = l a b) → rises (symOps l') x = rises (symOps l) x
  | [], _ | [_], _ => rfl
  | a :: b :: x, h => by
    rw [rises, rises, rises_ag fun a m b n => h a (.tail _ m) b (.tail _ n)]; exact congrArg (· && _) (h a (.head _) b (.tail _ (.head _)))
theorem srt_ag {l l' b} (h : ∀ x ∈ (bS l P b).words, ∀ y ∈ (bS l P b).words, l' x y = l x y) : RefuseUnsorted.srt l' P em b = RefuseUnsorted.srt l P em b := by
  have i : Pack.ids (symOps l') P = Pack.ids (symOps l) P := by krfl
  have m : ∀ k ∈ b, ∀ x ∈ Pack.ids (symOps l) P k, x ∈ (bS l P b).words := fun k a x c0 => by
    obtain ⟨y, c, rfl⟩ := mem_map.1 c0
    exact dq_w.1 (dq_cons.1 (dq_dl.1 (dq_dl.1 (show DQ (· ∈ (bS l P b).words) (bS l P b) from fun _ => id) k a) y c)).1
  have n : ∀ x ∈ b.filterMap (·.ids (symOps l) P |>.head?), x ∈ (bS l P b).words := fun x c => let ⟨k, a, e⟩ := mem_filterMap.1 c; m k a x (mem_of_mem_head? e)
  simp only [RefuseUnsorted.srt, Blk.pass, Blk.sorted, i]
  rw [rises_ag fun x a y c => h x (n x a) y (n y c)]; congr 3
  exact Bool.eq_iff_iff.2 (by simp only [all_eq_true]; exact forall₂_congr fun k a => by rw [rises_ag fun x c y e => h x (m k a x c) y (m k a y e)])
theorem dk_of {x} (h : chain roles (cook em B) x = true) : cook em B x = true ∧ NearestNode.dk em roles x = true := by
  simp only [NearestNode.dk, Bool.and_eq_true] at h ⊢; exact ⟨h.1, h.2, h.1.2⟩
variable (d : Dials P two) (em R mde accts roles)
include d
theorem loc_V (f : Fit P B Rd) : LocS (designV P two R em) accts roles (cook em B) Rd :=
  loc_of (R := R) (C := RefuseUnsorted.uncut em) (J := fun l i => ¬ RefuseUnsorted.Srt l P em i) d f fun p c => by
  have s := RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag accts roles; obtain ⟨u, a⟩ := s.1 p c
  refine ⟨u, gp_V a, fun v x n g => ?_⟩
  have key : ∀ i ∈ u.ms.map Move.input, (RefuseUnsorted.Srt u.lt P em i ↔ RefuseUnsorted.Srt v.lt P em i) ∧ RefuseUnsorted.okF v.lt P em i := fun i m => by
    obtain ⟨k, m⟩ := mem_iff_getElem?.1 m; obtain ⟨z, y, t⟩ := a.ins.get m
    have w := seen_in (mem_of_getElem? y)
    have sb : ∀ {t b st}, z = .tup 3 [t, bS u.lt P b, st] → RefuseUnsorted.srt v.lt P em b = RefuseUnsorted.srt u.lt P em b := fun e => by
      subst e; have s := fun x m => w ((DSub.r _ (.r _ (.l _ .rfl))).words (a := x) m); exact srt_ag fun x a y b => g x (s x a) y (s y b)
    rcases t with ⟨t, r⟩ | ⟨_, b, _, h, rfl, e⟩
    · have : RefuseUnsorted.Srt v.lt P em i := by
        cases t with
        | same h => exact .inl h
        | forge => exact srt_iff.2 ((sb rfl).trans (srt_iff.1 r))
        | offer =>
          have s := fun x m => w ((DSub.r _ (.l _ .rfl)).words (a := x) m)
          exact .inr (.inr ⟨_, _, rfl, dor_ag u.ord v.ord (fun x a y b => g x (s x a) y (s y b)) (dor_if r)⟩)
      exact ⟨iff_of_true r this, fun _ _ _ e => .inl (srt_iff.1 (e ▸ this)), fun _ _ e => dor_if (e ▸ this)⟩
    · have h' := (sb e).trans h
      exact ⟨by rw [srt_iff, srt_iff, RefuseUnsorted.srt_junk h, RefuseUnsorted.srt_junk h'], fun _ _ _ e => .inr ⟨b, h', (RefuseUnsorted.blk_inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).2).1).symm⟩, fun _ _ e => by cases e⟩
  obtain ⟨q, e⟩ := s.2 v (x ▸ a.ev.1 ▸ c) fun m h => (key _ (n ▸ mem_map_of_mem h)).2
  exact ⟨fun i m => not_congr (key i m).1, q, gp_V e⟩
theorem loc_N (f : Fit P B Rd) : LocS (designN P two R em none) accts roles (chain roles (cook em B)) Rd := fun p lt g t ag => by
  have s := NearestNode.sim (R := R) (em := em) d.ok d.vt d.lag accts roles; obtain ⟨g, c⟩ := dk_of g; obtain ⟨u, a⟩ := s.1 p c
  rw [a.seen, a.lt] at ag
  obtain ⟨v, v0, v1, v2, v3, v4, v5⟩ := loc_V em R accts roles d f u lt (a.ev.1 ▸ g) t ag
  obtain ⟨q, e⟩ := s.2 v (v2 ▸ a.ev.1 ▸ c)
  exact ⟨q, e.lt.trans v0, e.ev.2.1.trans (v1.trans a.ev.2.1.symm), e.ev.1.trans (v2.trans a.ev.1.symm), fun mde => by rw [e.ev.2.2, v3, a.ev.2.2],
    by rw [e.seen, a.seen, v4], by rw [e.view, a.view]; exact v5⟩
omit d in
/-- honest runs: a run with the same requests has the same events, and the class if it is named; runs with nil inputs rerun under every strict total order, with the same requests and nil inputs -/
def AnyOrd (D : Design) (mde : Mode) (B : List Ev → Bool) (accts : List Acct) (roles : List Role) : Prop := ∀ p : Play D accts roles, p.good mde B = true →
  (∀ r : Play D accts roles, r.act = p.act → r.x = p.x ∧ (r.named = true → r.good mde B = true)) ∧
  ((∀ m ∈ p.ms, m.input = .nil) → ∀ lt, StrictTotal lt → ∃ r : Play D accts roles, r.lt = lt ∧ r.act = p.act ∧ ∀ m ∈ r.ms, m.input = .nil)
theorem any_V {g} (t : Twins P two R g mde B) : AnyOrd (designV P two R em) mde (cook em B) accts roles := fun p g => by
  have s := RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag accts roles
  obtain ⟨g, c⟩ := good_and.1 g; obtain ⟨u, a⟩ := s.1 p c; rw [a.good] at g
  refine ⟨fun r e => ?_, fun i lt o => ?_⟩
  · have c' := (RefuseUnsorted.one_act e).trans c; obtain ⟨v, b⟩ := s.1 r c'
    obtain ⟨x, y, _⟩ := t.eq _ _ u v g (b.ev.2.1.symm.trans (e.trans a.ev.2.1))
    exact ⟨b.ev.1.trans (x.trans a.ev.1.symm), fun n => good_and.2 ⟨b.good ▸ y ((gp_V b).named rfl ▸ n), c'⟩⟩
  · obtain ⟨v, rfl, e, n⟩ := t.ex _ _ u g lt o; obtain ⟨x, y, _⟩ := t.eq _ _ u v g e
    have z : ∀ m ∈ v.ms, m.input = .nil := fun m h => let ⟨y, k, q⟩ := mem_map.1 (n ▸ mem_map_of_mem (f := Move.input) h); q ▸ (gp_V a).nil.2 i y k
    obtain ⟨q, b⟩ := s.2 v (x ▸ a.ev.1 ▸ c) fun m h => by rw [z m h]; exact ⟨nofun, nofun⟩
    exact ⟨q, b.lt, b.ev.2.1.trans (e.trans a.ev.2.1.symm), (gp_V b).nil.1 z⟩
theorem any_N {g} (t : Twins P two R g mde B) : AnyOrd (designN P two R em none) mde (chain roles (cook em B)) accts roles := node_eq em roles B ▸ fun p g => by
  have s := NearestNode.sim (R := R) (em := em) d.ok d.vt d.lag accts roles
  have nl : ∀ {u p}, NearestNode.Pair (P := P) (two := two) (R := R) (em := em) (accts := accts) (roles := roles) u p → ((∀ m ∈ u.ms, m.input = .nil) ↔ ∀ m ∈ p.ms, m.input = .nil) := fun a => by
    rw [← forall_mem_map (f := Move.input) (P := (· = .nil)), ← forall_mem_map (f := Move.input) (P := (· = .nil)), a.inp]
  obtain ⟨g, c⟩ := good_and.1 g; obtain ⟨u, a⟩ := s.1 p c; rw [a.good] at g; have h := any_V em R accts roles mde d t u g
  refine ⟨fun r e => ?_, fun i lt o => ?_⟩
  · have c' := (NearestNode.one_act e).trans c; obtain ⟨v, b⟩ := s.1 r c'
    obtain ⟨x, y⟩ := h.1 v (b.ev.2.1.symm.trans (e.trans a.ev.2.1))
    exact ⟨b.ev.1.trans (x.trans a.ev.1.symm), fun n => good_and.2 ⟨b.good ▸ y (by rw [named_iff] at n ⊢; rw [← b.inp]; exact n), c'⟩⟩
  · obtain ⟨v, rfl, e, z⟩ := h.2 ((nl a).2 i) lt o
    obtain ⟨q, b⟩ := s.2 v ((h.1 v e).1 ▸ a.ev.1 ▸ c)
    exact ⟨q, b.lt, b.ev.2.1.trans (e.trans a.ev.2.1.symm), (nl b).1 z⟩
/-- honest classes (inPas, inPend, inPool and their subclasses, by Twins.sub): no word beside those shown -/
theorem loc_calm {g} (t : Twins P two R g mde B) : Loc (designV P two R em) accts roles mde (cook em B) (fun _ _ => False) ∧
    Loc (designN P two R em none) accts roles mde (chain roles (cook em B)) fun _ _ => False :=
  have f : Fit P B _ := .calm fun x b => (t.cls x b).1; ⟨(loc_V em R accts roles d f).loc mde, (loc_N em R accts roles d f).loc mde⟩
omit d
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P two)
theorem wire_S : Wire (designS P two R W o) := by
  obtain ⟨a, b, _, _, r⟩ := design_wire o P two R
  have k : Laws.Inj (dPackS o P) := fun x y => ⟨fun e => (Laws.dl_iff (f := kS o P) (fun a b => ⟨fun e => (Laws.ent a b).1 (Doc.cons.inj e).2, congrArg _⟩) x y).1 (Doc.set.inj e), congrArg _⟩
  exact ⟨a, b, fun x y => (k x y).1, fun x y e => (Laws.dl_iff k x y).1 (Doc.set.inj e), r⟩
theorem wire_V : Wire (designV P two R em W o) := wire_S P two R o
theorem wire_N (cap) : Wire (designN P two R em cap W o) := by
  obtain ⟨a, b, c, e, r⟩ := wire_S P two R o
  have k : Laws.Inj (Piece.doc (W := W)) := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ => ⟨fun e => by
    simp only [Piece.doc, Doc.list, Doc.bag, Doc.cons.injEq, Doc.w.injEq, Doc.n.injEq, Doc.set.injEq, Int.ofNat_inj] at e
    obtain ⟨rfl, rfl, rfl, x, y, _⟩ := e; cases (Laws.ws _ _).1 x; cases (Laws.ws _ _).1 y; rfl, congrArg _⟩
  exact ⟨a, b, fun x y z => Prod.ext (c _ _ (Doc.cons.inj z).1) ((Laws.dl_iff k _ _).1 (Doc.set.inj (Doc.cons.inj z).2)), e,
    r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, fun _ _ _ _ _ => rfl⟩
end
end LedgerRules.Law
#print axioms LedgerRules.Law.loc_V
#print axioms LedgerRules.Law.loc_N
#print axioms LedgerRules.Law.loc_calm
#print axioms LedgerRules.Law.any_N
#print axioms LedgerRules.Law.rdOk_K
#print axioms LedgerRules.Law.wire_N
#print axioms LedgerRules.Law.rd_size
