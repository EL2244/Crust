import LedgerRules.SortTowerPool
/-! The partial pool view: a shown pack tells at most what its wallet proofs, each shown alone, would tell. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Pool
/-- the wallet proofs in the packs shown to C, pack by pack -/
def tl (g : CoreLeakView.Dial) (C : List Role) (x : List Ev) : List Nat := x.flatMap fun | .send v l => if l.any C.contains then leaves g x v else [] | _ => []
/-- τ lists these proofs, in any order and number -/
def Lists (g : CoreLeakView.Dial) (C : List Role) (τ : List Ev → List Nat) : Prop := ∀ x u, u ∈ τ x ↔ u ∈ tl g C x
/-- the run, then each listed proof sent alone to C -/
def ex (τ : List Ev → List Nat) (C : List Role) (x : List Ev) : List Ev := x ++ (τ x).map (.send · C)
theorem lvs_pv {keep} : ∀ {x v u}, u ∈ lvs keep x v → ∃ a b c d e f h, .prove u a b c d e f h ∈ x
  | e :: r, v, u, m => by
    have up : ∀ {v}, u ∈ lvs keep r v → ∃ a b c d i f h, .prove u a b c d i f h ∈ e :: r := fun m => let ⟨_, _, _, _, _, _, _, h⟩ := lvs_pv m; ⟨_, _, _, _, _, _, _, .tail _ h⟩
    cases e with
    | prove => simp only [lvs] at m; (repeat' split at m); cases List.mem_singleton.1 m; exact ⟨_, _, _, _, _, _, _, .head _⟩; cases m; exact up m
    | agg =>
      simp only [lvs] at m; split at m; split at m
      · exact let ⟨_, _, m⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1; up m
      · cases m
      · exact up m
    | _ => exact up m
end LedgerRules.Pool
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim TwoOrders.WireForms.DroppedParts Pool List PaymentKeys
section
variable {c : Core Term} {E : Env Term}
theorem pv_lt : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ∀ u a b d e f h i, .prove u a b d e f h i ∈ w.ev → u < w.packs.length
  | [], _, r => by cases r; exact nofun
  | m :: ms, w, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨v, ru, s⟩ := bind_some r
    obtain ⟨e, _, ev, _, t⟩ := TwoOrders.step_said s
    intro u a b d i f h j q; rw [ev] at q
    rcases mem_cons.1 q with rfl | q
    · have k := t.kind; cases m <;> cases k
      obtain ⟨_, _, _, _, _, t⟩ := t; cases t; clear ev
      simp only [step] at s; obtain ⟨_, _, s⟩ := bind_some s; obtain ⟨_, _, s⟩ := bind_some s; obtain ⟨_, _, s⟩ := bind_some s; obtain ⟨_, _, s⟩ := bind_some s
      cases s; exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (length_append (bs := [_])).symm
    · exact Nat.lt_of_lt_of_le (pv_lt ms ru _ _ _ _ _ _ _ _ q) (step_ok (run_inv ru) s).le.packs.length_le
theorem sends (l) : ∀ (T : List Nat) (w : World c), (∀ u ∈ T, u < w.packs.length) → ∃ v, run E w (T.map (.send · l)) = some v ∧
    v.ev = (T.map (.send · l)).reverse ++ w.ev ∧ v.nodes = w.nodes ∧ v.plans = w.plans
  | [], w, _ => ⟨w, rfl, rfl, rfl, rfl⟩
  | u :: T, w, h => by
    obtain ⟨v, s, a⟩ : ∃ v, step E w (.send u l) = some v ∧ v.ev = .send u l :: w.ev ∧ v.nodes = w.nodes ∧ v.plans = w.plans ∧ v.packs = w.packs := by
      refine ⟨_, if_neg (Nat.not_le.2 (h u (.head _))), ?_⟩
      dsimp only; (repeat' split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨z, r, b⟩ := sends l T v fun u m => a.2.2.2 ▸ h u (.tail _ m)
    exact ⟨z, by rw [map_cons, run, foldlM_cons, s]; exact r, by rw [b.1, a.1]; simp, b.2.1.trans a.2.1, b.2.2.trans a.2.2.1⟩
end
section
variable {D : Design} {accts : List Acct} {roles : List LedgerRules.Role}
/-- p is the start of e -/
structure Pre (p e : Play D accts roles) (k : Nat) : Prop where
  lt : e.lt = p.lt
  inp : ∃ t, t.length = k ∧ e.ms.map Move.input = p.ms.map Move.input ++ t
  view : ∃ t, t.length = k ∧ e.w.view = t ++ p.w.view
  x : ∃ t, t.length = k ∧ e.x = p.x ++ t
  dk : ∃ t, t.length = k ∧ e.ms.map Move.disk = p.ms.map Move.disk ++ t
theorem pre_of {lt o a b u w r r'} : Pre (D := D) (accts := accts) (roles := roles) ⟨lt, o, a, u, r⟩ ⟨lt, o, a ++ b, w, r'⟩ b.length := by
  obtain ⟨_, x, y⟩ := run_split r'; cases r.symm.trans x
  obtain ⟨es, ds, e1, e2, e3, e4, _⟩ := run_ev y
  exact ⟨rfl, ⟨_, length_map _, map_append⟩, ⟨ds, e4, e2⟩, ⟨es.reverse, by simpa using e3, by simp [Play.x, e1]⟩, _, length_map _, map_append⟩
theorem cut (e : Play D accts roles) {k} (h : k ≤ e.ms.length) : ∃ p, Pre p e k := by
  obtain ⟨lt, o, ms, w, r⟩ := e
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, ms = a ++ b ∧ k = b.length := ⟨_, _, (take_append_drop (ms.length - k) ms).symm, by simp at h ⊢; omega⟩
  exact let ⟨_, x, _⟩ := run_split r; ⟨⟨lt, o, a, _, x⟩, pre_of⟩
theorem grow {g τ} (li : Lists g roles τ) (p : Play D accts roles) : ∃ e, Pre p e (τ p.x).length ∧ e.x = ex τ roles p.x ∧
    e.ms.map Move.input = p.ms.map Move.input ++ replicate (τ p.x).length .nil ∧ e.act.2 = p.act.2 ++ replicate (τ p.x).length 0 ∧
    ∀ mde B B', p.good mde B = true → B' e.x = true → e.good mde B' = true := by
  obtain ⟨v, r, a, b, c⟩ := sends (E := symEnv accts roles p.lt) roles (τ p.x) p.w fun u m => by
    obtain ⟨e, _, m⟩ := mem_flatMap.1 ((li _ _).1 m)
    (repeat' split at m) <;> try cases m
    obtain ⟨_, _, _, _, _, _, _, m⟩ := lvs_pv m
    exact pv_lt p.ms.reverse (by rw [reverse_reverse]; exact p.ok) _ _ _ _ _ _ _ _ (by simpa [Play.x] using m)
  have ok : run (symEnv accts roles p.lt) (World.start _) (p.ms ++ (τ p.x).map (.send · roles)) = some v := by rw [run, foldlM_append]; exact (congrArg (· >>= _) p.ok).trans r
  refine ⟨⟨p.lt, p.ord, _, v, ok⟩, length_map (f := (Move.send · roles)) ▸ pre_of (r := p.ok) (r' := ok), by simp [Play.x, a, ex], by simp [Function.comp_def, Move.input, map_const'],
    by simp [Play.act, Function.comp_def, Move.disk, map_const'], fun mde B B' h h' => ?_⟩
  have t : taped v = taped p.w := by simp [taped, a, Function.comp_def]
  have f : fair mde v = fair mde p.w := by
    have s : seedsOn v = seedsOn p.w := by funext n; simp only [seedsOn, plansOf, World.planL, c]
    unfold fair fair0; rw [t, s, b, a, all_append, all_eq_true.2 (by simp), Bool.true_and]
  simp only [Play.good, Bool.and_eq_true, t, f] at h ⊢
  exact ⟨⟨h.1.1, named_sub h.1.2 fun _ u => (mem_append.1 u).imp_right fun u => let ⟨_, _, e⟩ := mem_map.1 u; e ▸ rfl⟩, h'⟩
theorem Pre.pr {Q : Term → Term → Prop} {p e q f : Play D accts roles} {k} (a : Pre p e k) (b : Pre q f k) (h : PR Q (e.seen 0) (f.seen 0)) : PR Q (p.seen 0) (q.seen 0) := by
  obtain ⟨_, a1, a2⟩ := a.inp; obtain ⟨_, b1, b2⟩ := b.inp; obtain ⟨_, a3, a4⟩ := a.view; obtain ⟨_, b3, b4⟩ := b.view
  have w : ∀ {p e : Play D accts roles}, Pre p e k → (Doc.wire e.lt : Doc Term → _) = Doc.wire p.lt := fun a => by rw [a.lt]
  simp only [Play.seen, pr_cons, pr_list, append_nil, drop_zero, a2, b2, a4, b4, map_append, w a, w b] at h ⊢
  have n := h.1.1; simp only [length_append, a1, b1, Nat.add_right_cancel_iff] at n
  have x := (h.1.cut (p.ms.map Move.input).length).1; have y := (h.2.cut k).2
  rw [take_left' rfl, take_left' n.symm] at x; rw [drop_left' (by simpa using a3), drop_left' (by simpa using b3)] at y
  exact ⟨x, y⟩
theorem Pre.act {D'} {p e : Play D accts roles} {q f : Play D' accts roles} {k} (a : Pre p e k) (b : Pre q f k) : (e.act = f.act → p.act = q.act) ∧ (e.x = f.x → p.x = q.x) := by
  obtain ⟨_, a1, a2⟩ := a.x; obtain ⟨_, b1, b2⟩ := b.x; obtain ⟨_, a3, a4⟩ := a.dk; obtain ⟨_, b3, b4⟩ := b.dk
  simp only [Play.act, Prod.mk.injEq, a2, b2, a4, b4, map_append]
  exact ⟨fun h => ⟨append_inj_left' h.1 (by simp [a1, b1]), append_inj_left' h.2 (a3.trans b3.symm)⟩, fun h => append_inj_left' h (a1.trans b1.symm)⟩
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial} {mde : Mode} {A B : List Ev → Bool} {L : Leak} {τ : List Ev → List Nat} (li : Lists g roles τ)
  (sim : Sim P two R) (rr : Rerun (design P two R)) (D : DialOk g P) (T : Twins P two R g mde A)
  (cl : ∀ p : SP P two R accts roles, B p.x = true → A p.x = true ∧ cls g roles A (ex τ roles p.x) = true)
  (hk : ∀ x y, B x = true → B y = true → LeakEq (L roles x) (L roles y) →
    (ex τ roles x).length = (ex τ roles y).length ∧ HK g roles (ex τ roles x) (ex τ roles y) ∧ Rows g roles (ex τ roles x) (ex τ roles y))
theorem plen {D} (p : Play D accts roles) : p.x.length = p.ms.length := by
  obtain ⟨es, ds, a, b, c, d, _⟩ := run_ev p.ok; simp [Play.x, a, c, World.start]
theorem det {p q : KP P two R accts roles} (l : p.lt = q.lt) (b : p.act = q.act) (n : p.ms.map Move.input = q.ms.map Move.input) : p.w.view = q.w.view := by
  obtain ⟨_, _, ms, w, ok⟩ := p; obtain rfl := l
  exact congrArg World.view (TwoOrders.run_det (design_wire _ P two R) ms.reverse q.ms.reverse (by rw [reverse_reverse]; exact ok) (by rw [reverse_reverse]; exact q.ok)
    (by have := congrArg (reverse ·.1) b; simpa [Play.act, Play.x] using this) (by rw [map_reverse, map_reverse]; exact congrArg (reverse ·.2) b)
    (by rw [map_reverse, map_reverse]; exact congrArg reverse n))
include li sim T cl
theorem both {p : SP P two R accts roles} (h : p.good mde B = true) : ∃ u e ue, Pair u p ∧ u.good mde A = true ∧ Pre p e (τ p.x).length ∧ Pair ue e ∧ In g mde A ue ∧ ue.x = ex τ roles p.x ∧
    ue.ms.map Move.input = u.ms.map Move.input ++ replicate (τ p.x).length .nil ∧ ue.act.2 = p.act.2 ++ replicate (τ p.x).length 0 ∧
    ∀ j < u.ms.length, ent ue j = ent u j := by
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; have c := cl p h2; have t := T.cls _ c.1
  obtain ⟨u, a⟩ := (sim accts roles).1 p (by simp only [hon, t.2.1, t.2.2, Bool.and_self])
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := grow li p
  obtain ⟨ue, b, i⟩ := get sim T (e5 mde B _ h (e2 ▸ c.2))
  have gu : u.good mde A = true := a.good.symm.trans (Bool.and_eq_true_iff.2 ⟨h1, c.1⟩)
  refine ⟨u, e, ue, a, gu, e1, b, i, b.ev.1 ▸ e2, by rw [← a.inp, ← b.inp, e3], b.ev.2.1 ▸ e4, fun j x => ?_⟩
  obtain ⟨z, k⟩ := cut ue (k := (τ p.x).length) (by rw [← plen, ← b.ev.1, e2]; simp [ex])
  obtain ⟨_, _, v⟩ := k.view; obtain ⟨_, n, y⟩ := k.inp
  rw [det (q := u) (k.lt.symm.trans (b.lt.symm.trans (e1.lt.trans a.lt))) (((k.act e1).1 b.ev.2.1.symm).trans a.ev.2.1)
    (append_inj_left' (y.symm.trans (b.inp.symm.trans (a.inp ▸ e3))) (by simp [n]))] at v
  rw [ent, ent, v, reverse_append, getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_append_left (by rw [length_reverse, lens.2]; exact x)]
omit li sim T cl in
theorem sn_pre {C x y} (h : Rows g C (ex τ C x) (ex τ C y)) : Sn C x y := fun k _ _ a b =>
  h.sn k _ _ (by rw [ex, getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a]) (by rw [ex, getElem?_append_left (List.getElem?_eq_some_iff.1 b).1, b])
include rr D hk
theorem fr {p q : SP P two R accts roles} (h : p.good mde B = true) (h' : q.good mde B = true) (l : LeakEq (L roles p.x) (L roles q.x)) (n : p.ms.length = q.ms.length)
    (e : OEq p.lt q.lt (p.seen 1) (q.seen 1) ∨ (∀ m ∈ p.ms, m.input = .nil) ∧ ∀ m ∈ q.ms, m.input = .nil) : ∃ S, ∀ r : SP P two R accts roles,
    r.act = p.act → r.good mde B = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) → BiU S ∧ ∃ s : SP P two R accts roles, s.act = q.act ∧ s.x = q.x ∧ s.good mde B = true ∧
      OrdPair r.lt s.lt (C2 S) ∧ PR (C2 S) (r.seen 0) (s.seen 0) := by
  have k : PkO P two R := pkO_K (by rw [D.lay.2.2]; rfl)
  obtain ⟨u, pe, ue, a, gu, p1, a', i, x1, x2, x3, x4⟩ := both li sim T cl h; obtain ⟨v, qe, ve, b, gv, q1, b', j, y1, y2, y3, y4⟩ := both li sim T cl h'
  obtain ⟨ln, H, w⟩ := hk _ _ (Bool.and_eq_true_iff.1 h).2 (Bool.and_eq_true_iff.1 h').2 l
  have c := fun {u : KP P two R accts roles} (h : u.good mde A = true) => T.cls _ (Bool.and_eq_true_iff.1 h).2
  have tn : (τ q.x).length = (τ p.x).length := by simp only [ex, length_append, length_map, plen, n] at ln; omega
  obtain ⟨S, z, s0, s⟩ := pas_part D (T.fol _ _) i.1 j.1 (k _ _ ue (c i.1).1 (c i.1).2.1).1 (k _ _ ve (c j.1).1 (c j.1).2.1).1 (x1 ▸ y1 ▸ H)
  have ip : LR (PR (C2 S)) (u.ms.map Move.input) (v.ms.map Move.input) := by
    rcases e with e | ⟨e, e'⟩
    · have e := oeq_down a b (a.ev.1 ▸ b.ev.1 ▸ sn_pre w) e
      refine inp_rel k (c gu).1 (c gu).2.1 lens.2 (Nat.le_refl _) e fun j _ y _ => ?_
      have l : j < u.ms.length := lens.1 ▸ (List.getElem?_eq_some_iff.1 y).1
      rw [← x4 j l, ← y4 j (by have := (seen_inp (oeq_pr e)).1; simp only [length_map] at this; omega)]; exact dp_ow (s0.rev.getD .nil j)
    · rw [← a.inp, ← b.inp]; refine ⟨by simpa using n, fun k _ _ v w => ?_⟩
      obtain ⟨_, m, rfl⟩ := mem_map.1 (mem_of_getElem? v); obtain ⟨_, m', rfl⟩ := mem_map.1 (mem_of_getElem? w)
      rw [e _ m, e' _ m']; exact .nil
  let S0 (x y : Term) : Prop := C2 S x y ∧ No (Idle (ue.x.map prvE)) x ∧ No (Idle (ve.x.map prvE)) y
  have dn : ∀ {x y}, C2 S0 x y → C2 S x y := Cl.mono fun _ _ => (·.1)
  refine ⟨fun x y => S0 x y ∨ Bp ue.x ve.x S0 x y, fun r ac gr o => ?_⟩
  obtain ⟨ru, re, rue, d, gru, r1, d', ri, z1, z2, z3, _⟩ := both li sim T cl gr
  have t := T.eq _ _ u ru gu (d.ev.2.1.symm.trans (ac.trans a.ev.2.1))
  have rx : r.x = p.x := d.ev.1.trans (t.1.trans a.ev.1.symm)
  rw [rx] at r1 z1 z2 z3
  have t' := T.eq _ _ ue rue i.1 (Prod.ext (by rw [Play.act, Play.act, z1, x1]) (by rw [z3, x3, ac]))
  have ie : u.ms.map Move.input = ru.ms.map Move.input := dlist_inj ((pr_list.2 (inp_rel (T := Eq) k (c gu).1 (c gu).2.1 lens.2 (Nat.zero_le _)
    (oeq_down a d (fun _ _ _ s s' => by rw [t.1] at s'; cases s.symm.trans s'; rfl) o)
    fun j ev y z => t.2.2.2 j ev y z ▸ ⟨rfl, fun _ _ _ u v => .inl (.base (Option.some.inj (u.symm.trans v)))⟩)).mono fun _ _ _ _ => c2_eq).eq
  obtain ⟨f, f1, f2, f3⟩ := T.ex _ _ ve j.1 _ (pull_ord rue.ord (back S))
  have od : OrdPair rue.lt f.lt (C2 S) := f1 ▸ pull_ord2 z
  have t2 := T.eq _ _ ve f j.1 f2; have fi := (j.act T f2 (named_of j.1 f3)).2
  obtain ⟨_, fp⟩ := (sim accts roles).2 f (fi.hon T)
  have pr : PR (C2 S) (rue.seen 0) (f.seen 0) := .cons (by
    rw [append_nil, append_nil, f3, z2, y2, ← ie, tn]
    exact pr_list.2 (ip.app ⟨rfl, fun _ _ _ s s' => by rw [eq_of_mem_replicate (mem_of_getElem? s), eq_of_mem_replicate (mem_of_getElem? s')]; exact .nil⟩))
    (pr_list.2 ((s rue f ri.1 fi.1 t'.1 t2.1 t'.2.2.1 t2.2.2.1 od).map fun _ _ => wire_pr f.ord od))
  have := lift' sim rr D T d' ri fi (by rw [t'.1, t2.1, x1, y1]; exact w) (S := S0) (fun _ _ _ _ c c' => z _ _ _ _ (dn c) (dn c')) (fun _ _ _ _ c c' => od _ _ _ _ (dn c) (dn c'))
    (pr.mono fun x m y m' c => ⟨c, t'.1 ▸ d'.no x m, t2.1 ▸ fp.no y m'⟩) (by rw [t'.1, t2.1]; exact fun _ _ => (·.2))
  rw [t'.1, t2.1] at this; obtain ⟨z', m, m', mp, m1, _, m2, m3⟩ := this
  have ma := mp.ev.2.1.trans ((m1.trans f2).trans b'.ev.2.1.symm); have mx := mp.ev.1.trans ((T.eq _ _ ve m j.1 (m1.trans f2)).1.trans b'.ev.1.symm)
  obtain ⟨y, k'⟩ := cut m' (k := (τ q.x).length) (by rw [← plen, mx, b'.ev.1, y1]; simp [ex])
  have ya := (k'.act q1).1 ma; have yx := (k'.act q1).2 mx
  obtain ⟨yu, yp⟩ := (sim accts roles).1 y (by rw [yx, b.ev.1]; simp only [hon, (c gv).2.1, (c gv).2.2, Bool.and_self])
  have gy := yp.good.trans ((T.eq _ _ v yu gv (yp.ev.2.1.symm.trans (ya.trans b.ev.2.1))).2.1 (nm_alike D T gru (by
    have := pr_list.1 (pr_cons.1 ((r1.pr (tn ▸ k') m3).mono (R' := fun _ _ => True) fun _ _ _ _ _ => trivial)).1
    rwa [append_nil, append_nil, d.inp, yp.inp] at this)))
  exact ⟨z', y, ya, yx, Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 gy).1, yx ▸ (Bool.and_eq_true_iff.1 h').2⟩, r1.lt ▸ k'.lt ▸ m2, r1.pr (tn ▸ k') m3⟩
theorem part (hv : P.vt = .empty) : LawAt (designPS P two R none) mde B L accts roles ∧ WholeAt (designPS P two R none) mde B L accts roles := by
  have ln : ∀ {p q : SP P two R accts roles}, OEq p.lt q.lt (p.seen 1) (q.seen 1) → p.ms.length = q.ms.length := fun e => by simpa using (pr_list.1 (pr_cons.1 (oeq_pr e)).1).1
  refine ⟨⟨fun p q h h' l => ⟨fun e => ?_, fun m0 m1 _ f0 f1 e => ?_⟩, fun p q h h' l e => ?_⟩, fun p q h h' l n x x' => ?_⟩
  · obtain ⟨_, k⟩ := fr li sim rr D T cl hk h h' l (ln e) (.inl e); obtain ⟨z, s, a, b, c, d, f⟩ := k p rfl h oeq_refl
    exact ⟨s, a, c, b ▸ l, oeq_of z d f⟩
  · obtain ⟨u, _, _, a, gu, _⟩ := both li sim T cl h; obtain ⟨v, _, _, b, gv, _⟩ := both li sim T cl h'
    have w := sn_pre (hk _ _ (Bool.and_eq_true_iff.1 h).2 (Bool.and_eq_true_iff.1 h').2 l).2.2; rw [a.ev.1, b.ev.1] at w
    have nd := fun {u : KP P two R accts roles} (h : u.good mde A = true) => calm_disk (T.cls _ (Bool.and_eq_true_iff.1 h).2).1
    exact Bool.eq_iff_iff.2 ⟨admit a b hv w (nd gu) (nd gv) f0 f1 e, admit b a hv (fun k _ _ s t => (w k _ _ t s).symm) (nd gv) (nd gu) f1 f0 (oeq_symm e)⟩
  · obtain ⟨S, k⟩ := fr li sim rr D T cl hk h h' l (ln e) (.inl e)
    have f : ∀ d, Fr mde B L p p d → Fr mde B L p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
      rintro _ ⟨r, a, b, _, c, rfl⟩
      obtain ⟨u, s, x1, x2, x3, x4, m⟩ := k r a b c
      rw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨⟨s, x1, x3, by rw [x2], oeq_trans c (oeq_of u x4 m), rfl⟩, pr_back u m⟩
    exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
  · obtain ⟨_, k⟩ := fr li sim rr D T cl hk h h' l n (.inr ⟨x, x'⟩); obtain ⟨z, s, a, b, _, d, f⟩ := k p rfl h oeq_refl
    exact ⟨s, a, b, oeq_of z d f⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
