import LedgerRules.AlignedLastAnswers
import LedgerRules.AlignedPublicViews
import LedgerRules.FourPrivacyNotions
/-! The aligned clause on wide runs, for every coalition. -/
set_option linter.unusedVariables false
namespace LedgerRules.Criterion
namespace TwoOrders
open List
theorem runsAlt {W} [DecidableEq W] {c c' : Core W} {F' B} {E : Env W} {l} (e : c' = alt c F') (h : Blind (self c) F' E B)
    (fine : ∀ ms w, run E (World.start c) ms = some w → Fine (F := self c) B w)
    {ms w} (r : run E (World.start c) ms = some w) (nd : noDisk w.ev.reverse = true) (cl : ∀ d ∈ w.view.tail, d.Cl B.Q) :
    ∃ ms' w', run (reE E l) (World.start c') ms' = some w' ∧ w'.ev = w.ev ∧ ms'.map Move.disk = ms.map Move.disk ∧ ms'.map Move.input = ms.map Move.input ∧
      (∀ mde, fair mde w' = fair mde w) ∧ F2 WEq w.view w'.view ∧ ∀ n u, run E (World.start c) (ms.take n) = some u → u.view ⊆ w.view.tail →
      ∀ v k, u.pack? v = some k → ∃ k', w'.pack? v = some k' ∧ (c.packTxs k.pack).map c.docTx ~ (c'.packTxs k'.pack).map c'.docTx := by
  subst e
  have nd' := fun p d (m : .reveal (.disk p d) ∈ w.ev) => (nomatch all_eq_true.1 nd _ (mem_reverse.2 m) : False)
  obtain ⟨w', r', p⟩ := runsBlind (l := l) h fine ms.reverse w (by rw [reverse_reverse]; exact r) nd' cl
  rw [← map_reverse, reverse_reverse] at r'
  refine ⟨_, w', r', p.ev, ?_, ?_, p.fair, p.view, fun n u ru s v k a => ?_⟩
  iterate 2 (rw [map_map]; congr 1; funext m; cases m <;> krfl)
  rw [← take_append_drop n ms] at r r'; rw [map_append] at r'
  obtain ⟨_, x, y⟩ := run_split r; cases ru.symm.trans x
  obtain ⟨u', x', y'⟩ := run_split r'
  obtain ⟨_, z, p⟩ := runsBlind (l := l) h fine (ms.take n).reverse u (by rw [reverse_reverse]; exact ru)
    (fun p d m => nd' p d ((run_ok (run_inv ru) y).1.le.ev.subset m)) fun d m => cl d (s (mem_of_mem_tail m))
  rw [← map_reverse, reverse_reverse] at z; cases x'.symm.trans z
  obtain ⟨X, rfl, t⟩ := p.sim fun d m => cl d (s (mem_of_mem_head? m))
  obtain ⟨_, b, g⟩ := (OR.get t.packs v).left (pack?_iff.1 a)
  obtain ⟨k', rfl, g'⟩ := g.left rfl
  exact ⟨k', pack?_iff.2 (pre_get (run_ok (run_inv x') y').1.le.packs b), (h.pr g'.pr).2.1.map _⟩
end TwoOrders
namespace UnseenPacks
open TwoOrders LedgerRules.ChainCircuits List LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
theorem rerun_tx (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (p : KP P two R accts roles) (lt) (G : inPlain p.x = true) (F : Forms p) (t : StrictTotal lt)
    (g : ∀ a b, Term.known (p.seen 1).words a = true → Term.known (p.seen 1).words b = true → lt a b = p.lt a b) :
    ∃ q : KP P two R accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧ (∀ mde, fair mde q.w = fair mde p.w) ∧
      (∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l)) ∧ ∀ k v k' r f an e, Rd p k v → Ver p k' v r f an e → txD q v = txD p v := by
  obtain ⟨P, rfl⟩ : ∃ Q, P = emp Q := ⟨P, by cases P; cases hv; rfl⟩
  have nd := plain_disk G
  have k := knows_sym (accts := accts) (roles := roles) (lt := p.lt)
  have cl := run_clean (k.duty (hGap_pub two R) (virtPub_empty rfl) hP (hGap_sound _ two hP R (Safe.ord_of p.ord) (numInj_sym _) hl)) p.ok fun _ _ => trivial
  obtain ⟨ms, w, r, a1, a2, a3, a4, a5, a6⟩ := runsAlt (l := lt) (alt_eq (symOps p.lt) lt P two R)
    (blind_K (free_sym _) hP hl p.ord t g (k.cl (p.seen 1).words) mono_sym fun _ _ a b => known_of_der a (der_of_known b))
    (fine_K hP hl p.ord) p.ok nd fun d m x u => k.mem _ x (by
      refine mem_append_right _ ?_
      rw [TwoOrders.words_list, drop_one]; exact mem_flatMap.2 ⟨_, mem_map_of_mem m, (TwoOrders.words_wire _ d).symm.subset u⟩)
      (cl.K x (view_K p.ms.reverse (by rw [reverse_reverse]; exact p.ok) d (mem_of_mem_tail m) u))
  refine ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) a1) a2, congrArg reverse a1, a3, a4,
    fun l h => a5.map_eq fun _ _ _ _ e => e l h, ?_⟩
  intro j v _ _ _ _ _ rd vr
  obtain ⟨u, mv, z, _, a, y, e⟩ : ∃ u mv z e, At p j u mv z e ∧ ∃ y, u.pack? v = some y := by
    rcases rd with ⟨_, _, _, _, ⟨_, x⟩, m⟩ | ⟨_, _, _, _, _, x, m⟩ <;> obtain ⟨u, mv, z, a⟩ := at_ex x <;> refine ⟨u, mv, z, _, a, ?_⟩ <;>
      have D := a.did (pl_of G) <;> generalize sk z = s, ent p j = d at D <;> cases D <;>
      exact Option.isSome_iff_exists.1 (mapM_all.2 (congrArg Option.isSome ‹mapM _ _ = _›) v m)
  obtain ⟨y', e', pm⟩ := a6 j u a.pre (fun d m => by
    have l : j < p.w.view.length := lens.2 ▸ (List.getElem?_eq_some_iff.1 a.mv).1
    have := a.view.2 ▸ mem_reverse.2 m
    generalize p.w.view = s at l this; cases s; cases l
    rw [reverse_cons, take_append_of_le_length (by simpa [Nat.lt_succ_iff] using l)] at this
    exact mem_reverse.1 (mem_of_mem_take this)) v y e
  obtain ⟨y0, _, _, _, _, e0, _, _, _, ep, _⟩ := F.ver _ _ _ _ _ _ vr
  cases e0.symm.trans (pack?_iff.2 (pre_get (a.le.1.packs.trans a.le.2.packs) (pack?_iff.1 e)))
  unfold txD; erw [e', e0, Option.toList_some, Option.toList_some, flatMap_singleton, flatMap_singleton]
  erw [ep] at pm ⊢; exact congrArg _ (perm_singleton.1 pm.symm)
variable {p q : KP P two R accts roles} {π S}
theorem ver_of (G : inPlain p.x = true) {v} (h : proved p.x v = true) : ∃ k r f an e, Ver p k v r f an e := by
  obtain ⟨e, m, h⟩ := any_eq_true.1 h
  cases e <;> try cases h
  cases beq_iff_eq.1 h; cases (plain_ev G m :); obtain ⟨k, m⟩ := mem_iff_getElem?.1 m
  exact ⟨k, _, _, _, _, _, _, m⟩
theorem arg_of (G : inPlain p.x = true) {k j : Nat} {e v} (x : p.x[k]? = some e) (h : (aggArgs e)[j]? = some v) : Rd p k v := by
  cases e <;> try cases h
  · cases (plain_ev G (mem_of_getElem? x) :); exact .inl ⟨_, _, _, _, ⟨_, x⟩, mem_of_getElem? h⟩
  · rename_i hon _; cases hon; cases h
    cases (plain_ev G (mem_of_getElem? x) :); rw [aggArgs] at h; split at h; cases h; exact .inr ⟨_, _, _, _, _, x, mem_of_getElem? h⟩
/-- the matching holds every pair of payments read at one place -/
theorem Cx.args (c : Cx p q π S) {k j : Nat} {e e' v v'} (x : p.x[k]? = some e) (x' : q.x[k]? = some e') (h : (aggArgs e)[j]? = some v)
    (h' : (aggArgs e')[j]? = some v') (a : proved p.x v = true) : PR (Q p q π) (txD p v) (txD q v') := by
  obtain ⟨_, _, _, _, _, vr⟩ := ver_of c.g a
  have m : DM π (shPack p.x v) (shPack q.x v') := by
    obtain ⟨_, s, d⟩ := args_dm (evM_of (c.dm k _ _ x x')) h; cases h'.symm.trans s; exact d
  have l := c.lt x; have ar := arg_of c.g x h
  obtain ⟨_, _, s0⟩ := ar.seen l; obtain ⟨_, _, s1⟩ := (arg_of c.g' x' h').seen (c.pub.len ▸ l)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s, s', w, sm, _⟩ := c.core s0 vr s1 m (by have := rd_lt c.F ar vr; omega)
  rw [s.tx, s'.tx]; exact .cons (pr_cons.1 (pr_ent.2 (s.er (c.hp s) s' sm w (c.hq s') (t := 0) (.num 0)))).1 .nil
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (ow : P.own = false)
include hP hv hl ow
theorem cx_of {mde} (g : p.good mde inPlain = true) (g' : q.good mde inPlain = true) (r : loose roles p.w.ev = true) (r' : loose roles q.w.ev = true) (b : Bij π)
    (dm : ∀ (k : Nat) e e', p.x[k]? = some e → q.x[k]? = some e' → DM π (shEnt roles p.x e) (shEnt roles q.x e'))
    (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) (al : Al p q 1) : Cx p q π (Z (p.seen 1) (q.seen 1)) := by
  have one : ∀ {p : KP P two R accts roles}, p.good mde inPlain = true → inPlain p.x = true ∧ Forms p ∧ Table p := fun g =>
    let ⟨F, S, M⟩ := forms_K hP ow g; let ⟨a, G⟩ := Bool.and_eq_true_iff.1 g
    ⟨G, F, table_design G hP (by rw [hv]; rfl) hl F S M ow (good_fair g).2.1⟩
  obtain ⟨G, F, T⟩ := one g; obtain ⟨G', F', T'⟩ := one g'
  have a := pub_K hP.on hv p q (plain_disk G) (plain_disk G') (lax_of r (pl_of G)) (lax_of r' (pl_of G')) e
  have a' := pub_K hP.on hv q p (plain_disk G') (plain_disk G) (lax_of r' (pl_of G')) (lax_of r (pl_of G)) (oeq_symm e); rw [z_flip] at a'
  exact ⟨G, G', F, F', T, T', a.1, a'.1, (oeq_iff.1 e).2.1, b, dm,
    fun _ _ s => ⟨old_seen F.len.2 (List.of_mem_zip s).1, old_seen F'.len.2 (List.of_mem_zip s).2⟩, al, a.2, a'.2⟩
omit ow in
theorem Cx.step (c : Cx p q π (Z (p.seen 1) (q.seen 1))) (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) : ∃ q' : KP P two R accts roles, q'.act = q.act ∧ q'.x = q.x ∧
    q'.ms.map Move.input = q.ms.map Move.input ∧ (∀ mde, fair mde q'.w = fair mde q.w) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0) ∧ Al p q' 0 := by
  have u := c.biU; have ar := @Cx.args _ _ _ _ _ _ _ _ _ c
  have z : ∀ y ∈ (p.seen 1).words.zip (q.seen 1).words, Q p q π y.1 y.2 := fun y m => c.sup (.base m)
  have last : DP (Q p q π) (.list (p.w.view.take 1)) (.list (q.w.view.take 1)) := by
    cases n : p.ms.length with
    | zero => rw [List.eq_nil_of_length_eq_zero (c.F.len.2.trans n), List.eq_nil_of_length_eq_zero (c.F'.len.2.trans (c.pub.len ▸ n))]; exact .nil
    | succ k => rw [take_one c.F.len.2 n.symm, take_one c.F'.len.2 (c.pub.len ▸ n.symm)]; exact .cons (c.last n.symm) .nil
  unfold Q at z last ar; generalize M p q π _ = S at u z last ar
  have o := pull_ord2 (lt := p.lt) u; have t := pull_ord p.ord (back S)
  generalize pull p.lt (back S) = lt at o t
  have ag : ∀ a b, Der (· ∈ (q.seen 1).words) a → Der (· ∈ (q.seen 1).words) b → lt a b = q.lt a b := fun a b x y => by
    have m : ∀ a, a ∈ (q.seen 1).words → Lf (C2 (flip (Z (p.seen 1) (q.seen 1)))) a :=
      fun a m => let ⟨b, _, k⟩ := (oeq_pr e).flip.left a m; ⟨b, .base k⟩
    obtain ⟨a', x⟩ := x.lift m; obtain ⟨b', y⟩ := y.lift m
    rw [← (oeq_iff.1 e).2.2 _ _ _ _ x.flip y.flip]
    exact (o _ _ _ _ (x.flip.mono fun a b => z (a, b)) (y.flip.mono fun a b => z (a, b))).symm
  obtain ⟨q', e1, e2, e3, e4, e5, e6, e7⟩ := rerun_tx hP hv hl q lt c.g' c.F' t fun a b x y => ag a b (der_of_known x) (der_of_known y)
  suffices pr : PR (C2 S) (p.seen 0) (q'.seen 0) by
    refine ⟨q', e2, e3, e4, e5, e1 ▸ oeq_of u o pr, fun k _ ev ev' j v v' x x' h h' a a' y m s s' t => ?_⟩
    rw [e3] at x' a'
    obtain ⟨_, _, _, _, _, vr⟩ := ver_of c.g' a'
    rw [e7 _ _ _ _ _ _ _ (arg_of c.g' x' h') vr] at m
    exact u _ _ _ _ (t.mono fun a b => (pr_iff.1 pr).2 (a, b)) ((pr_iff.1 (ar x x' h h' a)).2 y m)
  · have old : PR (C2 S) (p.seen 1) (q.seen 1) := pr_iff.2 ⟨e.1, z⟩
    simp only [Play.seen, e4, e1, List.drop_zero, e6 lt t] at old ag ⊢
    generalize p.w.view = v at old last; generalize q.w.view = v0 at old last ag
    cases old with | cons i old =>
    refine .cons i ?_
    cases v <;> cases v0 <;> cases last
    · exact .nil
    · next d v d0 v0 hd _ =>
      have := wire_congr (d := .list v0) fun a x b y => ag a b
        (.base (List.mem_append_right _ (by rw [← wire_list]; exact mem_wire.2 x)))
        (.base (List.mem_append_right _ (by rw [← wire_list]; exact mem_wire.2 y)))
      rw [wire_list, wire_list] at this
      exact .cons (wire_pr t o hd) (this ▸ old)
theorem privAl_K {B : List Ev → Bool} (m : ∀ x, B x = true → inPlain x = true ∧ loose roles x.reverse = true) : PrivAl (design P two R) .fresh B shapeM accts roles := by
  intro p q g g' l e al
  have f : ∀ {p : KP P two R accts roles}, p.good .fresh B = true → p.good .fresh inPlain = true ∧ loose roles p.w.ev = true := fun {p} g =>
    let ⟨a, b⟩ := Bool.and_eq_true_iff.1 g; ⟨Bool.and_eq_true_iff.2 ⟨a, (m _ b).1⟩, List.reverse_reverse p.w.ev ▸ (m _ b).2⟩
  obtain ⟨π, b, _, dm⟩ := shape_inv l
  obtain ⟨q', a1, a2, a3, a4, a5⟩ := (cx_of hP hv hl ow (f g).1 (f g').1 (f g).2 (f g').2 b dm e al).step hP hv hl e
  exact ⟨q', a1, a2, (good_eq a2 (a4 _) a3).trans g', a5⟩
end LedgerRules.Criterion.UnseenPacks
#print axioms LedgerRules.Criterion.UnseenPacks.privAl_K
