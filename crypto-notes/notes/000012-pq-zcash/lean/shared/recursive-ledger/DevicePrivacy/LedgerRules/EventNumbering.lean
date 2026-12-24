import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.LedgerRules.ClosedPlanWords
import DevicePrivacy.LedgerRules.HonestPackSources
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Numbers of plans and packs name one event; versions in closed form. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
/-- the object that an event makes: 0 plan, 1 pack, 2 closing -/
def ix : Ev → Option (Nat × Nat) | .plan r .. => some (0, r) | .prove v .. | .offer v _ | .agg v .. => some (1, v) | .join r .. => some (2, r) | _ => none
theorem prove_once (h : inPlain p.x = true) {k k' : Nat} {v r f t a e l o v' f' t' a' e' l' o'} (x : p.x[k]? = some (.prove v r f t a e l o))
    (y : p.x[k']? = some (.prove v' r f' t' a' e' l' o')) : k = k' := by
  simp only [inPlain, wide, Bool.and_eq_true, beq_iff_eq] at h
  have n := pairwise_iff_getElem.1 (pairwise_filterMap.1 (h.1.1.1.2 ▸ nodup_eraseDups _))
  obtain ⟨a, x⟩ := List.getElem?_eq_some_iff.1 x; obtain ⟨b, y⟩ := List.getElem?_eq_some_iff.1 y
  rcases Nat.lt_trichotomy k k' with l | l | l
  · exact absurd rfl (n k k' a b l r (by rw [x]) r (by rw [y]))
  · exact l
  · exact absurd rfl (n k' k b a l r (by rw [y]) r (by rw [x]))
theorem join_before (h : inPlain p.x = true) {k r i : Nat} (x : p.x[k]? = some (.reveal (.note (.out r i)))) :
    ∃ j < k, ∃ a b c d, p.x[j]? = some (.join r a b c d) := by
  simp only [inPlain, wide, Bool.and_eq_true] at h
  obtain ⟨e, m, q⟩ := any_eq_true.1 (all_eq_true.1 h.1.1.1.1.1.2 (_, k) (mem_zipIdx_iff_getElem?.2 x))
  obtain ⟨j, m⟩ := getElem?_of_mem m
  rw [getElem?_take] at m; split at m
  · cases e <;> first | cases q | (cases beq_iff_eq.1 q; exact ⟨j, ‹_›, _, _, _, _, m⟩)
  · cases m
variable (g : Pl p) {k : Nat} {u v : KW p} {m e}
include g
theorem At.ix (a : At p k u m v e) {n} : (Criterion.ix e = some (0, n) → n = u.plans.length ∧ n < v.plans.length) ∧
    (Criterion.ix e = some (1, n) → n = u.packs.length ∧ n < v.packs.length) ∧ (Criterion.ix e = some (2, n) → ∀ x ∈ u.ev, Criterion.ix x ≠ some (2, n)) := by
  have d := a.did g
  show (_ → _ ∧ _ < (sk v).plans.length) ∧ (_ → _ ∧ _ < (sk v).packs.length) ∧ _
  generalize ent p k = dd, sk v = s at d
  cases d with
  | plan => exact ⟨fun e => by cases e; simp, nofun, nofun⟩
  | prove | offer | agg => exact ⟨nofun, fun e => by cases e; simp, nofun⟩
  | join _ _ n => exact ⟨nofun, nofun, fun e x m q => by cases e; cases x <;> cases q; exact n _ m rfl⟩
  | _ => exact ⟨nofun, nofun, nofun⟩
theorem uniq {k k' : Nat} {e e' y} (x : p.x[k]? = some e) (x' : p.x[k']? = some e') (i : ix e = some y) (i' : ix e' = some y) : k = k' := by
  have : ∀ {k k' : Nat} {e e'}, p.x[k]? = some e → p.x[k']? = some e' → ix e = some y → ix e' = some y → ¬ k < k' := fun x x' i i' l => by
    obtain ⟨u, m, v, a⟩ := at_ex x; obtain ⟨u', m', v', a'⟩ := at_ex x'
    have le := a.post.le a'.pre l
    have : ∃ n, y = (0, n) ∨ y = (1, n) ∨ y = (2, n) := by unfold ix at i; split at i <;> cases i <;> simp
    obtain ⟨n, rfl | rfl | rfl⟩ := this
    · have := (a.ix g).1 i; have := (a'.ix g).1 i'; have := le.plen; omega
    · have := (a.ix g).2.1 i; have := (a'.ix g).2.1 i'; have := le.packs.length_le; omega
    · exact (a'.ix g).2.2 i' _ (a'.mem.2 ⟨_, l, x⟩) i
  exact Nat.le_antisymm (Nat.not_lt.1 (this x' x i' i)) (Nat.not_lt.1 (this x x' i i'))
/-- who made a pack -/
theorem pack_from (a : Upto p k u) {n y} (l : n < u.packs.length) (h : p.w.pack? n = some y) :
    ∃ k' < k, Made p k' n := by
  obtain ⟨j, lt, u, m, v, e, a, n1, n2⟩ := first (fun w => n < w.packs.length) (Nat.not_lt_zero _) a l
  have d := a.did g
  rw [a.le.2.pack? n2, pack?_iff] at h
  have sp : v.packs = (sk v).packs := rfl
  rw [sp] at n2 h
  generalize ent p j = dd, sk v = s at d n2 h
  have nl : ∀ {o}, n < (u.packs ++ [o]).length → n = u.packs.length := fun l => by rw [length_append, length_singleton] at l; omega
  cases d with
  | prove => cases nl n2; exact ⟨j, lt, .inl ⟨_, _, _, _, _, _, a.ev.1⟩⟩
  | offer => cases nl n2; exact ⟨j, lt, .inr (.inl ⟨_, a.ev.1⟩)⟩
  | agg => cases nl n2; exact ⟨j, lt, .inr (.inr ⟨_, _, _, _, a.ev.1⟩)⟩
  | serve q => cases nl n2; obtain ⟨_, _, _, q⟩ := q y (Option.some.inj (getElem?_concat_length.symm.trans h)); cases q
  | _ => exact absurd n2 n1
theorem made_once {k k' n} (a : Made p k n) (b : Made p k' n) : k = k' := by
  rcases a with ⟨_, _, _, _, _, _, x⟩ | ⟨_, x⟩ | ⟨_, _, _, _, x⟩ <;> rcases b with ⟨_, _, _, _, _, _, y⟩ | ⟨_, y⟩ | ⟨_, _, _, _, y⟩ <;>
    exact uniq g x y rfl rfl
theorem node_from (a : Upto p k u) {n} (l : n < u.nodes.length) : Before p k n := by
  refine (Nat.eq_zero_or_pos n).imp_right fun z => ?_
  obtain ⟨j, lt, u, m, v, e, a, n1, n2⟩ := first (fun w => n < w.nodes.length) (Nat.not_lt.2 z) a l
  have d := a.did g
  replace n2 : n < (sk v).nodes.length := n2
  generalize ent p j = dd, sk v = s at d n2
  have nl : ∀ {o}, n < (u.nodes ++ [o]).length → n = u.nodes.length := fun l => by rw [length_append, length_singleton] at l; omega
  cases d with
  | mine | forge => cases nl n2; exact ⟨j, lt, _, _, _, _, _, a.ev.1⟩
  | _ => exact absurd n2 n1
theorem credit_from (a : Upto p k u) {y} (l : y ∈ u.credits) : ∃ j < k, ∃ i, p.x[j]? = some (.credit y.1 i y.2.2 true) ∧ noteAt p.w i = some y.2.1 := by
  obtain ⟨j, lt, u, m, v, e, a, n1, n2⟩ := first (fun w => y ∈ w.credits) nofun a l
  have d := a.did g
  replace n2 : y ∈ (sk v).credits := n2
  generalize ent p j = dd, sk v = s at d n2
  cases d with
  | credit _ q => cases (mem_cons.1 n2).resolve_right n1; exact ⟨j, lt, _, a.ev.1, Upto.note g a.pre q⟩
  | _ => exact absurd n2 n1
theorem joined {j r a b c d} (x : p.x[j]? = some (.join r a b c d)) (t : Upto p k u) (l : j < k) : ∃ y, u.plan? r = some y ∧ y.closed = true := by
  obtain ⟨u', m, v, a⟩ := at_ex x
  have d := a.did g
  have sp : v.plans = (sk v).plans := rfl
  generalize ent p j = dd, sk v = s at d sp
  cases d with
  | join q _ _ _ _ _ c =>
    obtain ⟨_, _, z⟩ := (a.post.le t l).closed r _ (by rw [World.plan?, sp]; exact sk_self q) c
    exact ⟨_, z, c⟩
theorem agg_at {k n tip op args} (h : Agg p k n tip op args) : ∃ y ks nd l st, p.w.pack? n = some y ∧ args.mapM p.w.pack? = some ks ∧ p.w.nodes[tip]? = some nd ∧
    Before p k tip ∧ (∀ u ∈ args, ∃ k' < k, Made p k' u) ∧
    ChainCircuits.agg (symOps p.lt) P (arch (symOps p.lt) P (hGap P two R) nd.chain) op (ks.map (·.pack.1)) = some (l, st) ∧
    y.pack.1 = Doc.sortOn p.lt (kS (symOps p.lt) P) l ∧ y.oks = oksIn y.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
    y.rel = ((ks.find? fun x => dPP x.pack == dPP y.pack).map (·.rel)).getD (k + 1) ∧ y.pack.2 = pT (symOps p.lt) P op (ks.map (·.pack)) y.pack.1 := by
  obtain ⟨_, h⟩ := h
  obtain ⟨u, m, v, a⟩ := at_ex h
  have d := a.did g
  have sp : v.packs = (sk v).packs := rfl
  generalize ent p k = dd, sk v = s at d sp
  cases d with
  | @agg _ _ _ _ nd ks st y hn q ag ok rl =>
  have fin := Upto.fin a.pre
  have up := fun i y (e : u.pack? i = some y) => pack?_iff.2 (pre_get fin.packs (pack?_iff.1 e))
  obtain ⟨z, ag, e⟩ := Option.map_eq_some_iff.1 ag
  refine ⟨y, ks, nd, z.1, z.2, pack?_iff.2 (pre_get a.le.2.packs (by rw [sp]; exact getElem?_concat_length)), mapM_mono up q, pre_get fin.nodes hn,
    node_from g a.pre (List.getElem?_eq_some_iff.1 hn).1, fun i m => ?_, map_map ▸ ag, (congrArg (·.1.1) e).symm, ok, a.t ▸ rl, by rw [← (Prod.mk.inj e).1]; rfl⟩
  obtain ⟨x, _, e⟩ := mapM_all q i m
  exact pack_from g a.pre (List.getElem?_eq_some_iff.1 (pack?_iff.1 e)).1 (up i x e)
omit g in
theorem ancs_pre {W} [DecidableEq W] {o : Ops W} {Hs} (ch : List (Blk W)) : ∀ l, (arch o P Hs ch).ancs <+: (arch o P Hs (l ++ ch)).ancs
  | [] => prefix_refl _
  | b :: l => (ancs_pre ch l).trans (by
    show _ <+: (Arch.push o P Hs (arch o P Hs (l ++ ch)) b).ancs
    unfold Arch.push; split; exact prefix_refl _; exact prefix_append ..)
variable (hP : P.Ok) (ow : P.own = false) (nt : taped p.w = false)
include hP ow nt
theorem ver_at {k n r f an e} (h : Ver p k n r f an e) : ∃ y x c nd, (∀ j u, k ≤ j → Upto p j u → u.plan? r = some x) ∧ x.closed = true ∧
    p.w.pack? n = some y ∧ p.w.plan? r = some x ∧ x.plan.q.chg (symOps p.lt) P = some c ∧ p.w.nodes[an]? = some nd ∧
    y.pack.1 = [(⟨x.plan.q.hd, .ofNat e, (wired x.plan).map (pairOf p x.p e), .ofNat f, (atFee c f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] ∧
    y.rel = k + 1 ∧ e = P.x nd.chain.length ∧ f < 2 ^ 64 ∧ okd p y = true ∧
    Before p k an ∧ (∀ i ∈ y.oks, i = x.plan.q.hd.m (symOps p.lt) P) ∧
    y.pack.2 = [⟨0, nd.chain.length, (env p).coin (k + 1) 63, [x.plan.q.hd.m (symOps p.lt) P], []⟩] := by
  obtain ⟨tip, hs, h⟩ := h
  obtain ⟨u, m, v, a⟩ := at_ex h
  have d := a.did g
  have sp : v.packs = (sk v).packs := rfl
  generalize ent p k = dd, sk v = s at d sp
  cases d with
  | @prove _ _ _ _ dp n0 _ nd x dk st dk' y h0 pa hn hx tx pr rl ap =>
  obtain ⟨G, i⟩ := Upto.inv a.pre
  have keep : ∀ j w, k ≤ j → Upto p j w → w.plan? r = some x := fun j w l b => (Upto.le a.pre b l).pressed r x hx tx
  have fin := keep _ _ (Nat.le_of_lt a.lt) pre_all
  have ti := plan_txid i hx tx
  have cl := i.closed hx (i.id_of hx ti)
  obtain ⟨_, iq, ck, gr, _, B⟩ := birth hP ow g nt fin
  obtain ⟨ord, dg, _, C⟩ := B.cf cl
  obtain ⟨c, c1, _⟩ := C.chg hP
  obtain ⟨_, _, ok⟩ := C.ok
  obtain ⟨z, pr', q⟩ := Option.map_eq_some_iff.1 pr
  have dr : nd.chain = n0.chain.drop dp := by
    obtain ⟨ls, w⟩ := i.node _ _ h0
    obtain ⟨b, gb, e, _⟩ := w.down pa
    cases gb.node.symm.trans hn; exact e
  have ln : n0.chain.length - dp = nd.chain.length := by rw [dr, length_drop]
  have fl : f < 2 ^ 64 := by
    obtain ⟨_, _, t⟩ := Option.bind_eq_some_iff.1 pr'
    obtain ⟨_, _, t⟩ := Option.bind_eq_some_iff.1 t
    obtain ⟨_, t, _⟩ := Option.bind_eq_some_iff.1 t
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (guard_some.1 t)).1
  obtain ⟨an', ws, e1, e2, e3, _⟩ := prove_mem (k := z.1) (st := z.2) pr'
  obtain ⟨_, _, an'', f1, f2, f3⟩ := chain_top (node_chain i hn)
  replace f1 := pre_get (ancs_pre nd.chain (n0.chain.take dp)) f1
  erw [show n0.chain.take dp ++ nd.chain = n0.chain by rw [dr]; exact take_append_drop ..] at f1
  cases (ln ▸ e1 :).symm.trans f1
  have ex : tagEpoch (KCo p) nd = P.x nd.chain.length := by
    show (_ - (P.lag + 1)) / P.E = _
    rw [Par.x, Nat.sub_sub, Nat.add_comm]
  have yp : y.pack.1 = [(⟨x.plan.q.hd, .ofNat (tagEpoch (KCo p) nd), (wired x.plan).map (pairOf p x.p (tagEpoch (KCo p) nd)), .ofNat f,
      (atFee c f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] := by
    have pa := ok.pairs (Hs := hGap P two R) hP e2 (P.x an'.n) f
    refine (congrArg (·.1.1) q).symm.trans (e3.trans ?_)
    rw [anchor, ex]
    erw [f3, ← f2]
    congr 2
    show Body.mk x.plan.q.hd _ (Plan.body _ _ _ _ (P.x an'.n) f ws).pairs _ _ = _
    erw [pa, c1, (C.get hP).1, map_map, map_map]
    congr 1
    refine map_congr_left fun t mt => ?_
    obtain ⟨j, _, b⟩ := mem_filterMap.1 mt
    rcases raws_at b with ⟨w, b', rfl⟩ | ⟨_, w, _, _, rfl⟩
    · rw [C.au (ne_nil_of_mem (mem_of_getElem? b'))]
      simp only [Function.comp, pairOf, nfT, bSp, if_true, UInt64.ofNat_add]; rfl
    · rfl
  refine ⟨y, x, c, nd, keep, cl, ?_, fin, c1, pre_get (Upto.fin a.pre).nodes hn, yp, rl.trans a.t, ex, fl, ?_,
    node_from g a.pre (List.getElem?_eq_some_iff.1 hn).1, fun j m => ?_, ?_⟩
  · exact pack?_iff.2 (pre_get a.le.2.packs (by rw [sp]; exact getElem?_concat_length))
  · show coinsOk (c := KCo p) y.oks (y.pack.1.map (·.1)) = true
    rw [yp]
    show ((x.plan.q.hd.coin % 2 == 0 || y.oks.contains (x.plan.q.hd.m (symOps p.lt) P)) && true) = true
    rw [Bool.and_true, Bool.or_eq_true, beq_iff_eq, contains_iff_mem, show x.plan.q.hd.coin = x.req.ext.coin from congrArg Hd.coin C.hd]
    exact B.coin.imp_right fun e => ap ▸ (by simp [approval, e, ti])
  · rw [ap, approval, ti] at m; split at m; exact mem_singleton.1 m; cases m
  · have := (congrArg (·.1.1) q).trans yp
    refine (congrArg (·.1.2) q).symm.trans ?_
    dsimp only at this ⊢; rw [this, idT_one, a.t]; erw [ln]
end DevicePrivacy.LedgerRules.Criterion
