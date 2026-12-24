import LedgerRules.LikeWireKey
import LedgerRules.RefeeGame
/-! Game refee for designs like the recursive design that keep V's facts and witnesses: profile W (three forms) and the wire order. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop} {E : Env W} {X : Ext o P Hs}
/-- V inside X -/
structure Emb (X : Ext o P Hs) where
  f : VPub W U Bool → X.Fact
  w : List (LWit W U Bool) → VWit W U Bool → X.Wit
  need : ∀ {s b r y x}, X.apply s b = some r → y ∈ (X.blk b).flatten → .v x ∈ y.1.facts o P y.2.2 → f x ∈ r.2.1
  rel : ∀ {x y s}, X.R (f x) y = some s → ∃ ls v, y = w ls v ∧ R o P Hs box (.v x) (.v ls v) = some s
  doc : ∀ {Q ls v}, (X.docWit (w ls v)).Cl Q → (dWit (.v ls v)).Cl Q
  prove : ∀ {ks dk ch p ss hs fee d co z x ls v}, X.prove ks dk ch p ss hs fee d co = some z → .own (f x) (w ls v) ∈ z.2.1 →
    ∃ c nk n y, ChainCircuits.prove o P Hs (X.ar c) nk p [] fee n = some y ∧ .own (.v x) (.v ls v) ∈ y.2
  serve : ∀ {ch q co x y}, .own (f x) y ∉ (X.serve ch q co).1
  store : ∀ {ch x y}, .own (f x) y ∉ X.store ch
  agg : ∀ {ch op ks co z x y}, X.agg ch op ks co = some z → .own (f x) y ∉ z.2
  post : ∀ {op prem x ls v}, X.post op prem = some (f x, w ls v) → ∃ a ls', (f { x with anc := a }, w ls' v) ∈ prem
def toK (x : PlanRec (coreX X)) : PlanRec (coreAt o P Hs X.low X.ar) :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
theorem madeK {x : PlanRec (coreX X)} {τ} (m : LedgerRules.Made E x τ) : LedgerRules.Made E (toK x) τ := let ⟨a, b, c⟩ := m; ⟨a, X.chs b, c⟩
theorem made_X {x : PlanRec (coreX X)} {τ} (m : LedgerRules.Made E x τ) : ∃ lv n d p0 ord p, draft o P lv (keys (coreAt o P Hs X.low X.ar) E x.p) n x.req (E.coin τ 0) = some d ∧
    d.close o P box X.low (.range d.acts.length) = some p0 ∧ d.close o P box X.low ord = some p ∧ x.plan.q = p.q ∧
    (x.closed = true → x.plan = p.shut o) ∧ ∀ m, some m ∈ x.outs → m ∈ p0.outs := (made_K (x := toK x) (madeK m) :)
theorem from_X (M : Emb X) {w : World (coreX X)} (hK : ∀ k ∈ w.K, Q k) (kn : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x)
    {y} (f : From E w y) : ∀ x ls v, y = (M.f x, M.w ls v) → Q v.al ∨ ∃ r z fee e, ∃ b : Body W, ∃ a k, w.plan? r = some z ∧
      z.txid.isSome = true ∧ e ∈ w.ev ∧ e.proves = some (r, fee) ∧ fee < UInt64.size ∧ b.toHd = z.plan.q.hd ∧
      b.fee = .ofNat fee ∧ { x with anc := a } = b.vpub o P a k := by
  induction f with
  | own b m k =>
    intro x ls v e
    cases e
    cases b with
    | adv s =>
      have := M.doc (Q := Q) fun u hu => kn _ u (fun k m => hK k (s.subset m)) (can_iff.1 (k _ rfl) u hu)
      unfold dWit dVW at this; cl_simp at this
      exact .inl this.2.1.2.2.2.1
    | host a t e me pr _ =>
      obtain ⟨_, _, _, y, e', m⟩ := M.prove e m
      obtain ⟨an, _, _, ws, _, lt, _, s⟩ := prove_inv e'
      obtain ⟨u, _, j, q | q⟩ := s _ m <;> cases q
      exact .inr ⟨_, _, _, _, _, an.word o P, j, a, t, me, pr, lt, rfl, rfl, rfl⟩
    | serve => exact (M.serve m).elim
    | store => exact (M.store m).elim
    | agg e => exact (M.agg e m).elim
  | via _ _ _ _ po ih =>
    rintro x ls v rfl
    obtain ⟨a, ls', m⟩ := M.post po
    exact (ih _ m _ _ _ rfl :)

variable {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
def embS : Emb (extS o P Hs low ar) where
  f := .v
  w := .v
  need a m q := (applyK (low := low) (ar := ar) a).2 ▸ mem_blk m q
  rel {_ y _} r := by cases y; exact ⟨_, _, rfl, r⟩; cases r; cases r
  doc := id
  prove e m := by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨_, _, _, y, e', m⟩
  serve := nofun
  store m := by obtain ⟨_, _, e, _⟩ := mem_store.1 m; cases e
  agg e m := by obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact agg_via e' m
  post e := by obtain ⟨a, l, rfl⟩ := post_v e; exact ⟨a, l, .head _⟩
theorem own_W {l : List (Stp W)} {f y} (m : .own (.k f) y ∈ l.map stepW) : ∃ v, y = .k v ∧ .own f v ∈ l := by
  obtain ⟨s, q, e⟩ := List.mem_map.1 m; cases s <;> cases e; exact ⟨_, rfl, q⟩
def embW (full ride) : Emb (extW o P Hs low ar full ride) where
  f x := .k (.v x)
  w l v := .k (.v l v)
  need a m q := by obtain ⟨_, b, rfl⟩ := Option.map_eq_some_iff.1 a; exact List.mem_map_of_mem ((applyK (low := low) (ar := ar) (applyV b)).2 ▸ mem_blk m q)
  rel {_ y _} r := by rcases y with (_ | _ | _) | _ | _; exact ⟨_, _, rfl, r⟩; all_goals cases r
  doc a := cl_tup.1 a _ (.head _)
  prove e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    rcases List.mem_append.1 m with m | m
    · obtain ⟨_, ⟨⟩, m⟩ := own_W m; exact ⟨_, _, _, y, e', (List.mem_filter.1 ‹_›).1⟩
    · obtain ⟨_, _, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ := List.mem_flatMap.1 m
  serve := nofun
  store m := by obtain ⟨_, _, q⟩ := own_W m; obtain ⟨_, _, e, _⟩ := mem_store.1 q; cases e
  agg e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, q⟩ := own_W m; exact agg_via e' q
  post := fun {op : OpW W} {prem : List (FactW W × WitW W)} _ _ _ (e : postW o P op prem = _) => by
    unfold postW at e; split at e
    · obtain ⟨_, q, u⟩ := Option.map_eq_some_iff.1 e
      rw [(Prod.mk.inj u).1] at q; unfold postFW at q; split at q
      · cases (Option.ite_none_right_eq_some.1 q).2
      · contradiction
      · cases q
    · obtain ⟨⟨_, _⟩, q, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨a, l, ⟨⟩⟩ := post_v q; exact ⟨a, l, .head _⟩
    · cases e
def embKw (full) : Emb (extKw o P Hs low ar full) := let M := embW (low := low) (ar := ar) full true
  ⟨M.f, M.w, fun a m q => by
    obtain ⟨_, b, h⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨fs, k, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, b0, rfl⟩ := Option.map_eq_some_iff.1 b
    exact (((keyed_ok k).2 _ ((applyK (low := low) (ar := ar) (applyV b0)).2 ▸ mem_blk m q)).resolve_left fun ⟨_, _, e, _⟩ => nomatch e).2,
   M.rel, M.doc, M.prove (hs := []), nofun, M.store, M.agg, M.post⟩
variable {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O)
include h hv S
theorem proveV {full ride ks dk ch hs f d co z τ} {x : PlanRec (coreAt o P Hs low ar)} (m : LedgerRules.Made E x τ) (q : ClReq0 Q x.req)
    (b : ClChain (c := coreAt o P Hs low ar) Q ch) (e : (coreW o P Hs low ar full ride).prove ks dk ch x.plan x.sigs hs f d co = some z)
    (k : ks = keys (coreAt o P Hs low ar) E x.p) :
    ((coreW o P Hs low ar full ride).docPack z.1).Cl Q ∧ ClSteps (c := coreW o P Hs low ar full ride) Q z.2.1 ∧ Doc.Cl Q .nil := by
  subst k
  refine proveW h ?_ (fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _))) (fun on => nomatch hv.symm.trans on) e
  obtain ⟨z, e1, _⟩ := Option.map_eq_some_iff.1 e
  have u := (S.prove x τ dk ch [] f d co z m q cl_nil b nofun e1).1
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, _, _, _, _, g, _⟩ := prove_inv e'
  exact (cl_body.1 (cl_pack.1 (g ▸ (u : (dPack y.1).Cl Q)) _ (.head _)).1).1
theorem sealW (full ride) : Seal (coreW o P Hs low ar full ride) E Q O :=
  have md := fun {x τ} => madeK (E := E) (X := extW o P Hs low ar full ride) (x := x) (τ := τ)
  { S with
    sign := fun _ _ _ => signW h, post := postW' h, claims := claimsW h, agg := fun _ _ _ _ _ _ => aggW h
    part := fun _ _ _ _ _ _ _ _ _ _ => cl_nil, made := fun _ τ m => S.made _ τ (md m)
    prove := fun _ _ _ _ _ _ _ _ _ m q _ b _ e => proveV h hv S (md m) q (chainS h b) e rfl
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t
      ⟨u.1, u.2.1, fun _ _ _ _ => ⟨jobW h u.1 fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _)), nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun, store := fun ch a => stepsW (S.store ch (chainS h a))
    mkBlk := fun ch _ a1 a2 => cl_map.2 fun _ m => let ⟨k, m, e⟩ := List.mem_map.1 (List.mem_mergeSort.1 m); e ▸ (cl_cons.1 (a2 k m)).1
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩, serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }
theorem sealKw (full) : Seal (coreKw o P Hs low ar full) E Q O :=
  have md := fun {x τ} => madeK (E := E) (X := extKw o P Hs low ar full) (x := x) (τ := τ)
  have c : ∀ {ch}, ClChain (c := coreKw o P Hs low ar full) Q ch → ClChain (c := coreAt o P Hs low ar) Q (ch.map (·.1)) :=
    fun a => chainS h (List.forall_mem_map.2 fun b m => (cl_cons.1 (a b m)).1)
  { S with
    sign := fun _ _ _ => signW (full := full) (ride := true) h, post := postW' (full := full) (ride := true) h
    claims := claimsW (full := full) (ride := true) h, agg := fun _ _ _ _ _ _ => aggW (full := full) (ride := true) h
    part := fun _ _ _ _ _ _ _ _ _ _ => cl_nil, made := fun _ τ m => S.made _ τ (md m)
    prove := fun _ _ _ _ _ _ _ _ _ m q _ b _ e => have u := proveV (full := full) (ride := true) (hs := []) h hv S (md m) q (c b) e rfl; ⟨u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t
      ⟨u.1, u.2.1, fun _ _ _ _ => ⟨jobW (full := full) (ride := true) h u.1 fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _)), nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun, store := fun _ a => steps% (stepsW (full := full) (ride := true) (S.store _ (c a)))
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩, serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil, mkBlk := fun _ _ _ => blkKw }
theorem sealS : Seal (coreS o P Hs low ar) E Q O :=
  have s := fun {k} => cl_S (k := k) h; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  have md := fun {x τ} => madeK (E := E) (X := extS o P Hs low ar) (x := x) (τ := τ)
  { S with
    part := fun _ _ _ _ _ _ _ _ _ _ => cl_nil, made := fun x τ m => S.made _ τ (md m), claims := fun k a => S.claims k (s.1 a)
    prove := fun x τ dk _ _ _ _ co _ m q a b r e => have u := S.prove _ τ dk _ _ _ _ co _ (md m) q a (c b) (fun k m => s.1 (r k m)) e
      ⟨s.2 u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q g s => have u := S.shown _ τ (md m) q g s; ⟨u.1, u.2.1, fun _ f d a => u.2.2 _ f d (c a)⟩
    steps := fun _ _ _ _ _ => nofun, store := fun _ a => steps% (S.store _ (c a)), agg := fun _ _ _ _ _ _ => aggS h
    ask := fun _ _ _ _ _ _ _ _ a b => S.ask _ () _ _ _ _ _ _ a (c b), serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil
    mkBlk := fun _ _ _ a => cl_map.2 fun k m => a k (List.mem_mergeSort.1 m) }
end

variable {lt : Term → Term → Bool} {P : Par} {Hs : Hist} {X : Ext (symOps lt) P Hs}
  {accts : List Acct} {roles : List Role} {w : World (coreX X)} {G : Ghost (coreX X)}
/-- closed plans that drew the same closing coins have one id -/
theorem tmp_X (hP : P.Ok) (i : Inv (symEnv accts roles lt) w G) {r r' x x'} (a : w.plan? r = some x) (a' : w.plan? r' = some x')
    (c : x.closed = true) (c' : x'.closed = true) (e : x.plan.tmp = x'.plan.tmp) : x.id = x'.id := by
  have pk : ∀ {r x}, w.plan? r = some x → ∀ y ∈ x.req.ins, y.2.pk = (pak (symOps lt) box (.seed y.1.1) y.1.2).pk (symOps lt) P := by
    intro r x a y my
    obtain ⟨b, mb, _, po⟩ := i.plan r x a
    obtain ⟨_, _, _, _, fu, _⟩ := (i.born b mb).made
    obtain ⟨_, _, _, cr⟩ := fu y (po.same.2.2.1 ▸ my)
    obtain ⟨_, _, _, _, _, _, ac, _⟩ := i.credit _ cr
    simp only [coreX, coreAt, accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ac; exact ac.1.1
  obtain ⟨_, _, _, m⟩ := i.made a
  obtain ⟨_, _, _, m'⟩ := i.made a'
  obtain ⟨_, _, d, _, od, p, e1, _, e2, _, s, _⟩ := made_X m
  obtain ⟨_, _, d', _, od', p', e1', _, e2', _, s', _⟩ := made_X m'
  rw [s c, s' c'] at e
  have k := H_inj lt ((close_dr e2).2.2.1.symm.trans (Eq.trans e (close_dr e2').2.2.1))
  simp only [List.cons.injEq, and_true] at k
  have hk := List.head_eq_of_cons_eq (H_inj lt ((draft_ck e1).2.1.symm.trans (k.1.trans (draft_ck e1').2.1)))
  have ep : x.p = x'.p := Term.seed.inj (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt hk))))
  rw [← ep] at e1'
  cases draft_inj hP e1 e1' k.1 fun y my y' my' e => pk_inj (P := P) ((pk a y my).symm.trans (e ▸ pk a' y' my'))
  cases map_inj (List.tail_eq_of_cons_eq (H_inj lt k.2)) fun a _ b _ e => by injection e with e; omega
  cases e2.symm.trans e2'
  obtain ⟨_, _, _, po⟩ := i.plan r x a
  obtain ⟨_, _, _, po'⟩ := i.plan r' x' a'
  rw [po.id, po'.id, c, c', s c, s' c', ep]

theorem refee_X {mde} (lx : Like X) (M : Emb X) (se : ∀ E Q O, Open (symOps lt) P Hs Q → Seal (coreAt (symOps lt) P Hs X.low X.ar) E Q O →
      Seal (coreX X) E Q O) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (X.ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    win mde (symEnv accts roles lt) w .refee = false := win_false fun t n hn => Bool.eq_false_iff.2 fun g => by
  have i := run_inv r
  simp only [winAt, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at g
  obtain ⟨x, mx, pl, all⟩ := g
  obtain ⟨ls, wc⟩ := i.node t n hn
  -- the block, the body, a plan on its id
  obtain ⟨b, anc, sh, ⟨hd, ft⟩, r0, x0, a0, c0, id0⟩ : ∃ (b : Body Term) (anc : Term), b.short = true ∧
      (x.head = (coreX X).head b ∧ ∀ f, .v f ∈ b.facts (symOps lt) P anc →
        ∃ y, (M.f f, y) ∈ wits w) ∧ ∃ r x0, w.plan? r = some x0 ∧ x0.closed = true ∧ x0.id = some x.head.txid := by
    cases ls with
    | nil => cases wc; cases mx
    | cons l ls =>
      rw [wc.tail.2.2.1] at mx
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 mx
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mb
      cases wc with
      | cons _ _ _ ap cv tb _ _ cl _ =>
        have := ((apply_iff hP).1 (lx.apply ap)).2.1 y my _ (.head _)
        refine ⟨y.1, y.2.2, (Bool.and_eq_true_iff.1 this).2, ⟨rfl, fun f mf => ?_⟩, cl.2 _ pl⟩
        obtain ⟨u, _, mu⟩ := cv.look (M.need ap my mf)
        exact ⟨u, (tb _ mu).1⟩
  obtain ⟨b0, _, _, po⟩ := i.plan r0 x0 a0
  obtain ⟨_, D, ss, sg, tx⟩ := po.of_id id0
  obtain ⟨_, _, sg, _⟩ := lx.sign ((sign_put ..).symm.trans sg)
  obtain ⟨ck, q⟩ := LedgerRules.ite_some sg
  cases q
  have eh : x0.plan.q.hd = b.toHd := Cx.hd ⟨nc_sym lt _, numInj_sym lt, hP⟩ (List.subset_append_left _ _)
    (List.subset_append_right _ _) (by have := List.all_eq_true.1 ck _ (.tail _ (.head _)); rwa [hP.on] at this) sh (by rw [hd] at tx; exact tx)
  obtain ⟨_, _, _, m⟩ := i.made a0
  obtain ⟨_, _, d, _, od, p, e1, _, e2, eq, s, _⟩ := made_X m
  obtain ⟨_, _, tm, ne, cz, as⟩ := close_dr e2
  rw [← eq, eh] at as
  have lt1 : b.As.length - 1 < b.As.length := by
    have := List.length_pos_iff.2 ne
    rw [as, List.length_map, eq]; omega
  -- its last cell, and the secret coin z
  obtain ⟨c, mc, ec⟩ := List.mem_map.1 (getD_mem (zero (symOps lt)) as lt1)
  obtain ⟨j, ez⟩ := cz c (eq ▸ mc)
  have hz := ez.trans (show co3 _ d od _ = _ by unfold co3; rw [(draft_ck e1).2.1])
  have same : ∀ {d' od' k}, co3 (symOps lt) d' od' k = c.z → co3 (symOps lt) d' od' 2 = x0.plan.tmp := fun e => by
    have := H_inj lt (e.trans ez)
    simp only [List.cons.injEq] at this
    rw [s c0]; refine Eq.trans ?_ tm.symm
    unfold co3; rw [this.2.1, this.1]
  have op : Open (symOps lt) P Hs (Fee c.z) :=
    ⟨fun _ _ t => fee_tag hz t.2, fun _ _ => fee_co fun e => (by cases e.trans hz), fun _ _ q => ⟨nofun, nofun,
      fun e => (by cases e.trans hz), fun _ e => by cases e; exact q.2.2.1 rfl⟩, (fee_closed (lt := lt) hz).num,
      fun mk j => (by obtain ⟨t, _, u, e⟩ := nf mk j; exact e ▸ fee_tag hz (by simp only [DomainTagNumber.nf, DomainTagNumber.ck, DomainTagNumber.co, DomainTagNumber.al] at *; omega)),
      fun on => nomatch hv.symm.trans on⟩
  have kn := fun K x (h : ∀ k ∈ K, Fee c.z k) => (fee_known hz h x).1
  have sl := run_sealed (se _ _ _ op <| op.seal (E := symEnv accts roles lt) (low := X.low) (t0 := x0.plan.tmp) hv kn
    (fun _ _ => fee_atom hz (fun _ _ e => by injection e; omega) nofun) (fun _ => fee_atom hz (fun _ _ e => by injection e; omega) nofun)
    (fun _ _ _ => fee_tag hz (by decide)) (fun _ _ => fee_co fun e => by
      have := H_inj lt (e.trans ez)
      simp only [List.cons.injEq] at this
      have := congrArg UInt64.toNat ((numInj_sym lt).n this.2.2.1)
      simp only [UInt64.toNat_ofNat'] at this; omega)
    (fun _ _ _ t => fee_co fun e => t (same e)) (st _ (fee_closed hz))) r (fun _ _ => fee_atom hz nofun nofun)
    fun y _ u a c o e => nomatch o.symm.trans (all (u, y.r) (mem_plansOf.2 ⟨a, (tmp_X hP i a a0 c c0 e).trans id0⟩)).1.2
  -- the proof of the last cell
  obtain ⟨y, my⟩ := ft (b.vpub (symOps lt) P anc (b.As.length - 1)) (List.mem_flatMap.2 ⟨_, List.mem_range.2 lt1, by simp [hP.on]⟩)
  obtain ⟨_, rr, _⟩ := i.good _ my
  obtain ⟨ls, v, rfl, rq⟩ := M.rel rr
  · obtain ⟨a, _, rr⟩ := Option.bind_eq_some_iff.1 rq
    have vo := (V_ok hP.on (Bool.and_eq_true_iff.1 (LedgerRules.ite_some rr).1).2).2.cell
    rcases from_X M sl.K kn (i.orig _ my) _ _ _ rfl with q | ⟨r', u, fee, e, b', a', k, p1, p2, p3, p4, p5, p6, p7, p8⟩
    · exact q.2.2.2 _ (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt (vo.symm.trans ec.symm)))))
    obtain ⟨_, p2⟩ := Option.isSome_iff_exists.1 p2
    have cu := i.closed p1 (i.id_of p1 p2)
    obtain ⟨_, _, _, m'⟩ := i.made p1
    obtain ⟨_, _, d', _, od', p', _, _, e2', eq', s', _⟩ := made_X m'
    obtain ⟨_, _, tm', _, cz', as'⟩ := close_dr e2'
    rw [← eq', ← p6] at as'
    have l1 : (b.As.length - 1 + 1 == b.As.length) = true := by simp only [beq_iff_eq]; omega
    have l2 : (k + 1 == b'.As.length) = true := (congrArg VPub.last p8).symm.trans l1
    have fe := congrArg VPub.fee p8
    simp only [Body.vpub, l1, l2, ite_true, p7] at fe
    obtain ⟨c', mc', ec'⟩ := List.mem_map.1 (getD_mem (k := k) (zero (symOps lt)) as' (by simp only [beq_iff_eq] at l2; omega))
    obtain ⟨_, ez'⟩ := cz' c' (eq' ▸ mc')
    have : u.plan.tmp = x0.plan.tmp := by
      rw [s' cu]; exact tm'.trans (same (ez'.symm.trans (cell_z (ec'.trans ((congrArg VPub.A p8).symm.trans ec.symm)))))
    have := (all (u, r') (mem_plansOf.2 ⟨p1, (tmp_X hP i p1 a0 cu c0 this).trans id0⟩)).2 e p3
    have f : fee = x.head.fee := by
      rw [hd]; show fee = b.fee.toNat
      rw [fe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt p5]
    cases e <;> cases p4
    simp [f] at this

theorem refee_all (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) (K full mde) :
    Solo (designWf P two K full 0) mde .refee ∧ Solo (designWf P two K full 1) mde .refee ∧ Solo (designWf P two K full 2) mde .refee ∧
    Solo (designS P two K) mde .refee :=
  have st := fun lt (t : StrictTotal lt) Q (c : Closed (symOps lt) Q) ch (a : ∀ b ∈ ch, (dl dPack b).Cl Q) =>
    (archOk hP (hGap_sound _ two hP K (ord_of t) (numInj_sym lt) hl) ch).storeQ c (hGap_pub two K) (archQ a).1 (archQ a).2
  have a := fun lt => arch_faithful (symOps lt) P (hGap P two K)
  ⟨fun lt _ _ _ _ t => refee_X (likeW (a lt) full false) (embW _ _) (fun _ _ _ h S => sealW h hv S _ _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (st lt t),
   fun lt _ _ _ _ t => refee_X (likeW (a lt) full true) (embW _ _) (fun _ _ _ h S => sealW h hv S _ _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (st lt t),
   fun lt _ _ _ _ t => refee_X (likeKw (a lt) full) (embKw _) (fun _ _ _ h S => sealKw h hv S _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (st lt t),
   fun lt _ _ _ _ t => refee_X (likeS (a lt)) embS (fun _ _ _ h S => sealS h hv S) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (st lt t)⟩
end LedgerRules.Safe.X
#print axioms LedgerRules.Safe.X.refee_all
