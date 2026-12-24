import LedgerRules.EitherOrderKept
import LedgerRules.EitherOrderLiveness
/-! The kept form of the profile is an instance of Core. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key LedgerRules.ChainCircuits.Laws List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W} {full : Bool} {D : List (Call W)}
def witK (N : SC o P Hs) : FactK W × WitE W → List (Call W)
  | (.l c x, w) => witE N (.k (.s x), w) ++ (sC o x ++ postCE o (.l c, w))
  | (f, w) => witE N (f.un, w) ++ postCE o (f.un, w)
/-- an authority fact (FactE) is read at the L fact (FactK) that the block asks for its cell -/
def unK (zs : List (CwE W)) (look : FactK W → Option (WitE W)) : FactE W → Option (WitE W)
  | .k (.s x) => (zs.find? (·.1 == x)).bind fun z => look (.l (z.2.2.getLastD z.2.1) x)
  | .k f => look (.k f)
  | _ => none
variable (o P em Hs e low ar full) in
def extEK : Ext o P Hs := let c := coreEK o P em Hs e low ar full
  { extK o P Hs low ar with
    Blk := c.Blk, ask := c.ask, Pack := c.Pack, Fact := c.Fact, Wit := c.Wit, Op := c.Op, dF := c.dF, docBlk := c.docBlk, docPack := c.docPack, docWit := c.docWit, docOp := c.docOp
    docFact := c.docFact, apply := c.apply, R := c.R, postF := c.postF, post := c.post, moves := c.moves, prove := c.prove, job := c.job, serve := c.serve
    store := c.store, rowKey := c.rowKey, absorb := c.absorb, packTxs := c.packTxs, claims := c.claims, agg := c.agg, mkBlk := c.mkBlk, bare := c.bare, msg := msgE o P, sigC := sigE o P
    sign := (coreE o P em Hs e low ar full true).sign, blk := (·.1), chs := map (·.1), wit := witK, rq := ⟨c.SReq, (·.1), (c.sreq · 0), c.docSReq, fun _ => rfl⟩
    lk := fun b l => lkE o P (unK (((b.1.flatMap (Pack.facts o P)).filterMap Fact.cell).zip b.2) l) }
theorem extEK_core : coreX (extEK o P em Hs e low ar full) = coreEK o P em Hs e low ar full := rfl
theorem un_at (x) (f : FactE W) : (f.at x).un = f := by cases f <;> rfl
theorem appEK {s b r} (h : (extEK o P em Hs e low ar full).apply s b = some r) : ∃ y, (extV o P em Hs low ar).apply s b.1 = some y ∧
    keptE o e y.2.1 b.2 = some r.2.1 ∧ r = (y.1, r.2.1, y.2.2) := by
  obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, k, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨y, a, k, rfl⟩
theorem mem_unS {l : List (Fact W)} {f} (m : f ∈ l) (n : f.cell = none) : .k f ∈ unS l := mem_map_of_mem (mem_filter.2 ⟨m, by rw [n]; rfl⟩)
theorem pick {α β} {p : α → β → Prop} : ∀ l : List α, (∀ f ∈ l, ∃ w, p f w) → ∃ a : List (α × β), a.map (·.1) = l ∧ ∀ x ∈ a, p x.1 x.2
  | [], _ => ⟨[], rfl, nofun⟩
  | f :: l, h => let ⟨w, q⟩ := h f (.head _); let ⟨a, u, v⟩ := pick l fun g m => h g (.tail _ m); ⟨(f, w) :: a, congrArg _ u, forall_mem_cons.2 ⟨q, v⟩⟩
theorem likeEK (a : Faithful o P Hs ar) : Like (extEK o P em Hs e low ar full) where
  ar := a
  chs _ := rfl
  apply h := by obtain ⟨_, a, _, q⟩ := appEK h; rw [q]; exact (applyK (low := low) (ar := ar) (appV a).2).1
  moves _ _ _ := rfl
  sign := (likeE (em := em) (e := e) (low := low) (full := full) (ride := true) a).sign
  wd := fun {N D Hon Pr _ b _ look} c L h t u => by
    obtain ⟨y, a0, k, q⟩ := appEK h
    refine (likeE (em := em) (e := e) (low := low) (full := full) (ride := true) a).wd c L (congrArg (Option.map _) a0) (forall_mem_map.2 fun f mf => ?_) (q ▸ u :)
    rw [(applyK (low := low) (ar := ar) (appV a0).2).2] at k mf
    obtain ⟨⟨l1, l2⟩, k⟩ := ite' k
    rw [← Option.some.inj k] at t
    cases f with
    | s x =>
      obtain ⟨z, g⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun z : CwE W => z.1 == x).2 (by
        obtain ⟨z, m, v⟩ := mem_map.1 ((Perm.of_eq (map_fst_zip (Nat.le_of_eq l1))).symm.subset (mem_filterMap.2 ⟨_, mf, rfl⟩))
        exact ⟨z, m, beq_iff_eq.2 v⟩))
      have mz := mem_of_find?_eq_some g
      obtain rfl : z.1 = x := beq_iff_eq.1 (find?_some (p := fun z : CwE W => z.1 == x) g)
      obtain ⟨l, v1, v2⟩ := pick (poolE o z) fun f m => t _ (mem_append_right _ (mem_flatMap.2 ⟨z, mz, mem_map_of_mem m⟩))
      have R : ∀ x ∈ l, ∃ sg, RE o P Hs e x.1 x.2 = some sg ∧ (∀ y ∈ sg, Box (msgE o P) Hon Pr y) ∧ postCE o x ⊆ D := fun ⟨f, w⟩ m =>
        let ⟨sg, r, ok, cs⟩ := (v2 _ m).2
        ⟨sg, un_at z.1 f ▸ r, ok, by cases f <;> first | exact (append_subset.1 (append_subset.1 cs).2).2 | exact (append_subset.1 cs).2⟩
      obtain ⟨⟨_, w⟩, l, rfl, ⟨⟩, v3⟩ := map_eq_cons_iff.1 v1
      obtain ⟨lk, _, _, _, cs⟩ := v2 _ (.head _)
      have pf : postFE o P e (.inl z) _ = some (.k (.s z.1)) := if_pos ⟨l2 _ (of_mem_zip mz).2, v1⟩
      obtain ⟨_, s, p1, p2, p3⟩ := post_E (Hs := Hs) (op := .inl z) c.num (c.nc.mono (append_subset.2 ⟨(append_subset.1 (append_subset.1 cs).2).1,
        fun _ m => let ⟨x, a, b⟩ := mem_flatMap.1 m; let ⟨_, _, _, d⟩ := R x a; d b⟩)) (fun x m => let ⟨_, r, _⟩ := R x m; r ▸ rfl) pf
      cases p1.symm.trans (congrArg (Option.map _) pf)
      exact ⟨_, (congrArg (Option.bind · _) g).trans lk, s, p2, fun y m => let ⟨x, a, b⟩ := p3 y m; let ⟨_, r, ok, _⟩ := R x a; ok y (by rwa [r] at b),
        (append_subset.1 cs).1⟩
    | _ => exact let ⟨w, a, sg, r, ok, cs⟩ := t _ (mem_append_left _ (mem_unS mf rfl)); ⟨w, a, sg, r, ok, (append_subset.1 cs).1⟩
theorem post_K (op : OpK W) (a : List (FactK W × WitE W)) (f) (hR : ∀ x ∈ a, (RK o P Hs e x.1 x.2).isSome) (hp : postFK o P op (a.map (·.1)) = some f) :
    ∃ x s, postK o P op a = some (f, x) ∧ RK o P Hs e f x = some s ∧ ∀ y ∈ s, ∃ z ∈ a, y ∈ (RK o P Hs e z.1 z.2).getD [] := by
  unfold postFK at hp; split at hp
  · next m c _ e0 =>
    obtain ⟨⟨_, w⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e0
    cases hp
    obtain ⟨s, r⟩ := Option.isSome_iff_exists.1 (hR _ (.head _))
    exact ⟨w, s, rfl, r, fun y m => ⟨_, .head _, by rw [r]; exact m⟩⟩
  · next y g e0 =>
    obtain ⟨⟨_, w⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e0
    obtain ⟨f', k, rfl⟩ := Option.map_eq_some_iff.1 hp
    have r := hR _ (.head _)
    cases g <;> try cases k
    cases w <;> try cases r
    obtain ⟨x, s, p, q, u⟩ := core_post o P Hs (fun _ => 0) (arch o P Hs) y [(_, _)] f' (forall_mem_singleton.2 r) k
    obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
    exact ⟨.k x, s, congrArg (Option.map _) p, q, fun z m => let ⟨_, a, b⟩ := u z m; ⟨_, .head _, by cases mem_singleton.1 a; exact b⟩⟩
  · cases hp
local macro "inj" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Doc.list, Doc.tup, Doc.cons.injEq, Doc.w.injEq, Doc.n.injEq, Int.natCast_inj, List.cons.injEq, Prod.mk.injEq,
    and_true, true_and, ws _ _, n _ _, b _ _, $l,*] <;> grind))
theorem wireEK (h : Wire (coreV o P em Hs low ar)) : Wire (coreEK o P em Hs e low ar full) := by
  obtain ⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, a12, _⟩ := wireE (e := e) (full := full) (ride := true) h
  refine ⟨a1, a2, a3, fun _ _ e => Prod.ext (a4 _ _ (Doc.cons.inj e).1) ((dl_iff (fun (_, _) (_, _) => by inj []) _ _).1 (Doc.cons.inj e).2), a5, fun x y => ?_, a7, a8,
    fun _ _ e => Prod.ext (a9 _ _ (Doc.cons.inj e).1) ((ws _ _).1 (Doc.cons.inj e).2), a10, a11, a12, fun x y => ?_, fun _ _ _ _ _ => rfl⟩
  · cases x <;> cases y <;> simp only [coreEK] <;> inj [dFK, FactK.un, dFE, fact _ _]
  · rcases x with x | x <;> rcases y with y | y <;> intro q <;> try cases (Doc.cons.inj q).1
    exacts [congrArg _ (Fact.s.inj ((fact _ _).1 (Doc.cons.inj (Doc.cons.inj q).2).1)), congrArg _ (h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ (Doc.cons.inj (Doc.cons.inj q).2).1)]
/-! Closure: from the duties of the profile with riding rows. -/
theorem cl_kl {c x} : (dFK (.l c x)).Cl Q ↔ Q c ∧ (dFact (.s x)).Cl Q := by unfold dFK; cl_simp
theorem cl_at {x} (a : (dFact (.s x)).Cl Q) {f} (b : (dFE f).Cl Q) : (dFK (f.at x)).Cl Q := by
  cases f; rotate_left; exact cl_kl.2 ⟨cl_w.1 (cl_t1.1 b), a⟩; all_goals exact b
theorem mem_own {l : List (Ce W)} {s : Step (FactK W) (WitE W) (OpK W)} (m : s ∈ (l.flatMap (·.tabK o)).map fun z => .own z.1 z.2) :
    ∃ y ∈ l, ∃ z ∈ y.tab o, s = .own (z.1.at y.x) z.2 := by
  obtain ⟨_, m1, rfl⟩ := mem_map.1 m; obtain ⟨y, a, m2⟩ := mem_flatMap.1 m1; obtain ⟨z, b, rfl⟩ := mem_map.1 m2; exact ⟨y, a, z, b, rfl⟩
theorem liftEK {st} (a : ClSteps (c := coreE o P em Hs e low ar full true) Q (List.map liftE st)) : ClSteps (c := coreEK o P em Hs e low ar full) Q (List.map liftK st) :=
  forall_mem_map.2 fun s m => by have := a _ (mem_map_of_mem m); cases s <;> exact this
theorem chEK {ch} (a : ClChain (c := coreEK o P em Hs e low ar full) Q ch) : ClChain (c := coreE o P em Hs e low ar full true) Q (ch.map (·.1)) :=
  forall_mem_map.2 fun b m => (cl_cons.1 (a b m)).1
theorem proveK {ks dk ch pl ss hs f d co z} (g : (coreEK o P em Hs e low ar full).prove ks dk ch pl ss hs f d co = some z)
    (v : ∀ y, (coreE o P em Hs e low ar full true).prove ks dk (ch.map (·.1)) pl ss [] f d co = some y →
      ((coreE o P em Hs e low ar full true).docPack y.1).Cl Q ∧ ClSteps (c := coreE o P em Hs e low ar full true) Q y.2.1 ∧ Doc.Cl Q .nil) :
    ((coreEK o P em Hs e low ar full).docPack z.1).Cl Q ∧ ClSteps (c := coreEK o P em Hs e low ar full) Q z.2.1 ∧ Doc.Cl Q .nil := by
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 g
  obtain ⟨a, b, c⟩ := v _ (congrArg (Option.map _) e')
  refine ⟨a, forall_mem_append.2 ⟨liftEK fun s m => b s (mem_append_left _ m), fun s m => ?_⟩, c⟩
  obtain ⟨y, my, z, mz, rfl⟩ := mem_own m
  exact cl_at (cl_cw.1 (cl_dl.1 (cl_cons.1 a).2 _ (mem_map_of_mem my))).1
    (b (.own z.1 z.2) (mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_append_left _ (mem_map_of_mem mz)⟩)))
theorem postK' (v : ∀ op ps f, ((coreE o P em Hs e low ar full true).docOp op).Cl Q → ClFacts (c := coreE o P em Hs e low ar full true) Q ps → postFE o P e op ps = some f → (dFE f).Cl Q)
    (op : OpK W) (ps : List (FactK W)) (f) (a : ((coreEK o P em Hs e low ar full).docOp op).Cl Q) (c : ∀ f ∈ ps, (dFK f).Cl Q) (g : postFK o P op ps = some f) : (dFK f).Cl Q := by
  unfold postFK at g; split at g
  · cases g; exact cl_kl.2 ⟨(cl_kl.1 (c _ (.head _))).1, cl_t1.1 a⟩
  · obtain ⟨u, e', rfl⟩ := Option.map_eq_some_iff.1 g
    exact v (.inr _) [.k _] (.k u) a (forall_mem_singleton.2 (c _ (.head _))) (congrArg (Option.map _) e')
  · cases g
theorem claimsK {k} (a : ((coreEK o P em Hs e low ar full).docPack k).Cl Q) (v : ClFacts Q ((coreE o P em Hs e low ar full true).claims k).1) :
    ClFacts Q ((coreEK o P em Hs e low ar full).claims k).1 :=
  forall_mem_append.2 ⟨forall_mem_map.2 fun f m => v (.k f) (mem_append_left _ (mem_map_of_mem (mem_filter.1 m).1)), fun _ m => by
    obtain ⟨z, mz, m⟩ := mem_flatMap.1 m; obtain ⟨f, m1, rfl⟩ := mem_map.1 m
    exact cl_at (cl_cw.1 (cl_dl.1 (cl_cons.1 a).2 z mz)).1 (v f (mem_append_right _ (mem_flatMap.2 ⟨z, mz, m1⟩)))⟩
theorem aggK {ch op ks co z} (g : (coreEK o P em Hs e low ar full).agg ch op ks co = some z) :
    ∃ y, (coreE o P em Hs e low ar full true).agg (ch.map (·.1)) op ks co = some y ∧ y.1 = z.1 := by
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 g; exact ⟨_, congrArg (Option.map _) e', rfl⟩
theorem blkK {ch ks} (b : ClPacks (c := coreEK o P em Hs e low ar full) Q ks) : ((coreEK o P em Hs e low ar full).docBlk ((coreEK o P em Hs e low ar full).mkBlk ch ks)).Cl Q :=
  cl_cons.2 ⟨cl_map.2 (forall_mem_map.2 fun k m => (cl_cons.1 (b k (mem_mergeSort.1 m))).1), cl_dl.2 fun _ m => by
    obtain ⟨k, mk, q⟩ := mem_flatMap.1 m; obtain ⟨y, my, rfl⟩ := mem_map.1 q
    exact (cl_cons.1 (cl_dl.1 (cl_cons.1 (b k (mem_mergeSort.1 mk))).2 y my)).2⟩
theorem cl_auxK {p : Plan W} (a : (dPlan p).Cl Q) (th : Q (coE o p.tmp (p.q.hd.spub o P p.q.lo) 1 0)) (i) :
    ((coreEK o P em Hs e low ar full).docSReq ((coreEK o P em Hs e low ar full).sreq p i)).Cl Q :=
  cl_cons.2 ⟨(cl_plan.1 a).2.1, cl_ws.2 (forall_mem_cons.2 ⟨(cl_plan.1 a).2.2.1.1, forall_mem_singleton.2 th⟩)⟩
theorem dutyEK (V : Duty (coreE o P em Hs e low ar full true) E Q) (th : ∀ p : Plan W, (dPlan p).Cl Q → Q (coE o p.tmp (p.q.hd.spub o P p.q.lo) 1 0)) :
    Duty (coreEK o P em Hs e low ar full) E Q :=
  { V with
    part := fun _ _ _ _ _ _ a b => V.part _ () _ _ _ _ a (chEK b), sreq := fun p i a => cl_auxK a (th p a) i
    sign := fun p s z a => V.sign p s.1 z (cl_cons.1 a).1, claims := fun k a => claimsK a (V.claims k a), post := postK' V.post
    prove := fun _ _ _ _ _ _ _ _ _ _ a b p q _ g => proveK g fun _ => V.prove _ _ _ _ _ _ _ _ _ _ a (chEK b) p q nofun
    job := fun _ _ _ _ _ _ b => V.job _ _ _ _ _ _ (chEK b), agg := fun _ _ _ _ _ a b g => let ⟨_, u, v⟩ := aggK g; v ▸ V.agg _ _ _ _ _ (chEK a) b u
    ask := fun _ _ _ _ _ _ _ _ a b => V.ask _ () _ _ _ _ _ _ a (chEK b), serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil, mkBlk := fun _ _ _ => blkK }
theorem proveH {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) {x : PlanRec (coreAt o P Hs low ar)} {τ} (m : LedgerRules.Made E x τ) (q : ClReq0 Q x.req)
    {ch hs f d co z} (b : ClChain (c := coreEK o P em Hs e low ar full) Q ch) (g : (coreEK o P em Hs e low ar full).prove (keys (coreAt o P Hs low ar) E x.p) () ch x.plan x.sigs hs f d co = some z) :
    ((coreEK o P em Hs e low ar full).docPack z.1).Cl Q ∧ ClSteps (c := coreEK o P em Hs e low ar full) Q z.2.1 ∧ Doc.Cl Q .nil := proveK g fun _ g => proveE h (by
  obtain ⟨z, e1, _⟩ := Option.map_eq_some_iff.1 g
  have u := (S.prove x τ () _ [] f d co z m q cl_nil (chainS h (chEK b)) nofun e1).1
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, _, _, _, _, g, _⟩ := prove_inv e'
  exact (cl_body.1 (cl_pack.1 (g ▸ (u : (dPack y.1).Cl Q)) _ (.head _)).1).1) (fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _))) (fun on => nomatch hv.symm.trans on) g
theorem sealEK {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreEK o P em Hs e low ar full) E Q O :=
  have md := fun {x τ} => madeK (E := E) (X := extEK o P em Hs e low ar full) (x := x) (τ := τ)
  { S with
    part := fun _ _ _ _ _ _ _ _ _ _ => cl_nil, sign := fun _ _ _ => signE (em := em) (e := e) (low := low) (ar := ar) (full := full) (ride := true) h, made := fun _ τ m => S.made _ τ (md m)
    prove := fun _ _ _ _ _ _ _ _ _ m q _ b _ g => proveH h hv S (md m) q b g
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t; ⟨u.1, cl_auxK u.1 (h.co ..) x.p, fun _ _ _ _ =>
      ⟨jobE (em := em) (e := e) (low := low) (ar := ar) (full := full) (ride := true) (ss := x.sigs) h u.1 fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _)), nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun, store := fun _ a => liftEK (stepsE (S.store _ (chainS h (chEK a)))), post := postK' (postE' h), claims := fun k a => claimsK a (claimsE h k a)
    agg := fun _ _ _ _ _ _ b g => let ⟨_, u, v⟩ := aggK g; v ▸ aggE h b u, mkBlk := fun _ _ _ => blkK
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩, serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }
theorem own_K {l : List (Stp W)} {f y} (m : .own (.k f) y ∈ l.map liftK) : ∃ v, y = .k v ∧ .own f v ∈ l := by
  obtain ⟨s, q, e⟩ := List.mem_map.1 m; cases s <;> cases e; exact ⟨_, rfl, q⟩
theorem tab_notk {y : Ce W} {z f x} (m : z ∈ y.tab o) : z.1.at x ≠ .k f := fun q => not_k (((un_at x z.1).symm.trans (congrArg FactK.un q)) ▸ (of_mem_zip m).1 :)
def embEK : Emb (extEK o P em Hs e low ar full) where
  f x := .k (.v x)
  w l v := .k (.v l v)
  need a m q := by
    obtain ⟨_, b, k, _⟩ := appEK a
    exact Option.some.inj (ite' k).2 ▸ mem_append_left _ (mem_unS ((applyK (low := low) (ar := ar) (appV b).2).2 ▸ mem_blk m q) rfl)
  rel {_ y _} r := by rcases y with (_ | _ | _) | _ | _; exact ⟨_, _, rfl, r⟩; all_goals cases r
  doc a := cl_t1.1 a
  prove e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    rcases mem_append.1 m with m | m
    · obtain ⟨_, ⟨⟩, m⟩ := own_K m; exact ⟨_, _, _, y, e', (mem_filter.1 ‹_›).1⟩
    · obtain ⟨_, _, _, m, q⟩ := mem_own m; exact (tab_notk m (Step.own.inj q).1.symm).elim
  serve := nofun
  store m := by obtain ⟨_, _, q⟩ := own_K m; obtain ⟨_, _, e, _⟩ := mem_store.1 q; cases e
  agg e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, q⟩ := own_K m; exact agg_via e' q
  post := fun {op : OpK W} {prem : List (FactK W × WitE W)} _ _ _ (g : postK o P op prem = _) => by
    unfold postK at g; split at g
    · cases g
    · obtain ⟨⟨_, _⟩, q, ⟨⟩⟩ := Option.map_eq_some_iff.1 g
      obtain ⟨a, l, ⟨⟩⟩ := post_v q; exact ⟨a, l, .head _⟩
    · cases g
end LedgerRules.Safe.X
