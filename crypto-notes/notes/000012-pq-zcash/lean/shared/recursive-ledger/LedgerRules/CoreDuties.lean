import LedgerRules.CoreRefeeKey
import LedgerRules.ServiceCoreKind
import LedgerRules.ProfileBoxPrune
/-! A core: what it owes integrity, liveness and the closure games. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X.SignedPlans
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key LedgerRules.ChainCircuits.Laws List
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {full : Bool} {Q : W → Prop} {E : Env W}
def witB (N : SC o P Hs) : FactW W × WitW W → List (Call W)
  | (.k f, .k w) => witC N (f, w)
  | (.l x _, .l w t) => shC o w.au t (noM o x) :: callsL o P x w
  | (.row x _, .row k t) => [shC o k t (noM o x)]
  | _ => []
variable (o P em Hs low ar full) in
def extB : Ext o P Hs := let c := coreB0 o P em Hs low ar full
  { extL o P em Hs low ar with
    Fact := c.Fact, Wit := c.Wit, Op := c.Op, dF := c.dF, docWit := c.docWit, docOp := c.docOp, docFact := c.docFact, apply := c.apply, R := c.R, postF := c.postF
    post := c.post, moves := c.moves, sign := (coreW o P Hs low ar full).sign, prove := c.prove, job := c.job, serve := c.serve, store := c.store, rowKey := c.rowKey
    absorb := c.absorb, claims := c.claims, agg := c.agg, lk := fun b l => lkW o P (unkey (List.flatMap (Pack.factsB o P) b) l), msg := msgW o P, sigC := sigW o P
    wit := witB, bare := c.bare, rq := ⟨c.SReq, (·.1), (c.sreq · 0), c.docSReq, fun _ => rfl⟩ }
theorem extB_core : coreX (extB o P em Hs low ar full) = coreB o P em Hs low ar full := rfl
theorem appB {s b r} (h : (extB o P em Hs low ar full).apply s b = some r) : ∃ y, (extV o P em Hs low ar).apply s b = some y ∧
    (y.1, List.flatMap (Pack.factsB o P) b, y.2.2) = r := Option.map_eq_some_iff.1 h
omit [SvOrd] in
theorem mem_fB {b : Blk W} {g} : g ∈ b.flatMap (Pack.factsB o P) ↔ ∃ y ∈ b.flatten, ∃ f ∈ y.1.facts o P y.2.2, g ∈ expB o y.1 f := by
  simp only [Pack.factsB, mem_flatMap, mem_flatten]
  exact ⟨fun ⟨k, a, y, b, c⟩ => ⟨y, ⟨k, a, b⟩, c⟩, fun ⟨y, ⟨k, a, b⟩, c⟩ => ⟨k, a, y, b, c⟩⟩
theorem likeB (a : Faithful o P Hs ar) : Like (extB o P em Hs low ar full) where
  ar := a
  chs _ := (map_id _).symm
  apply h := by obtain ⟨_, a, rfl⟩ := appB h; exact (applyK (low := low) (ar := ar) (appV a).2).1
  moves _ _ _ := rfl
  sign := (likeW (low := low) a full false).sign
  wd := fun {_ _ _ _ _ b _ look} c L h t _ y my f mf => by
    obtain ⟨_, a, rfl⟩ := appB h
    refine (refine_W c (fun f mf => ?_) f mf).weak fun _ => Via.box L
    have k := fun g m => mem_fB (g := g).2 ⟨y, my, f, mf, m⟩
    cases f with
    | s x =>
      obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun | .l y _ => y == x | _ => false).2 ⟨_, k _ (.head _), by simp⟩)
      have q := find?_some e; have m := mem_of_find?_eq_some e
      split at q; rotate_left; · cases q
      cases beq_iff_eq.1 q
      obtain ⟨w, e1, _, r1, _, c1⟩ := t _ m
      obtain ⟨z, mz, g, mg, u⟩ := mem_fB.1 m
      obtain ⟨w', _, _, r2, ok, c2⟩ := t (.row x ‹W›) (mem_fB.2 ⟨z, mz, g, mg, by cases g <;> simp_all [expB]⟩)
      refine ⟨w, by simp only [unkey]; erw [e]; exact e1, ?_⟩
      cases w <;> try cases r1
      cases w' <;> try cases r2
      obtain ⟨u1, -⟩ := Option.ite_none_right_eq_some.1 r1; obtain ⟨u2, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 r2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at u1 u2
      refine ⟨_, if_pos u1.1, fun z m => ?_, (cons_subset.1 c1).2⟩
      split at m; swap; · cases m
      next h =>
      rw [mem_singleton.1 m, (cons.inj (c.nc.args (c1 (.head _)) (c2 (.head _)) ((u1.2.resolve_left (by simp [(Bool.and_eq_true_iff.1 h).1])).symm.trans u2)).2).1]
      exact ok _ (.head _)
    | _ =>
      obtain ⟨w, e, s, r, g⟩ := t _ (k _ (.head _))
      cases w <;> try cases r
      all_goals exact ⟨_, e, _, by first | exact r | rfl, g⟩
theorem post_B {op} {a : List (FactW W × WitW W)} {f} (hR : ∀ x ∈ a, (RB o P Hs x.1 x.2).isSome) (hp : postFB o P op (a.map (·.1)) = some f) :
    ∃ x s, postB o P op a = some (f, x) ∧ RB o P Hs f x = some s ∧ ∀ y ∈ s, ∃ z ∈ a, y ∈ (RB o P Hs z.1 z.2).getD [] := by
  unfold postFB at hp; split at hp
  · next e =>
    obtain ⟨⟨_, w⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e
    cases hp
    obtain ⟨s, r⟩ := Option.isSome_iff_exists.1 (hR _ (.head _))
    cases w <;> try cases r
    exact ⟨_, s, rfl, r, fun z m => ⟨_, .head _, by erw [r]; exact m⟩⟩
  · cases hp
  · unfold postFW at hp; split at hp
    · contradiction
    · next y g q e0 =>
      cases q
      obtain ⟨⟨_, w⟩, rfl, ⟨⟩⟩ := map_eq_singleton_iff.1 e0
      obtain ⟨f', k, rfl⟩ := Option.map_eq_some_iff.1 hp
      have r := hR _ (.head _)
      cases w <;> try cases r
      obtain ⟨x, s, p, q, u⟩ := core_post o P Hs (fun _ => 0) (arch o P Hs) _ [(_, _)] f' (forall_mem_singleton.2 r) k
      exact ⟨.k x, s, congrArg (Option.map _) p, q, fun z m => let ⟨_, a, b⟩ := u z m; ⟨_, .head _, by cases mem_singleton.1 a; exact b⟩⟩
    · cases hp
theorem wireB (h : Wire (coreAt o P Hs low ar)) : Wire (coreB o P em Hs low ar full) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14⟩ := wireL (em := em) (wireV (wireS h))
  refine ⟨a1, a2, a3, a4, a5, fun x y e => ?_, a7, a8, fun _ _ e => Prod.ext (a9 _ _ (Doc.cons.inj e).1) ((ws _ _).1 (Doc.cons.inj e).2), a10, a11,
    (wireW h full false).2.2.2.2.2.2.2.2.2.2.2.1, fun x y e => ?_, fun ch x y co e => Prod.ext (congrArg (List.map stepB) (congrArg Prod.fst (a14 ch x y co e))) rfl⟩
  · have n : ∀ {x v y u}, Doc.list [dFact (.s x), .w v] = Doc.list [dFact (W := W) (.s y), .w u] → x = y ∧ v = u := fun e =>
      ⟨Fact.s.inj (a6 _ _ (Doc.cons.inj e).1), Doc.w.inj (Doc.cons.inj (Doc.cons.inj e).2).1⟩
    rcases x with (_ | _ | _) | _ | _ <;> rcases y with (_ | _ | _) | _ | _ <;> first
      | exact congrArg _ (a6 _ _ e) | (obtain ⟨rfl, rfl⟩ := n (Doc.cons.inj e).2; rfl) | exact absurd (Doc.n.inj (Doc.cons.inj e).1) (by decide)
  · cases x <;> cases y <;> first | exact congrArg _ (a13 _ _ e) | cases e
    rfl
omit [SvOrd] in
theorem own_B {l : List (Stp W)} {f y} (m : .own (.k f) y ∈ l.map stepB) : ∃ v, y = .k v ∧ .own f v ∈ l := by
  obtain ⟨s, q, e⟩ := List.mem_map.1 m; cases s <;> cases e; exact ⟨_, rfl, q⟩
def embB : Emb (extB o P em Hs low ar full) where
  f x := .k (.v x)
  w l v := .k (.v l v)
  need a m q := by obtain ⟨_, b, rfl⟩ := appB a; exact mem_fB.2 ⟨_, m, _, q, .head _⟩
  rel {_ y _} r := by rcases y with (_ | _ | _) | _ | _; exact ⟨_, _, rfl, r⟩; all_goals cases r
  doc a := cl_tup.1 a _ (.head _)
  prove e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    rcases List.mem_append.1 m with m | m
    · obtain ⟨_, ⟨⟩, m⟩ := own_B m; exact ⟨_, _, _, y, e', (List.mem_filter.1 ‹_›).1⟩
    · obtain ⟨_, m, q⟩ := mem_map.1 m; obtain ⟨_, _, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ := mem_flatMap.1 m <;> cases q
  serve m := by obtain ⟨_, _, q⟩ := own_B m; obtain ⟨_, _, e, _⟩ := mem_store.1 (serve_sub (em := em) (low := low) (co := fun _ => zero o) q); cases e
  store m := by obtain ⟨_, _, q⟩ := own_B m; obtain ⟨_, _, e, _⟩ := mem_store.1 q; cases e
  agg e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, q⟩ := own_B m; exact agg_via e' q
  post := fun {op : OpB W} {prem : List (FactW W × WitW W)} _ _ _ (e : postB o P op prem = _) => by
    unfold postB at e; split at e
    · cases e
    · cases e
    · exact (embW (low := low) (ar := ar) full false).post e
omit [SvOrd]
theorem cl_B {x v} : ((dFB (.l x v)).Cl Q ↔ (dFact (.s x)).Cl Q ∧ Q v) ∧ ((dFB (.row x v)).Cl Q ↔ (dFact (.s x)).Cl Q ∧ Q v) := by
  unfold dFB; constructor <;> cl_simp
theorem fin_hd {p : Plan W} (z : Q (zero o)) (g : ∀ y ∈ p.links o P, Q (ccw o y)) (a : (dHd p.q.hd).Cl Q) : (dHd (p.fin o P).q.hd).Cl Q :=
  cl_hd.2 ⟨(cl_hd.1 a).1, (cl_hd.1 a).2.1, forall_mem_append.2 ⟨(cl_hd.1 a).2.2, forall_mem_map.2 fun j _ => by
    cases e : ((p.links o P).map (ccw o))[j]? with
    | none => exact z
    | some v => exact forall_mem_map.2 g v (mem_of_getElem? e)⟩⟩
theorem fin_cl {p : Plan W} (z : Q (zero o)) (g : ∀ y ∈ p.links o P, Q (ccw o y)) (a : (dPlan p).Cl Q) : (dPlan (p.fin o P)).Cl Q :=
  have b := cl_plan.1 a; cl_plan.2 ⟨b.1, cl_cons.2 ⟨fin_hd z g (cl_cons.1 b.2.1).1, (cl_cons.1 b.2.1).2⟩, b.2.2⟩
variable [SvOrd]
theorem stepsB {st} (a : ClSteps (c := coreAt o P Hs low ar) Q st) : ClSteps (c := coreB o P em Hs low ar full) Q (st.map stepB) :=
  forall_mem_map.2 fun s m => by have := a s m; cases s <;> exact this
theorem rowsCl {l : List (SPub W U × LW W U Bool × W × W)} (g : ∀ y ∈ l, (dFact (.s y.1)).Cl Q ∧ Q (ccw o y)) :
    ClSteps (c := coreB o P em Hs low ar full) Q ((l.flatMap (rowsB o)).map fun z => .own z.1 z.2) :=
  forall_mem_map.2 (forall_mem_flatMap.2 fun y m => forall_mem_cons.2 ⟨cl_B.1.2 (g y m), forall_mem_singleton.2 (cl_B.2.2 (g y m))⟩)
theorem postCl (V : ∀ y f g, ((coreAt o P Hs low ar).docOp y).Cl Q → (dFact f).Cl Q → postF o P y [f] = some g → (dFact g).Cl Q) (op : OpB W) (ps : List (FactW W)) (f)
    (a : ((coreB o P em Hs low ar full).docOp op).Cl Q) (c : ∀ f ∈ ps, (dFB f).Cl Q) (e : postFB o P op ps = some f) : (dFB f).Cl Q := by
  unfold postFB at e; split at e
  · cases e; have := cl_B.1.1 (c _ (.head _)); have u := cl_fs.1 this.1
    exact cl_B.1.2 ⟨cl_fs.2 ⟨u.1, cl_w.1 a, u.2.2⟩, this.2⟩
  · cases e
  · unfold postFW at e; split at e
    · contradiction
    · next q => cases q; obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact V _ _ _ a (c _ (.head _)) e'
    · cases e
theorem claimsB (z : Q (zero o)) {k : Pack W} (a : (dPackS o P k).Cl Q) (V : ClFacts (c := coreL o P em Hs low ar) Q ((coreL o P em Hs low ar).claims k).1) :
    ClFacts Q ((coreB o P em Hs low ar full).claims k).1 := fun g m => by
  by_cases d : Pack.door o P em k = true
  · obtain ⟨y, my, q⟩ := mem_flatMap.1 ((Perm.of_eq (if_pos d)).subset m)
    obtain ⟨f, mf, q⟩ := mem_flatMap.1 q
    have u := V f ((Perm.of_eq (if_pos d)).symm.subset (mem_flatMap.2 ⟨y, my, mf⟩))
    cases f with
    | s x =>
      have v : Q (y.1.toHd.cc.getD x.k.toNat (zero o)) := by
        rw [getD_eq_getElem?_getD]
        cases e : y.1.toHd.cc[x.k.toNat]? with
        | none => exact z
        | some v => exact (cl_hd.1 (cl_body.1 (cl_cons.1 (cl_cons.1 (cl_map.1 a y my)).2).1).1).2.2 v (mem_of_mem_drop (mem_of_getElem? e))
      rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      exacts [cl_B.1.2 ⟨u, v⟩, cl_B.2.2 ⟨u, v⟩]
    | _ => cases mem_singleton.1 q; exact u
  · cases mem_singleton.1 ((Perm.of_eq (if_neg d)).subset m); exact cl_no z
theorem reqCl {p : Plan W} (a : (dPlan p).Cl Q) (th : ∀ c ∈ p.q.cells, Q (o.H DomainTagNumber.co [p.tmp, c.z])) (i) :
    ((coreB0 o P em Hs low ar full).docSReq ((coreB0 o P em Hs low ar full).sreq p i)).Cl Q :=
  cl_cons.2 ⟨(cl_plan.1 a).2.1, cl_ws.2 (forall_mem_cons.2 ⟨(cl_plan.1 a).2.2.1.1, forall_mem_map.2 fun c m => th c (mem_of_mem_take m)⟩)⟩
end LedgerRules.Safe.X.SignedPlans
