import LedgerRules.EitherOrderHash
import LedgerRules.NodeAsCore
import LedgerRules.ProfilePostLaw
/-! Profile E is a core in the general sense: integrity and graft, the law of the batch's slot, wire forms, and what the games key and refee ask. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key LedgerRules.ChainCircuits.Laws List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W} {full ride : Bool} {D : List (Call W)}
section
variable (o P)
def sC (x : SPub W U) : List (Call W) := [(DomainTagNumber.es, [cv0 o (noM o x), x.m]), (DomainTagNumber.bl, [x.A, zero o, (val o).n x.k, x.Ap])]
def msgE (q : SReq W) : W := sOf o (q.hd.spub o P q.lo)
def sigE (q : SReq W) : List (Call W) := sigW o P q ++ sC o (q.hd.spub o P q.lo)
def lkE (look : FactE W → Option (WitE W)) : Look W
  | .s x => (look (.k (.s x))).bind fun | .l _ w _ _ => some (.s (dS o P x w)) | _ => none
  | f => (look (.k f)).bind fun | .k w => some w | _ => none
def wW : WitE W → WitW W | .k w => .k w | .l _ w _ _ => .l w (zero o) | .row a b => .row a b
end
def witE (N : SC o P Hs) : FactE W × WitE W → List (Call W)
  | (.k (.s x), .l _ w _ _) => callsL o P x w ++ sC o x
  | (.k f, .k w) => witC N (f, w)
  | _ => []
variable (o P em Hs e low ar full ride) in
def extE : Ext o P Hs := let c := coreE o P em Hs e low ar full ride
  { extK o P Hs low ar with
    Pack := c.Pack, Fact := c.Fact, Wit := c.Wit, Op := c.Op, dF := c.dF, docBlk := c.docBlk, docPack := c.docPack, docWit := c.docWit, docOp := c.docOp
    docFact := c.docFact, apply := c.apply, R := c.R, postF := c.postF, post := c.post, moves := c.moves, prove := c.prove, job := c.job, serve := c.serve
    store := c.store, rowKey := c.rowKey, absorb := c.absorb, packTxs := c.packTxs, claims := c.claims, agg := c.agg, mkBlk := c.mkBlk, bare := c.bare, msg := msgE o P, sigC := sigE o P
    sign := c.sign, lk := fun _ => lkE o P, wit := witE }
theorem extE_core : coreX (extE o P em Hs e low ar full ride) = coreE o P em Hs e low ar full ride := rfl
theorem ite' {α} {c} [Decidable c] {a : Option α} {b} (h : (if c then a else none) = some b) : c ∧ a = some b := Option.ite_none_right_eq_some.1 h
/-- s names the cell and the txid -/
theorem s_item (nc : NC o.H (zero o) D) {x y} (a : sC o x ⊆ D) (b : sC o y ⊆ D) (h : sOf o x = sOf o y) : itemS (val o) x = itemS (val o) y := by
  have u := (nc.args (a (.head _)) (b (.head _)) h).2; simp only [cons.injEq, and_true] at u
  have v := (nc.args (a (.tail _ (.head _))) (b (.tail _ (.head _))) u.1).2; simp only [cons.injEq, and_true, true_and] at v
  rw [itemS, itemS, u.2, v.1, v.2.1, v.2.2]
theorem appE {s b r} (h : (extE o P em Hs e low ar full ride).apply s b = some r) : ∃ y, (extV o P em Hs low ar).apply s b = some y ∧ (y.1, y.2.1.map .k, y.2.2) = r := Option.map_eq_some_iff.1 h
theorem likeE (a : Faithful o P Hs ar) : Like (extE o P em Hs e low ar full ride) where
  ar := a
  chs _ := (map_id _).symm
  apply h := by obtain ⟨_, a, rfl⟩ := appE h; exact (applyK (low := low) (ar := ar) (appV a).2).1
  moves _ _ _ := rfl
  sign h := by
    obtain ⟨⟨_, ss⟩, a, e⟩ := Option.map_eq_some_iff.1 h; cases e
    exact ⟨_, ss, a, fun y m => let ⟨z, m, e⟩ := mem_map.1 m; ⟨z, m, e ▸ rfl, fun _ => e ▸ rfl⟩⟩
  wd := fun {_ _ _ _ _ _ _ look} c L h t _ y my f mf => by
    obtain ⟨_, a, rfl⟩ := appE h
    have q : lkE o P look = lkW o P fun | .k f => (look (.k f)).map (wW o) | _ => none := funext fun f => by
      cases f <;> simp only [lkE, lkW] <;> generalize look (FactE.k _) = z <;> rcases z with _ | _ | _ | _ <;> rfl
    show Wd _ _ _ _ (lkE o P look) f
    rw [q]; refine (refine_W c (fun f mf => ?_) f mf).weak fun _ => Via.box ⟨fun au q p => (L.dev au q p).imp_right (·.imp_right fun u => (append_subset.1 u).1), L.tau⟩
    obtain ⟨w, g, sg, r, ok, cs⟩ := t _ (mem_map_of_mem ((applyK (low := low) (ar := ar) (appV a).2).2 ▸ mem_blk my mf))
    refine ⟨wW o w, congrArg (Option.map _) g, ?_⟩
    cases f <;> rcases w with (_ | _ | _) | _ | _ <;> try cases r
    · obtain ⟨_, _, u⟩ := Option.bind_eq_some_iff.1 r; exact ⟨sg, r, (Option.some.inj (ite' u).2) ▸ nofun, cs⟩
    · obtain ⟨u, v⟩ := ite' r; cases v
      refine ⟨_, if_pos u, fun z m n => ?_, (append_subset.1 cs).1⟩
      split at m; swap; · cases m
      cases mem_singleton.1 m
      obtain ⟨q, p, k⟩ := ok (_, sOf o _) (by rw [if_pos ‹_›]; exact .head _) n
      exact ⟨q, p, s_item c.nc (append_subset.1 cs).2 (append_subset.1 (L.dev _ q p).2.2).2 k⟩
    · exact ⟨_, rfl, nofun, cs⟩
/-! The slot: L's chain and the rows' chain end in one word, so they are one chain. -/
variable (o) in
def chainE : W → List (W × W) → List (Call W) | _, [] => [] | c, y :: l => (DomainTagNumber.bl, [c, y.1, y.2]) :: chainE (stpE o c y) l
variable (o) in
def postCE : FactE W × WitE W → List (Call W)
  | (.l _, .l x _ y ks) => (DomainTagNumber.bl, [x.A, x.m, (val o).n x.k, x.Ap]) :: chainE o (cv0 o x) (y :: ks)
  | (.row c _ _, .row a b) => [(DomainTagNumber.bl, [c, a, b])] | (.free c _ _, .row a b) => [(DomainTagNumber.bl, [c, a, o.H DomainTagNumber.tk [b]])] | _ => []
theorem chain_one (nc : NC o.H (zero o) D) {s} : ∀ (ks : List (W × W)) (cs c c') (a : List (FactE W × WitE W)), ks.length = cs.length → a.map (·.1) = frees s c' cs →
    (∀ x ∈ a, (RE o P Hs e x.1 x.2).isSome) → chainE o c ks ⊆ D → a.flatMap (postCE o) ⊆ D → cs.getLastD c' = ks.foldl (stpE o) c → c' = c
  | [], [], _, _, _, _, _, _, _, _, h => h
  | y :: ks, d :: cs, c, c', (_, w) :: a, l, f, r, u, v, h => by
    cases (cons.inj f).1
    have := chain_one nc ks cs _ d a (Nat.succ.inj l) (cons.inj f).2 (fun x m => r x (.tail _ m)) (cons_subset.1 u).2 (append_subset.1 v).2 (getLastD_cons ▸ h)
    obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 (r _ (.head _))
    cases w <;> try cases q
    exact (cons.inj (nc.args (v (.head _)) (u (.head _)) ((ite' q).1.symm.trans this)).2).1
theorem post_E (n : NumInj o) {op} {a : List (FactE W × WitE W)} {f} (nc : NC o.H (zero o) (op.elim (sC o ·.1) (fun _ => []) ++ a.flatMap (postCE o)))
    (hR : ∀ x ∈ a, (RE o P Hs e x.1 x.2).isSome) (hp : postFE o P e op (a.map (·.1)) = some f) :
    ∃ x s, postE o P e op a = some (f, x) ∧ RE o P Hs e f x = some s ∧ ∀ y ∈ s, ∃ z ∈ a, y ∈ (RE o P Hs e z.1 z.2).getD [] := by
  have hq := hp
  unfold postFE at hp; split at hp
  · next z =>
    obtain ⟨⟨l, g⟩, ⟨⟩⟩ := ite' hp
    obtain ⟨⟨_, w1⟩, a1, rfl, ⟨⟩, g1⟩ := map_eq_cons_iff.1 g
    obtain ⟨⟨_, w2⟩, a2, rfl, ⟨⟩, g2⟩ := map_eq_cons_iff.1 g1
    obtain ⟨_, r1⟩ := Option.isSome_iff_exists.1 (hR _ (.head _))
    obtain ⟨_, r2⟩ := Option.isSome_iff_exists.1 (hR _ (.tail _ (.head _)))
    cases w1 <;> try cases r1
    cases w2 <;> try cases r2
    rename_i x w y ks al tk
    obtain ⟨⟨k1, k2, k3, k4⟩, -⟩ := ite' r1
    have c := chain_one nc ks _ _ _ a2 (k2.trans l.symm) g2 (fun x m => hR x (.tail _ (.tail _ m))) (fun _ m => by simp [postCE, chainE, m]) (fun _ m => by simp [m]) k3
    have u := (nc.args (by simp [postCE]) (by simp [postCE, chainE]) ((ite' r2).1.symm.trans c)).2; simp only [cons.injEq, and_true] at u
    have v := (nc.args (by simp [sC, noM]) (by simp [postCE]) u.1).2; simp only [cons.injEq, and_true, noM] at v
    have ok : okL o P z.1 w = true := by
      rw [← k1]; obtain ⟨⟨_, _, _, _⟩, _⟩ := z; cases x; cases v.1; cases v.2.2.2; cases n.n v.2.2.1; rfl
    refine ⟨_, _, congrArg (Option.map _) hq, if_pos ok, fun y m => ⟨_, .tail _ (.head _), ?_⟩⟩
    split at m; swap; · cases m
    cases (ite' r2).2; rw [r2, u.2.2, k4 (Bool.and_eq_true_iff.1 ‹_›).1]; exact m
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
theorem cwI : Inj (dCw (W := W)) := fun (_, _, _) (_, _, _) => by inj [dCw, fact _ _]
theorem wireE (h : Wire (coreV o P em Hs low ar)) : Wire (coreE o P em Hs e low ar full ride) := by
  obtain ⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, _, a13, _⟩ := h
  have pr : Inj (dPr (W := W)) := dl_iff fun (_, _) (_, _) => by inj []
  refine ⟨a1, a2, fun (_, _) (_, _) e => Prod.ext (a3 _ _ (Doc.cons.inj e).1) ((dl_iff cwI _ _).1 (Doc.cons.inj e).2), a4, a5, fun x y => ?_, a7, a8, a9, a10, a11, fun x y => ?_, fun x y => ?_, fun _ _ _ _ _ => rfl⟩
  · cases x <;> cases y <;> simp only [coreE] <;> inj [dFE, fact _ _]
  · cases x <;> cases y <;> simp only [coreE] <;> inj [dWE, wit _ _, lw' _ _, fact _ _, pr _ _]
  · rcases x with x | x <;> rcases y with y | y <;> intro q <;> try cases (Doc.cons.inj q).1
    exacts [congrArg _ ((cwI _ _).1 (Doc.cons.inj (Doc.cons.inj q).2).1), congrArg _ (a13 _ _ (Doc.cons.inj (Doc.cons.inj q).2).1)]
/-! Closure. -/
theorem cl_ek {f} : (dFE (.k f)).Cl Q ↔ (dFact f).Cl Q := by unfold dFE; cl_simp
theorem cl_cw {z : CwE W} : (dCw z).Cl Q ↔ (dFact (.s z.1)).Cl Q ∧ Q z.2.1 ∧ ∀ x ∈ z.2.2, Q x := by unfold dCw; cl_simp
theorem cl_t1 {t} {d : Doc W} : (Doc.tup t [d]).Cl Q ↔ d.Cl Q := by cl_simp
theorem cl_pool {z : CwE W} (c : Q (cv0 o (noM o z.1))) (s : Q (sOf o z.1)) (a : (dCw z).Cl Q) : ∀ f ∈ poolE o z, (dFE f).Cl Q := by
  have : ∀ l c, Q c → (∀ x ∈ l, Q x) → Q (l.getLastD c) ∧ ∀ f ∈ frees (sOf o z.1) c l, (dFE f).Cl Q := fun l => by
    induction l with
    | nil => exact fun _ q _ => ⟨q, nofun⟩
    | cons d l ih => exact fun _ q u => have := ih d (u _ (.head _)) fun x m => u x (.tail _ m); ⟨by rw [getLastD_cons]; exact this.1, forall_mem_cons.2 ⟨by unfold dFE; cl_simp; exact ⟨q, u _ (.head _), s⟩, this.2⟩⟩
  have b := cl_cw.1 a; have := this _ _ b.2.1 b.2.2
  exact forall_mem_cons.2 ⟨cl_t1.2 (cl_w.2 this.1), forall_mem_cons.2 ⟨by unfold dFE; cl_simp; exact ⟨c, b.2.1, s⟩, this.2⟩⟩
theorem mem_steps {y : Ce W} {s} (m : s ∈ y.steps o) : (∃ z ∈ y.tab o, s = .own z.1 z.2) ∨ s = .via (.inl (y.cw o)) (poolE o (y.cw o)) :=
  (mem_append.1 m).imp (fun m => let ⟨z, a, b⟩ := mem_map.1 m; ⟨z, a, b.symm⟩) mem_singleton.1
theorem stepsE {st} (a : ClSteps (c := coreAt o P Hs low ar) Q st) : ClSteps (c := coreE o P em Hs e low ar full ride) Q (st.map liftE) :=
  forall_mem_map.2 fun s m => by have := a s m; cases s; exact cl_ek.2 this; exact cl_t1.2 this
theorem ride_cl {ks : List (Pack W × List (CwE W))} {l : List W} (a : ∀ k ∈ ks, (dl dCw k.2).Cl Q) :
    (dl dCw (if ride then l.flatMap fun m => ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups else [])).Cl Q := cl_dl.2 fun y m => by
  cases ride; · cases m
  obtain ⟨_, _, m⟩ := mem_flatMap.1 m
  obtain ⟨k, m, q⟩ := mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 m)).1
  exact cl_dl.1 (a k m) y q
theorem fstE {ks} (a : ClPacks (c := coreE o P em Hs e low ar full ride) Q ks) : ClPacks (c := coreV o P em Hs low ar) Q (ks.map (·.1)) := forall_mem_map.2 fun k m => (cl_cons.1 (a k m)).1
theorem not_k {z : CwE W} {f} : .k f ∉ poolE o z := by
  have : ∀ l s c, FactE.k f ∉ frees s c l := fun l => by induction l <;> simp [frees, *]
  simp [poolE, this]
theorem own_E {l : List (Stp W)} {f y} (m : .own (.k f) y ∈ l.map liftE) : ∃ v, y = .k v ∧ .own f v ∈ l := by
  obtain ⟨s, q, e⟩ := List.mem_map.1 m; cases s <;> cases e; exact ⟨_, rfl, q⟩
def embE : Emb (extE o P em Hs e low ar full ride) where
  f x := .k (.v x)
  w l v := .k (.v l v)
  need a m q := by obtain ⟨_, b, rfl⟩ := appE a; exact mem_map_of_mem ((applyK (low := low) (ar := ar) (appV b).2).2 ▸ mem_blk m q)
  rel {_ y _} r := by rcases y with (_ | _ | _) | _ | _; exact ⟨_, _, rfl, r⟩; all_goals cases r
  doc a := cl_t1.1 a
  prove e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    rcases mem_append.1 m with m | m
    · obtain ⟨_, ⟨⟩, m⟩ := own_E m; exact ⟨_, _, _, y, e', (mem_filter.1 ‹_›).1⟩
    · obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨⟨_, _⟩, m, ⟨⟩⟩ | ⟨⟨⟩⟩ := mem_steps m; exact (not_k (of_mem_zip m).1).elim
  serve := nofun
  store m := by obtain ⟨_, _, q⟩ := own_E m; obtain ⟨_, _, e, _⟩ := mem_store.1 q; cases e
  agg e m := by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, q⟩ := own_E m; exact agg_via e' q
  post := fun {op : OpE W} {prem : List (FactE W × WitE W)} _ _ _ (g : postE o P e op prem = _) => by
    unfold postE at g; split at g
    · obtain ⟨_, q, u⟩ := Option.map_eq_some_iff.1 g
      rw [(Prod.mk.inj u).1] at q; cases (ite' q).2
    · obtain ⟨⟨_, _⟩, q, ⟨⟩⟩ := Option.map_eq_some_iff.1 g
      obtain ⟨a, l, ⟨⟩⟩ := post_v q; exact ⟨a, l, .head _⟩
    · cases g
variable (h : Open o P Hs Q)
include h
theorem signE {sd s z} (g : (coreE o P em Hs e low ar full ride).sign sd s = some z) : ClSigs Q z.2 := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 g
  exact forall_mem_map.2 fun y m => ⟨(h.sign (low := low) (ar := ar) e' y m).1, h.hash⟩
theorem proveE {ks dk ch pl ss hs f d co z} (a : (dHd pl.q.hd).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) (v : P.vt.on = true → (dPlan pl).Cl Q)
    (g : (coreE o P em Hs e low ar full ride).prove ks dk ch pl ss hs f d co = some z) :
    ((coreE o P em Hs e low ar full ride).docPack z.1).Cl Q ∧ ClSteps (c := coreE o P em Hs e low ar full ride) Q z.2.1 ∧ Doc.Cl Q .nil := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 g
  obtain ⟨u, v, w⟩ := h.proveC (low := low) (ar := ar) (dk := dk) (ss := ss) (hs := []) (co := co) a hk v e'
  have t : ∀ l c, ∀ x ∈ cws o c l, Q x := fun l => by induction l with | nil => exact fun _ => nofun | cons _ _ ih => exact fun _ => forall_mem_cons.2 ⟨h.hash, ih _⟩
  have c : ∀ y ∈ Plan.chains o P e pl, (dCw (y.cw o)).Cl Q := forall_mem_map.2 fun y m => cl_cw.2 ⟨links1 h a y m, h.hash, t _ _⟩
  refine ⟨cl_cons.2 ⟨(cl_S h).2 u, cl_dl.2 (forall_mem_map.2 c)⟩, forall_mem_append.2 ⟨stepsE fun s m => v s (mem_filter.1 m).1, fun s m => ?_⟩, w⟩
  obtain ⟨y, my, q⟩ := mem_flatMap.1 m
  obtain ⟨⟨_, _⟩, q', rfl⟩ | rfl := mem_steps q
  exacts [cl_pool h.hash h.hash (c y my) _ (of_mem_zip q').1, cl_t1.2 (c y my)]
theorem postE' (op : OpE W) (ps : List (FactE W)) (f) (a : ((coreE o P em Hs e low ar full ride).docOp op).Cl Q) (c : ∀ f ∈ ps, (dFE f).Cl Q)
    (g : postFE o P e op ps = some f) : (dFE f).Cl Q := by
  unfold postFE at g; split at g
  · cases (ite' g).2; exact cl_ek.2 (cl_cw.1 (cl_t1.1 a)).1
  · obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 g
    exact cl_ek.2 (h.post (cl_w.1 (cl_cons.1 (cl_t1.1 a)).1) (forall_mem_singleton.2 (cl_ek.1 (c _ (.head _)))) e')
  · cases g
theorem claimsE (k) (a : ((coreE o P em Hs e low ar full ride).docPack k).Cl Q) : ClFacts Q ((coreE o P em Hs e low ar full ride).claims k).1 :=
  forall_mem_append.2 ⟨forall_mem_map.2 fun f m => cl_ek.2 (claimsV (low := low) (ar := ar) h.z (h.claims ((cl_S h).1 (cl_cons.1 a).1)) f m), fun f m =>
    let ⟨y, m, q⟩ := mem_flatMap.1 m; cl_pool h.hash h.hash (cl_dl.1 (cl_cons.1 a).2 y m) f q⟩
theorem jobE {ks ch pl ss f d} (a : (dPlan pl).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) : ((coreE o P em Hs e low ar full ride).job ks ch pl ss f d).1.Cl Q := by
  refine cl_cons.2 ⟨h.jobC (low := low) (ar := ar) (ss := ss) a hk, cl_ite (cl_dl.2 (forall_mem_map.2 fun y m => ?_)) cl_nil⟩
  have u := cl_fs.1 (links1 h (cl_sreq (cl_plan.1 a).2.1).1 y m)
  simp only [Ce.wit, dWE, dPr, map_map, forall_mem_map]; cl_simp; simp only [forall_mem_map]
  exact ⟨⟨cl_fs.2 ⟨u.1, h.z, u.2.2⟩, (cl_cons.1 (links h a y m)).1, ⟨h.co .., q_ite (cl_plan.1 a).2.2.1.1 h.hash⟩, fun _ _ => ⟨h.co .., h.hash⟩⟩, fun _ _ => ⟨h.co .., h.co ..⟩, h.co .., u.2.1⟩
theorem aggE {ch op ks co z} (a : ClPacks (c := coreE o P em Hs e low ar full ride) Q ks) (g : (coreE o P em Hs e low ar full ride).agg ch op ks co = some z) :
    ((coreE o P em Hs e low ar full ride).docPack z.1).Cl Q := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 g
  exact cl_cons.2 ⟨aggS (low := low) (ar := ar) (co := co) h (fstE a) e', ride_cl fun k m => (cl_cons.1 (a k m)).2⟩
theorem dutyE (D : Duty (coreAt o P Hs low ar) E Q) : Duty (coreE o P em Hs e low ar full ride) E Q :=
  have nk := fun p j => cl_ws.1 (D.pak (p, j)) _ (.tail _ (.head _)); have V := dutyV (em := em) h.z (dutyS h D)
  { V with
    sign := fun _ _ _ _ => signE h, post := postE' h, claims := claimsE h, agg := fun _ _ _ _ _ _ => aggE h
    prove := fun p _ _ _ _ _ _ _ _ _ _ _ a _ _ => proveE h (cl_sreq (cl_plan.1 a).2.1).1 (nk p) fun _ => a
    job := fun p _ _ _ _ _ _ a _ => ⟨jobE h a (nk p), nofun⟩
    mkBlk := fun ch _ a b => V.mkBlk ch _ a (fstE b)
    serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil }
theorem sealE {O} (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreE o P em Hs e low ar full ride) E Q O :=
  have md := fun {x τ} => madeK (E := E) (X := extE o P em Hs e low ar full ride) (x := x) (τ := τ)
  have V := sealV (em := em) h hv S; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  have nk := fun p j => cl_ws.1 (S.pak (p, j)) _ (.tail _ (.head _))
  { V with
    sign := fun _ _ _ => signE h, post := postE' h, claims := claimsE h, agg := fun _ _ _ _ _ _ => aggE h
    made := fun _ τ m => S.made _ τ (md m)
    prove := fun x τ dk ch _ f d co _ m q _ b _ g => proveE h (by
      obtain ⟨z, e1, _⟩ := Option.map_eq_some_iff.1 g
      have u := (S.prove _ τ dk ch [] f d co z (md m) q cl_nil (c b) nofun e1).1
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, _, _, _, _, g, _⟩ := prove_inv e'
      exact (cl_body.1 (cl_pack.1 (g ▸ (u : (dPack y.1).Cl Q)) _ (.head _)).1).1) (nk x.p) (fun on => nomatch hv.symm.trans on) g
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t; ⟨u.1, u.2.1, fun _ _ _ _ => ⟨jobE h u.1 (nk x.p), nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun, store := fun ch a => stepsE (S.store ch (c a))
    mkBlk := fun ch _ a b => V.mkBlk ch _ a (fstE b), absorb := fun _ _ _ _ _ _ _ => cl_nil, serve := fun _ _ _ _ _ _ e => nomatch e }
end LedgerRules.Safe.X
