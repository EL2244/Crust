import LedgerRules.WirePrune
import LedgerRules.WireCanon
import LedgerRules.ProfileGamesLemmas
import LedgerRules.EitherOrderLiveness
/-! The node under profile E: closed sets; games deleg, canon, prune. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ProfileNodeGames
open Safe List
open Safe.X (Ext coreX extE cl_ek cl_cw cl_t1 cl_pool mem_steps stepsE ride_cl fstE ite')
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {cap : Option Nat} {nr : Nat} {full ride : Bool} {Q : W → Prop} {E : Env W} {mde : Mode}
open PoolPackProfiles (mem_ite_or ite_ind duty_prof Up up_sortOn)
variable (o P em Hs nr low full ride cap) in
abbrev cQ : Core W := coreX ((extE o P em Hs nr low (arch o P Hs) full ride).prof cap)
variable {w : World (cQ o P em Hs low cap nr full ride)} {Gh G : Ghost (cQ o P em Hs low cap nr full ride)}
theorem itemQ (c : Closed o Q) {x} (h : DQ Q (dFact (.s x))) : Q (itemS (val o) x) := by
  simp only [dFact, dq_tup, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dq_ws] at h
  exact c.H _ _ (by simp [AllQ, h, c.n])
theorem linksQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) : ∀ y ∈ p.links o P,
    DQ Q (dFact (.s y.1)) ∧ DQ Q (dL y.2.1) ∧ Q y.2.2.1 ∧ Q y.2.2.2 ∧ Q y.1.m ∧ Q (vkL o y) := fun y m => by
  obtain ⟨⟨⟨x, z⟩, i⟩, m', rfl⟩ := mem_map.1 m
  obtain ⟨_, q, ⟨au, tm⟩, _⟩ := dq_plan.1 a
  obtain ⟨m1, m2⟩ := of_mem_zip (fst_mem_of_mem_zipIdx m')
  have c1 := q.req.2 x m1; have c2 := q.req.2 z ((mem_append.1 m2).elim mem_of_mem_take id)
  have r1 := fun lo hi => (c.rest (P := P) (c.link vp c1 au lo hi).2).1; have r2 := fun lo hi => (c.rest (P := P) (c.link vp c2 au lo hi).2).1
  have c1 := dq_cell.1 c1; have c2 := dq_cell.1 c2
  have th := c.h2 (t := DomainTagNumber.co) tm c1.2.2.1.1
  have s := c.sfact (P := P) q.req.1 (p.q.lo + i)
  have ky : Q (if i = 0 then p.au else box.au o (o.H DomainTagNumber.co [p.tmp, x.z])) := by
    split; exact au; exact c.H _ _ (forall_mem_singleton.2 (c.H _ _ (forall_mem_singleton.2 th)))
  exact ⟨s, by simpa [dL, au, r1, r2, c1.2.2.1.1, c2.2.2.1.1] using ⟨c1.2.1, c2.2.1⟩, th, ky, c.m q.req.1,
    c.H _ _ (forall_mem_cons.2 ⟨ky, forall_mem_cons.2 ⟨th, forall_mem_singleton.2 (itemQ c s)⟩⟩)⟩
theorem sQ (c : Closed o Q) {x} (h : DQ Q (dFact (.s x))) : Q (cv0 o (noM o x)) ∧ Q (sOf o x) ∧ DQ Q (dFact (.s (noM o x))) :=
  have h := Key.cl_fs.1 h; have z : Q (zero o) := c.num _
  have a : Q (cv0 o (noM o x)) := c.H _ _ (by simp [AllQ, noM, h, z, c.n]); ⟨a, c.h2 a h.2.1, Key.cl_fs.2 ⟨h.1, z, h.2.2⟩⟩
theorem poolQ (c : Closed o Q) {z} (h : DQ Q (dCw z)) : ∀ f ∈ poolE o z, DQ Q (dFE f) := have s := sQ c (cl_cw.1 h).1; cl_pool s.1 s.2.1 h
theorem cwQ (c : Closed o Q) {y : Ce W} (x : DQ Q (dFact (.s y.x))) (l : DQ Q (dL y.w)) (a : ∀ u ∈ y.y :: y.as, Q u.1 ∧ Q u.2) : DQ Q (dCw (y.cw o)) ∧ ∀ z ∈ y.tab o, DQ Q (dWE z.2) := by
  have k : ∀ u : W × W, Q u.1 ∧ Q u.2 → Q (keyE o u).1 ∧ Q (keyE o u).2 := fun u q => ⟨q.1, c.H _ _ (forall_mem_singleton.2 q.2)⟩
  have s : ∀ d (u : W × W), Q d → Q u.1 ∧ Q u.2 → Q (stpE o d u) := fun d u p q => c.H _ _ (by simp [AllQ, p, q])
  have t : ∀ l d, Q d → (∀ u ∈ l, Q u.1 ∧ Q u.2) → ∀ x ∈ cws o d l, Q x := fun l => by
    induction l with
    | nil => exact fun _ _ _ => nofun
    | cons u l ih => exact fun d p q => have := s d _ p (k u (q u (.head _))); forall_mem_cons.2 ⟨this, ih _ this fun u m => q u (.tail _ m)⟩
  have c1 := s _ _ (sQ c x).1 (a _ (.head _))
  refine ⟨cl_cw.2 ⟨x, c1, t _ _ c1 fun u m => a u (.tail _ m)⟩, fun ⟨_, _⟩ m => (forall_mem_cons (p := fun v => DQ Q (dWE v))).2 ⟨?_, forall_mem_map.2 fun u m => by simp [dWE, a u m]⟩ _ (of_mem_zip m).2⟩
  exact dq_tup.2 (forall_mem_cons.2 ⟨(sQ c x).2.2, forall_mem_cons.2 ⟨l, forall_mem_singleton.2 (dq_dl.2 (forall_mem_cons.2 ⟨by simp [a _ (.head _)], forall_mem_map.2 fun u m => by simp [k u (a u (.tail _ m))]⟩))⟩⟩)
theorem chainsQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) : ∀ y ∈ p.chains o P nr, (DQ Q (dCw (y.cw o)) ∧ ∀ z ∈ y.tab o, DQ Q (dWE z.2)) ∧
    DQ Q (.list [dWE (y.wit o), dPr y.as, .ws [coE o p.tmp y.x 2 0, y.x.m]]) := forall_mem_map.2 fun y m => by
  have q := linksQ c vp a y m
  obtain ⟨_, _, ⟨au, tm⟩, _⟩ := dq_plan.1 a
  have co : ∀ a n, Q (coE o p.tmp y.1 a n) := fun _ _ => c.h2 tm (c.H _ _ (by simp [AllQ, (sQ c q.1).1, c.num]))
  refine (fun u => ⟨u, dq_list.2 (forall_mem_cons.2 ⟨u.2 _ (.head _), forall_mem_cons.2 ⟨dq_dl.2 (forall_mem_map.2 fun _ _ => by simp [co]), by simp [co, q]⟩⟩)⟩) (cwQ c q.1 q.2.1 (forall_mem_cons.2 ⟨⟨co .., ?_⟩, forall_mem_map.2 fun _ _ => ⟨co .., co ..⟩⟩))
  dsimp only; split; exact au; exact c.H _ _ (forall_mem_singleton.2 (c.H _ _ (forall_mem_singleton.2 (co ..))))
theorem extraQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) :
    DQ Q (if full then dl (fun y => .list [dWE (y.wit o), dPr y.as, .ws [coE o p.tmp y.x 2 0, y.x.m]]) (p.chains o P nr) else .nil) := cl_ite (dq_dl.2 fun y m => (chainsQ c vp a y m).2) dq_nil
theorem dutyE (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (coreE o P em Hs nr low (arch o P Hs) full ride) E Q :=
  have d : Duty (coreV o P em Hs low (arch o P Hs)) E Q := Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law)
  { d with
    sign := fun p s z a e => by
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact forall_mem_map.2 fun u m => ⟨(d.sign p s y a e' u m).1, (sQ k.good (k.good.sfact (DQ.req a).1 _)).2.1⟩
    prove := fun p dk l x ss hs f dp t z a b c e g u => by
      obtain ⟨y, u', rfl⟩ := Option.map_eq_some_iff.1 u
      obtain ⟨r1, r2, r3⟩ := d.prove p dk l x ss [] f dp t y a b c e nofun u'
      have q := fun y m => (chainsQ (nr := nr) k.good vp c y m).1.1
      refine ⟨dq_cons.2 ⟨r1, dq_dl.2 (forall_mem_map.2 q)⟩, forall_mem_append.2 ⟨stepsE (steps% fun s m => r2 s (mem_filter.1 m).1), fun s m => ?_⟩, r3⟩
      obtain ⟨y, my, v⟩ := mem_flatMap.1 m
      obtain ⟨⟨_, _⟩, v', rfl⟩ | rfl := mem_steps v
      exacts [poolQ k.good (q y my) _ (of_mem_zip v').1, cl_t1.2 (q y my)]
    post := fun (op : OpE W) (ps : List (FactE W)) f a c (e : postFE o P nr op ps = some f) => by
      unfold postFE at e; split at e
      · cases (ite' e).2; exact cl_ek.2 (cl_cw.1 (cl_t1.1 a)).1
      · obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact cl_ek.2 (d.post _ _ _ (cl_t1.1 a) (forall_mem_singleton.2 (cl_ek.1 (c _ (.head _)))) e')
      · cases e
    claims := fun x h => forall_mem_append.2 ⟨forall_mem_map.2 fun f m => cl_ek.2 (d.claims x.1 (dq_cons.1 h).1 f m), fun f m =>
      let ⟨y, m, q⟩ := mem_flatMap.1 m; poolQ k.good (dq_dl.1 (dq_cons.1 h).2 y m) f q⟩
    job := fun p l x ss f dp a b c => ⟨dq_cons.2 ⟨(d.job p l x ss f dp a b c).1, extraQ k.good vp b⟩, nofun⟩
    agg := fun l op ks t z a b e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      exact dq_cons.2 ⟨d.agg l op _ t y a (fstE b) e, ride_cl fun k m => (dq_cons.1 (b k m)).2⟩
    mkBlk := fun l _ a h => d.mkBlk l _ a (fstE h), absorb := fun _ _ _ _ _ _ _ => dq_nil, serve := fun _ _ _ _ _ _ e => nomatch e }
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cQ o P em Hs low cap nr full ride)) ms = some w) : Clean Q w :=
  run_clean (duty_prof (dutyE k pl vp hP law) fun _ h => forall_mem_map.2 fun y m =>
    k.good.m (dq_body.1 (dq_pack.1 (packS_K (dq_cons.1 h).1) y m).1).1) r fun p _ => k.atom.1 p
theorem plan_key (i : Inv E w Gh) {r x} (h : w.plan? r = some x) {j} (k : Plan.Key x.plan j) : ∃ y ∈ x.req.ins, y.1.2 = j := by
  obtain ⟨b, mb, _, ok⟩ := i.plan r x h
  obtain ⟨n, _, _, _, _, pt⟩ := (i.born b mb).made
  rw [ok.same.2.2.1]
  refine part_key (low := low) (dk := ()) pt ?_ k
  cases c : x.closed
  · exact .inl (by rw [← ok.opn c])
  · exact let ⟨_, _, _, e, _⟩ := ok.join c; .inr ⟨_, _, e⟩
section
variable (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean Q w)
include k pl vp hP law i cl
/-- V is proved from the job and the chain, before or after the press; S from the plan alone -/
theorem delegable {t : Nat} {n} (hn : w.nodes[t]? = some n) (early) : undelegable E w early false n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  refine fun _ => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_, extraQ (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e2, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨u, m2, q⟩ := mem_flatMap.1 ms
      have := fun K s => (chainsQ (P := P) (k.cl K) vp (k.dq gp s) u m2).1
      obtain ⟨z, q', rfl⟩ | rfl := mem_steps q <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · exact .inl ⟨trivial, can_gen fun K hK => (this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)).2 z q'⟩
      · exact .inl (can_gen fun K hK => cl_t1.2 (this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)).1)
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [liftE, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
theorem hon_up (t : StrictTotal o.lt) (i : Inv E w Gh) {k} (h : Hon E w k) (m : some k ∈ w.packs) : (dPackS o P k.pack.1.1).sorted o.lt = true ∧
    (Doc.list (k.pack.2.map Piece.doc)).rising o.lt = true ∧ ∀ y ∈ k.pack.2, Up o.lt .w y.live ∧ Up o.lt .w y.dead := by
  induction h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
    obtain ⟨_, e2, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1]
    exact ⟨ek ▸ Variants.so_pack rfl, rfl, forall_mem_singleton.2 ⟨up_sortOn t _ _, .nil⟩⟩
  | agg mk _ _ e _ _ ih =>
    obtain ⟨_, e2, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e1
    rw [← (Prod.mk.inj q).1]
    refine ⟨Variants.so_pack (rising_sortOn t _ _), ite_ind (p := fun l : List (Piece W) => (Doc.list (l.map Piece.doc)).rising o.lt = true ∧
      ∀ y ∈ l, Up o.lt .w y.live ∧ Up o.lt .w y.dead) ⟨rfl, forall_mem_singleton.2 ⟨up_sortOn t _ _, .nil⟩⟩ ⟨rising_sortOn t _ _, fun u m => ?_⟩⟩
    obtain ⟨u, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
    obtain ⟨k, g0, m⟩ := mem_flatMap.1 (mem_filter.1 m1).1
    obtain ⟨k, g, rfl⟩ := mem_map.1 ((mem_ite_or g0).elim (·) mem_of_mem_take)
    exact ⟨((ih k g (mk k g)).2.2 u m).1.filter _, up_sortOn t _ _⟩
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) :
    ((cQ o P em Hs low cap nr full ride).docPack k.pack).sorted E.lt = true ∧ (dPackS o P k.pack.1.1).sorted E.lt = true := by
  obtain ⟨a, b, c⟩ := hon_up ev.ord i ((i.pack k m).hon h) m
  rw [ev.lt]
  exact ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, so_dl.2 fun _ _ => Bool.and_eq_true_iff.2 ⟨rfl, so_ws⟩⟩, Bool.and_eq_true_iff.2 ⟨b, so_dl.2 fun y u => so_list.2 (by
    simp only [forall_mem_cons]; exact ⟨rfl, rfl, rfl, (c y u).1.so, (c y u).2.so, nofun⟩)⟩⟩, a⟩
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cQ o P em Hs low cap nr full ride).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cQ o P em Hs low cap nr full ride).docSReq ((cQ o P em Hs low cap nr full ride).sreq r.plan r.p)).sorted E.lt = true := so_req
    have c : (Doc.list ((madeAll _ r.plan 0).map (cQ o P em Hs low cap nr full ride).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cQ o P em Hs low cap nr full ride).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cQ o P em Hs low cap nr full ride).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      Bool.and_eq_true_iff.2 ⟨so_dl.2 fun s _ => by split; exact so_job; rfl,
        by cases full; rfl; exact so_dl.2 fun _ _ => by simp [Ce.wit, dWE, dPr, dL, dFact, dn, db, Doc.tup, Doc.sorted]⟩
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cQ o P em Hs low cap nr full ride).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cQ o P em Hs low cap nr full ride).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨this.1, ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_singleton.2 (ev.lt ▸ this.2))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cQ o P em Hs low cap nr full ride).docAsk k).sorted E.lt = true := fun _ => so_dl.2 fun _ _ => rfl
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_map.2 (forall_mem_map.2 (forall_mem_map.2 fun k mk => ev.lt ▸ ?_)))
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact (hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)).2
    · exact Bool.false_ne_true
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee u, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = (([(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)], (x.plan.chains o P nr).map (·.cw o)), [⟨0, n, u, [x.plan.q.hd.m o P], []⟩]) := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨_, p2, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨_, p1, rfl⟩ := Option.map_eq_some_iff.1 p2
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 p1
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  refine ⟨tx, _, _, an, ws, fee, E.coin t 63, a1, a2, (congrArg Prod.fst q).symm.trans ?_⟩
  dsimp only; rw [a3]; exact congrArg (fun l => (_, [(⟨_, _, _, l, _⟩ : Piece W)])) (mergeSort_singleton _)
theorem plan_slim (L : Lv ((extE o P em Hs nr low (arch o P Hs) full ride).prof cap)) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv (low := low) (dk := ()) pt
  have ix := fun y m => ix _ (funded_pk L hP i fu y m).1
  rw [k.same.2.2.1]
  cases cl : x.closed
  · rw [k.opn cl]; exact close_slim a ix c
  · obtain ⟨_, _, _, j, _⟩ := k.join cl
    have j := (jn _ _).symm.trans j
    split at j
    · obtain ⟨_, c', e⟩ := Option.map_eq_some_iff.1 j; exact e ▸ (close_slim a ix c').shut
    · cases j
theorem plan_sigs (i : Inv E w G) {r x} (h : w.plan? r = some x) : x.sigs.length ≤ 1 := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  cases e : x.txid with
  | none => simp [k.idle e]
  | some id =>
    obtain ⟨_, D, pr, _⟩ := k.press id e
    obtain ⟨_, s1, q⟩ := Option.map_eq_some_iff.1 pr.sign
    obtain ⟨y, s, rfl⟩ := Option.map_eq_some_iff.1 s1
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp
theorem size_leaf {k : Pack W} {z j u m} (l : j < 2 ^ 64) :
    ((cQ o P em Hs low cap nr full ride).docPack ((k, z), [⟨0, j, u, [m], []⟩])).size = max 1 (max 1 (dPackS o P k).size + (dl dCw z).size) + 5 := by
  show max 1 (max 1 (dPackS o P k).size + _) + (max 1 (Piece.doc ⟨0, j, u, [m], []⟩).size + 0) = _
  rw [Piece.doc]; sz; rw [size_nat l]; rfl
theorem packP_le (hP : P.Ok) (hC : 2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) {ks nk x q ck} {p : Plan W} {all f rg} (b : Built o P box ks nk x q ck p all f rg) {an find hist sig ws e fee n a}
    (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    max 1 (max 1 (dPackS o P [(p.body o P Hs e fee ws, n, a)]).size + (dl dCw ((p.chains o P nr).map (·.cw o))).size) + 5 ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have s3 : ∀ l : List (CwE W), (∀ z ∈ l, z.2.2.length ≤ 3) → (dl dCw l).size ≤ 9 * l.length := fun l h => by
    induction l with
    | nil => exact Nat.le_refl _
    | cons y r ih =>
      show max 1 (max 1 (max 1 1 + (max 1 3 + (max 1 (dn y.1.k : Doc W).size + 0))) + (Doc.ws _).size) + (dl _ r).size ≤ _
      have := h y (.head _); have := ih fun z m => h z (.tail _ m); rw [size_dn, size_ws, length_cons, length_cons]; omega
  have s3 := s3 ((p.chains o P nr).map (·.cw o)) (forall_mem_map.2 (forall_mem_map.2 fun _ _ => Nat.le_trans (Nat.le_of_eq ((cws_ok (P := P) (Hs := Hs) (e := 0) a _ _).1.trans (by simp))) hC.2.1))
  rw [length_map, show (p.chains o P nr).length = P.cells all.length by simp [Plan.chains, Plan.links, b.ok.len]] at s3
  have s5 : 2 * P.cells all.length ≤ all.length + 1 := by
    have := Nat.div_mul_le_self (all.length + P.C - 1) P.C; have := b.ok.n.2.1
    cases e : P.cells all.length with
    | zero => omega
    | succ k => rw [show _ / _ = k + 1 from e, Nat.succ_mul] at *; have := Nat.mul_le_mul_left k hC.1; omega
  have := b.size.1; have := b.ok.n.2.1
  show max 1 (max 1 (max 1 (max 1 1 + (dEnt _).size) + 0) + _) + 5 ≤ _
  generalize (dl dCw _).size = z at s3
  rw [dEnt]; sz; rw [size_nat l]; omega
theorem mk_one (ch) (k : (cQ o P em Hs low cap nr full ride).Pack) : (cQ o P em Hs low cap nr full ride).mkBlk ch [k] = [k.1.1] := mergeSort_singleton _
theorem mk_nil (ch) : (cQ o P em Hs low cap nr full ride).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (L : Lv ((extE o P em Hs nr low (arch o P Hs) full ride).prof cap)) (hP : P.Ok) (hC : 2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ (dPackS o P k.pack.1.1).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs n.chain n.st := node_chain L i hn
  rw [Bool.eq_false_iff]
  simp only [winAt, mk_nil, ne_eq, Bool.or_eq_true, any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rintro (((((h | h) | h) | h) | ⟨⟨_, ix⟩, ⟨x, r⟩, m, h⟩) | ⟨⟨k, v⟩, m, (⟨x, e, _, h⟩ | h) | h⟩)
  · have := Nat.le_mul_of_pos_right (4 * P.dH + 16) (show 0 < 1 + n.chain.length.log2 by omega)
    exact absurd (Nat.le_trans (size_state hP law d c) (Nat.add_le_add_right this _)) (Nat.not_le.2 h.2)
  · cases h
  · cases h
  · have g := Nat.le_trans (wt_ge (o := o) (P := P) n.chain).2.2 (sum_mono (fun b => Nat.add_le_add_left (size_blkS (o := o) (P := P) (Hs := Hs) (low := low) b) 1) _)
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (length_map ..)) (size_store law d c)) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · exact Nat.not_le.2 h (b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) y my)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, _, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    have l := arch_n hP law.toSound ha
    have lj : j < 2 ^ 64 := ((archOk hP law.toSound ch).spec.anc.opn j an ha).1 ▸ l
    rw [q] at h; exact Nat.not_le.2 h (Nat.le_trans (Nat.le_of_eq (size_leaf lj)) (packP_le hP hC b hw l))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack.1.1).size + 0 > 64 + 2 * (max 1 (max 1 (dPackS o P k.pack.1.1).size + _) + _) := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack.1.1).words := by simpa using (show y ∈ (dPackS o P k.pack.1.1).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y my _ (mem_append_right _ (mem_append_left _ (mem_append_left _ my)))
theorem run_prune (L : Lv ((extE o P em Hs nr low (arch o P Hs) full ride).prof cap)) (hP : P.Ok) (hC : 2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cQ o P em Hs low cap nr full ride)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP hC law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x (mem_append_left _ (mem_append_left _ mx)))
end LedgerRules.ChainCircuits.Variants.ProfileNodeGames
