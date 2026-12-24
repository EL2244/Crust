import LedgerRules.LikeCoreGames
import LedgerRules.SafeKey
import LedgerRules.DesignLaws
/-! Wire and the game key for profile W (three forms), the wire order and the pool profiles: what the signature box presumes. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key LedgerRules.ChainCircuits.Laws List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop} {E : Env W} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
local macro "inj" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Doc.list, Doc.tup, Doc.cons.injEq, Doc.w.injEq, Doc.n.injEq, Int.natCast_inj, List.cons.injEq, Prod.mk.injEq,
    and_true, true_and, ws _ _, n _ _, b _ _, $l,*] <;> grind))
theorem bag {α} {f : α → Doc W} (h : Inj f) : Inj fun l : List α => Doc.bag (l.map f) := fun x y => by
  rw [← dl_iff h x y]; exact ⟨Doc.set.inj, congrArg _⟩
theorem fw : Inj (dFW (W := W)) := fun x y => by cases x <;> cases y <;> inj [dFW, fact _ _]
theorem lw' : Inj (dL (W := W)) := fun (.mk ..) (.mk ..) => by inj [dL, LW.mk.injEq]
theorem packS : Inj (dPackS o P) := bag fun x y => ⟨fun e => (ent x y).1 (Doc.cons.inj e).2, fun e => e ▸ rfl⟩
theorem wireS (h : Wire (coreAt o P Hs low ar)) : Wire (coreS o P Hs low ar) :=
  ⟨h.1, h.2.1, fun x y => (packS x y).1, fun x y => (bag packS x y).1, h.2.2.2.2⟩
theorem wireW (h : Wire (coreAt o P Hs low ar)) (full ride) : Wire (coreW o P Hs low ar full ride) := by
  obtain ⟨a1, a2, _, a4, a5, _, a7, a8, a9, a10, a11, _, a13, _⟩ := wireS h
  refine ⟨a1, a2, fun (_, _) (_, _) e => ?_, a4, a5, fun x y => (fw x y).1, a7, a8, a9, a10, a11, fun x y => ?_,
    fun x y e => (opt x y).1 ((dl_iff (fun x y => ⟨a13 x y, congrArg _⟩) _ _).1 e), fun _ _ _ _ _ => rfl⟩
  · exact Prod.ext ((packS _ _).1 (Doc.cons.inj e).1) ((dl_iff (fun (_, _) (_, _) => by inj [fw _ _]) _ _).1 (Doc.cons.inj e).2)
  · cases x <;> cases y <;> simp only [coreW] <;> inj [wit _ _, lw' _ _]
theorem wireKw (h : Wire (coreAt o P Hs low ar)) (full) : Wire (coreKw o P Hs low ar full) :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _⟩ := wireW h full true
  ⟨a1, a2, a3, fun _ _ e => Prod.ext (a4 _ _ (Doc.cons.inj e).1) ((ws _ _).1 (Doc.cons.inj e).2), a5, a6, a7, a8, a9, a10, a11, a12, a13, fun _ _ _ _ _ => rfl⟩
theorem wireP {c : Core W} (h : Wire c) (cap) : Wire (prof o c cap) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  have w : ∀ x y : List W, Doc.bag (x.map .w) = Doc.bag (y.map .w) ↔ x = y := bag fun _ _ => by simp
  exact ⟨a1, a2, fun _ _ e => Prod.ext (a3 _ _ (Doc.cons.inj e).1) ((bag (fun (.mk ..) (.mk ..) => by inj [Piece.doc, w, Piece.mk.injEq]) _ _).1
    (Doc.cons.inj e).2), a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun ch x y co e => by simp only [prof, a14 ch x y co e]⟩

macro "steps% " x:term:max : term => `(fun s m => by have := $x s m; cases s <;> exact this)
theorem mem_ite {α} {c} [Decidable c] {a b : List α} {y} (m : y ∈ if c then a else b) : y ∈ a ∨ y ∈ b := by split at m; exact .inl m; exact .inr m
theorem cl_fk {f} : (dFW (.k f)).Cl Q ↔ (dFact f).Cl Q := by unfold dFW; cl_simp
theorem cl_fl {x v} : (dFW (.l x v)).Cl Q ↔ (dFact (.s x)).Cl Q ∧ Q v := by unfold dFW; cl_simp
theorem cl_fr {x v} : (dFW (.row x v)).Cl Q ↔ (dFact (.s x)).Cl Q ∧ Q v := by unfold dFW; cl_simp
variable (h : Open o P Hs Q)
include h
theorem cl_S {k} : (dPackS o P k).Cl Q ↔ (dPack k).Cl Q :=
  cl_map.trans (.trans (forall₂_congr fun _ _ => cl_cons.trans (and_iff_right (cl_w.2 h.hash))) cl_map.symm)
theorem chainS {ch} (a : ClChain (c := coreS o P Hs low ar) Q ch) : ClChain (c := coreAt o P Hs low ar) Q ch :=
  fun b m => cl_dl.2 fun k q => (cl_S h).1 (cl_map.1 (a b m) k q)
theorem aggS {ch op ks co z} (a : ClPacks (c := coreS o P Hs low ar) Q ks) (e : (coreS o P Hs low ar).agg ch op ks co = some z) : (dPackS o P z.1).Cl Q := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact (cl_S h).2 (cl_pack.2 fun x m => cl_pack.1 (h.agg (fun k m => (cl_S h).1 (a k m)) e') x (mem_mergeSort.1 m))
theorem claimsN (k) (a : (dPackS o P k).Cl Q) : ∀ f ∈ ((coreV o P true Hs low ar).claims k).1, (dFact f).Cl Q := fun f m =>
  (mem_ite m).elim (h.claims ((cl_S h).1 a) f) fun m => by
    have z := h.z
    rw [mem_singleton.1 m]; unfold noFact dFact; cl_simp
    refine ⟨⟨z, z, z, z, z⟩, fun g m => ?_⟩
    cases eq_of_mem_replicate m; exact ⟨z, z⟩
theorem links1 {p : Plan W} (a : (dHd p.q.hd).Cl Q) : ∀ y ∈ p.links o P, (dFact (.s y.1)).Cl Q := forall_mem_map.2 fun _ _ =>
  h.spub (b := { p.q.hd with x := 0, fee := 0, cmF := zero o, pairs := [] }) (cl_body.2 ⟨a, h.z, nofun⟩) _
theorem links {p : Plan W} (a : (dPlan p).Cl Q) : ∀ y ∈ p.links o P, (Doc.cons (dL y.2.1) (.ws [y.2.2.1, y.1.m])).Cl Q := fun y m => by
  obtain ⟨⟨⟨c, d⟩, i⟩, m', rfl⟩ := mem_map.1 m
  obtain ⟨_, q, ⟨au, _⟩, _⟩ := cl_plan.1 a
  obtain ⟨m1, m2⟩ := of_mem_zip (fst_mem_of_mem_zipIdx m')
  have c1 := cl_cell.1 ((cl_sreq q).2 c m1); have c2 := cl_cell.1 ((cl_sreq q).2 d ((mem_append.1 m2).elim mem_of_mem_take id))
  unfold dL; cl_simp
  exact ⟨⟨⟨au, c1.2.2.1.1, h.hash, c2.2.2.1.1, h.hash⟩, c1.2.1, c2.2.1⟩, h.co .., h.hash⟩
omit h in
theorem stepsW {full ride st} (a : ClSteps (c := coreAt o P Hs low ar) Q st) : ClSteps (c := coreW o P Hs low ar full ride) Q (st.map stepW) :=
  forall_mem_map.2 fun s m => by have := a s m; cases s; exact cl_fk.2 this; exact cl_dl.2 (forall_mem_singleton.2 this)
section
variable {full ride : Bool}
theorem signW {sd s z} (e : (coreW o P Hs low ar full ride).sign sd s = some z) : ClSigs Q z.2 := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact forall_mem_map.2 fun y m => ⟨(h.sign (low := low) (ar := ar) e' y m).1, h.hash⟩
theorem proveW {ks dk ch pl ss hs f d co z} (a : (dHd pl.q.hd).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) (v : P.vt.on = true → (dPlan pl).Cl Q)
    (e : (coreW o P Hs low ar full ride).prove ks dk ch pl ss hs f d co = some z) :
    ((coreW o P Hs low ar full ride).docPack z.1).Cl Q ∧ ClSteps (c := coreW o P Hs low ar full ride) Q z.2.1 ∧ Doc.Cl Q .nil := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, v, w⟩ := h.proveC (low := low) (ar := ar) (dk := dk) (ss := ss) (hs := []) (co := co) a hk v e'
  refine ⟨cl_cons.2 ⟨(cl_S h).2 u, cl_dl.2 (forall_mem_map.2 (forall_mem_map.2 fun y m => cl_fl.2 ⟨links1 h a y m, h.hash⟩))⟩,
    forall_mem_append.2 ⟨stepsW fun s m => v s (mem_filter.1 m).1, fun s m => ?_⟩, w⟩
  obtain ⟨_, m, q⟩ := mem_flatMap.1 m; obtain ⟨y, m, rfl⟩ := mem_map.1 m
  have := links1 h a y ‹_›
  rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  exacts [cl_fl.2 ⟨this, h.hash⟩, cl_fr.2 ⟨this, h.hash⟩, cl_nil]
theorem postW' (op : OpW W) (ps : List (FactW W)) (f) (a : ((coreW o P Hs low ar full ride).docOp op).Cl Q) (c : ∀ f ∈ ps, (dFW f).Cl Q)
    (e : postFW o P op ps = some f) : (dFW f).Cl Q := by
  unfold postFW at e; split at e
  · cases (Option.ite_none_right_eq_some.1 e).2; exact cl_fk.2 (cl_fl.1 (c _ (.head _))).1
  · obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact cl_fk.2 (h.post (cl_w.1 (cl_cons.1 (cl_dl.1 a _ (.head _))).1) (forall_mem_singleton.2 (cl_fk.1 (c _ (.head _)))) e')
  · cases e
theorem claimsW (k) (a : ((coreW o P Hs low ar full ride).docPack k).Cl Q) : ClFacts Q ((coreW o P Hs low ar full ride).claims k).1 :=
  forall_mem_append.2 ⟨forall_mem_map.2 fun f m => cl_fk.2 (claimsN h _ (cl_cons.1 a).1 f m), fun f m => by
    obtain ⟨y, m, q⟩ := mem_flatMap.1 m
    have := cl_dl.1 (cl_cons.1 a).2 y m
    rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    exacts [this, cl_fr.2 (cl_fl.1 this)]⟩
theorem jobW {ks ch pl ss f d} (a : (dPlan pl).Cl Q) (hk : ∀ j, Q (ks (0, j)).nk) : ((coreW o P Hs low ar full ride).job ks ch pl ss f d).1.Cl Q :=
  cl_cons.2 ⟨h.jobC (low := low) (ar := ar) (ss := ss) a hk, cl_ite (cl_dl.2 (links h a)) cl_nil⟩
theorem aggW {ch op ks co z} (a : ClPacks (c := coreW o P Hs low ar full ride) Q ks) (e : (coreW o P Hs low ar full ride).agg ch op ks co = some z) :
    ((coreW o P Hs low ar full ride).docPack z.1).Cl Q := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine cl_cons.2 ⟨aggS (low := low) (ar := ar) (co := co) h (forall_mem_map.2 fun k m => (cl_cons.1 (a k m)).1) e', cl_dl.2 fun y m => ?_⟩
  cases ride; · cases m
  obtain ⟨_, _, m⟩ := mem_flatMap.1 m
  obtain ⟨k, m, q⟩ := mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 m)).1
  exact cl_dl.1 (cl_cons.1 (a k m)).2 y q
omit h in
theorem blkKw {ch ks} (b : ClPacks (c := coreKw o P Hs low ar full) Q ks) : ((coreKw o P Hs low ar full).docBlk ((coreKw o P Hs low ar full).mkBlk ch ks)).Cl Q :=
  cl_cons.2 ⟨cl_map.2 (forall_mem_map.2 fun k m => (cl_cons.1 (b k (mem_mergeSort.1 m))).1), cl_ws.2 fun _ m => by
    obtain ⟨k, mk, q⟩ := mem_flatMap.1 m; obtain ⟨y, my, rfl⟩ := mem_map.1 q
    exact (cl_fl.1 (cl_dl.1 (cl_cons.1 (b k (mem_mergeSort.1 mk))).2 y my)).2⟩
end
variable (D : Duty (coreAt o P Hs low ar) E Q)
include D
theorem dutyS : Duty (coreS o P Hs low ar) E Q :=
  have s := fun {k} => cl_S (k := k) h; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  { D with
    part := fun _ _ _ _ _ _ a b => D.part _ () _ _ _ _ a (c b), claims := fun k a => D.claims k (s.1 a)
    prove := fun _ _ _ _ _ _ _ _ _ _ a b p q r e => have u := D.prove _ () _ _ _ _ _ _ 0 _ a (c b) p q (fun k m => s.1 (r k m)) e; ⟨s.2 u.1, steps% u.2.1, u.2.2⟩
    job := fun _ _ _ _ _ _ b => D.job _ _ _ _ _ _ (c b), ask := fun _ _ _ _ _ _ _ _ a b => D.ask _ () _ _ _ _ _ _ a (c b)
    agg := fun _ _ _ _ _ _ => aggS h
    mkBlk := fun _ _ _ a => cl_map.2 fun k m => a k (mem_mergeSort.1 m), serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }
theorem dutyW (full ride) : Duty (coreW o P Hs low ar full ride) E Q :=
  have nk := fun p j => cl_ws.1 (D.pak (p, j)) _ (.tail _ (.head _))
  { dutyS h D with
    sign := fun _ _ _ _ => signW h, post := postW' h, claims := claimsW h, agg := fun _ _ _ _ _ _ => aggW h
    prove := fun p _ _ _ _ _ _ _ _ _ _ _ a _ _ => proveW h (cl_sreq (cl_plan.1 a).2.1).1 (nk p) fun _ => a
    job := fun p _ _ _ _ _ _ a _ => ⟨jobW h a (nk p), nofun⟩
    mkBlk := fun ch _ a1 a2 => (dutyS h D).mkBlk ch _ a1 (forall_mem_map.2 fun k m => (cl_cons.1 (a2 k m)).1)
    serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil }
theorem dutyKw (full) : Duty (coreKw o P Hs low ar full) E Q :=
  have V := dutyW h D full true
  have c : ∀ {ch}, ClChain (c := coreKw o P Hs low ar full) Q ch → ClChain (c := coreW o P Hs low ar full true) Q (ch.map (·.1)) :=
    fun a => forall_mem_map.2 fun b m => (cl_cons.1 (a b m)).1
  { V with
    part := fun _ _ _ _ _ _ a b => V.part _ () _ _ _ _ a (c b),
    prove := fun _ _ _ _ _ _ _ _ _ _ a b p q r e => have u := V.prove _ _ _ _ _ _ _ _ _ _ a (c b) p q r e; ⟨u.1, steps% u.2.1, u.2.2⟩
    job := fun _ _ _ _ _ _ b => V.job _ _ _ _ _ _ (c b), agg := fun _ _ _ _ _ b => V.agg _ _ _ _ _ (c b)
    ask := fun _ _ _ _ _ _ _ _ a b => V.ask _ () _ _ _ _ _ _ a (c b), serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil
    mkBlk := fun _ _ _ => blkKw }
omit h D
theorem dutyP {c : Core W} (D : Duty c E Q) (tx : ∀ t, Q (c.head t).txid) (cap) : Duty (prof o c cap) E Q :=
  have pc : ∀ {y : Piece W}, y.doc.Cl Q ↔ Q y.word ∧ (∀ x ∈ y.live, Q x) ∧ ∀ x ∈ y.dead, Q x := by
    simp only [Piece.doc, Doc.bag, cl_set, cl_map]; cl_simp; simp only [cl_set, cl_map, cl_w, implies_true]
  have id : ∀ (l : List c.Tx), ∀ x ∈ Doc.sortOn o.lt .w (l.map (c.head · |>.txid)), Q x := fun _ _ m => forall_mem_map.2 (fun t _ => tx t) _ (mem_mergeSort.1 m)
  have f : ∀ {ks}, ClPacks (c := prof o c cap) Q ks → ClPacks (c := c) Q (ks.map (·.1)) := fun a => forall_mem_map.2 fun k m => (cl_cons.1 (a k m)).1
  { D with
    prove := fun _ _ _ _ _ _ _ _ _ _ a b p q r e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have u := D.prove _ _ _ _ _ _ _ _ _ z a b p q (f r) e'
      exact ⟨cl_cons.2 ⟨u.1, cl_map.2 (forall_mem_singleton.2 (pc.2 ⟨D.coin .., id _, nofun⟩))⟩, steps% u.2.1, u.2.2⟩
    claims := fun k a => D.claims k.1 (cl_cons.1 a).1
    agg := fun _ op ks _ _ a b e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      refine cl_cons.2 ⟨D.agg _ _ _ _ z a (f b) ‹_›, cl_map.2 fun y m => ?_⟩
      rcases mem_ite m with m | m
      · cases mem_singleton.1 m; exact pc.2 ⟨D.coin .., id _, nofun⟩
      · obtain ⟨v, q0, rfl⟩ := mem_map.1 (mem_mergeSort.1 m)
        obtain ⟨k, mk, q⟩ := mem_flatMap.1 (mem_filter.1 q0).1
        have := pc.1 (cl_map.1 (cl_cons.1 (b k ((mem_ite mk).elim (·) mem_of_mem_take))).2 v q)
        exact pc.2 ⟨this.1, fun x m => this.2.1 x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_mergeSort.1 m)).elim (this.2.2 x) fun m => this.2.1 x (mem_filter.1 m).1⟩
    mkBlk := fun _ _ a b => D.mkBlk _ _ a (f b)
    serve := fun _ _ _ _ a b e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact cl_cons.2 ⟨D.serve _ _ _ z a b ‹_›, cl_nil⟩ }
/-- the game key for any design like the recursive design whose documents keep the recursive design's duties -/
theorem key_X {Y : Kind P Hs} (op : ∀ lt p, Open (symOps lt) P Hs (Pub p)) (d : ∀ lt E p, Open (symOps lt) P Hs (Pub p) →
    Duty (coreAt (symOps lt) P Hs (Y _ (symOps lt)).low (Y _ (symOps lt)).ar) E (Pub p) → Duty (Y.design _ (symOps lt)) E (Pub p)) (mde) :
    Solo Y.design mde .key := fun lt accts roles ms w _ r => win_false fun t n _ => by
  have k := key_K (mde := mde) (accts := accts) (roles := roles) (low := (Y _ (symOps lt)).low) (ar := (Y _ (symOps lt)).ar) (op lt) (ms := []) rfl
  rw [Bool.eq_false_iff] at k ⊢
  simp only [winAt, ne_eq, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  rintro ⟨_, a, m, ⟨nb, q⟩ | q⟩
  · have c := run_clean (d lt _ a.1 (op ..) ((op lt a.1).duty (E := symEnv accts roles lt) (fun _ _ => pub_known) (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ => ⟨nofun, nofun⟩)
      (fun _ => ⟨nofun, nofun⟩) (fun _ _ _ => ⟨nofun, nofun⟩) fun _ => ⟨pub_h (by decide), pub_h (by decide)⟩)) r
      fun p hp => ⟨fun e => nb (by injection e with e; exact e ▸ hp), nofun⟩
    exact (pub_known c.K q).2 rfl
  · exact k (Bool.or_eq_true_iff.2 (.inl (any_eq_true.2 ⟨a, m, Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 (q.imp fun _ u =>
      ⟨u.1, Bool.or_eq_true_iff.2 (u.2.imp Bool.and_eq_true_iff.2 Bool.and_eq_true_iff.2)⟩)))⟩)))
variable (P) (two : Bool) (K : Nat)
theorem wire_all (full form cap) : Wire (designWf P two K full form W o) ∧ Wire (designS P two K W o) ∧ Wire (designP P two K cap W o) :=
  have w := design_wire o P two K
  ⟨by unfold designWf; split; exact wireKw w _; exact wireW w _ _, wireS w, wireP w _⟩
theorem key_all (hv : P.vt.on = false) (full cap mde) : Solo (designWf P two K full 0) mde .key ∧ Solo (designWf P two K full 1) mde .key ∧
    Solo (designWf P two K full 2) mde .key ∧ Solo (designS P two K) mde .key ∧ Solo (designP P two K cap) mde .key ∧
    Solo (fun W _ o => prof o (designW P two K full W o) cap) mde .key :=
  have op := fun lt p => open_hGap lt p hv two K
  ⟨key_X (Y := kindW P two K full) op (fun _ _ _ h D => dutyW h D _ _) mde, key_X (Y := kindW P two K full true) op (fun _ _ _ h D => dutyW h D _ _) mde,
   key_X (Y := kindKw P two K full) op (fun _ _ _ h D => dutyKw h D _) mde, key_X (Y := kindS P two K) op (fun _ _ _ => dutyS) mde,
   key_X (Y := (kindK P two K).prof cap) op (fun _ _ _ h D => dutyP D (fun _ => h.hash) _) mde,
   key_X (Y := (kindW P two K full).prof cap) op (fun _ _ _ h D => dutyP (dutyW h D _ _) (fun _ => h.hash) _) mde⟩
end LedgerRules.Safe.X
#print axioms LedgerRules.Safe.X.wire_all
#print axioms LedgerRules.Safe.X.key_all
