import LedgerRules.SafeSeal
import LedgerRules.LikeProfileGames
import LedgerRules.SafeTry
/-! Game refee for the pool profiles: on fresh coins, and in both modes when no step prints a fresh part (cap = none). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.X.PoolProfiles
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key
section
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop} {E : Env W} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
def embP (cap) : Emb ((extK o P Hs low ar).prof cap) where
  f := .v
  w := .v
  need a m q := (applyK (low := low) (ar := ar) a).2 ▸ mem_blk m q
  rel {_ y _} r := by cases y; exact ⟨_, _, rfl, r⟩; cases r; cases r
  doc := id
  prove e m := by obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1; exact ⟨_, _, _, y, e', m⟩
  serve := nofun
  store m := by obtain ⟨_, _, e, _⟩ := mem_store.1 m; cases e
  agg e m := by obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e1; exact agg_via e' m
  post e := by obtain ⟨a, l, rfl⟩ := post_v e; exact ⟨a, l, .head _⟩
theorem ite_mem {α} {b : Bool} {x : α} {l m : List α} (h : x ∈ if b then l else m) : b = true ∧ x ∈ l ∨ x ∈ m := by
  cases b; exact .inr h; exact .inl ⟨rfl, h⟩
def toC {c : Core W} {cap} (x : PlanRec (prof o c cap)) : PlanRec c :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
theorem sealP {c : Core W} {O} (tx : ∀ t, Q (c.head t).txid) (co : ∀ t, Q (E.coin t 63)) (cap) (S : Seal c E Q O) :
    SealTimes.Seal (prof o c cap) E Q O fun t => cap ≠ none → Q (E.coin t 0) :=
  have pc : ∀ {y : Piece W}, y.doc.Cl Q ↔ Q y.word ∧ (∀ x ∈ y.live, Q x) ∧ ∀ x ∈ y.dead, Q x := by
    simp only [Piece.doc, Doc.bag, cl_set, cl_map]; cl_simp; simp only [cl_set, cl_map, cl_w, implies_true]
  have id : ∀ (l : List c.Tx), ∀ x ∈ Doc.sortOn o.lt .w (l.map (c.head · |>.txid)), Q x := fun _ _ m => forall_mem_map.2 (fun t _ => tx t) _ (mem_mergeSort.1 m)
  have f : ∀ {ks}, ClPacks (c := prof o c cap) Q ks → ClPacks (c := c) Q (ks.map (·.1)) := fun a => forall_mem_map.2 fun k m => (cl_cons.1 (a k m)).1
  have md : ∀ {x : PlanRec (prof o c cap)} {τ}, LedgerRules.Made E x τ → LedgerRules.Made E (toC x) τ := fun m => m
  { S with
    made := fun x τ m => S.made _ τ (md m), claims := fun k a => S.claims k.1 (cl_cons.1 a).1
    prove := fun x τ dk _ _ _ _ _ _ m q a b r e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have u := S.prove _ τ dk _ _ _ _ _ z (md m) q a b (f r) e'
      exact ⟨cl_cons.2 ⟨u.1, cl_map.2 (forall_mem_singleton.2 (pc.2 ⟨co _, id _, nofun⟩))⟩, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q g s => S.shown _ τ (md m) q g s
    steps := fun _ _ _ a b => steps% (S.steps _ _ _ a b), store := fun _ a => steps% (S.store _ a)
    agg := fun _ op ks _ _ ct a b e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      refine cl_cons.2 ⟨S.agg _ _ _ _ z a (f b) ‹_›, cl_map.2 fun y m => ?_⟩
      rcases ite_mem m with ⟨g, m⟩ | m
      · cases mem_singleton.1 m; exact pc.2 ⟨ct (by rintro rfl; cases g), id _, nofun⟩
      · obtain ⟨v, q0, rfl⟩ := mem_map.1 (mem_mergeSort.1 m)
        obtain ⟨k, mk, q⟩ := mem_flatMap.1 (mem_filter.1 q0).1
        have := pc.1 (cl_map.1 (cl_cons.1 (b k ((mem_ite mk).elim (·) mem_of_mem_take))).2 v q)
        exact pc.2 ⟨this.1, fun x m => this.2.1 x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_mergeSort.1 m)).elim (this.2.2 x) fun m => this.2.1 x (mem_filter.1 m).1⟩
    mkBlk := fun _ _ a b => S.mkBlk _ _ a (f b)
    serve := fun _ _ _ _ a b e => by
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact cl_cons.2 ⟨S.serve _ _ _ z a b ‹_›, cl_nil⟩ }
end
variable {lt : Term → Term → Bool} {P : Par} {Hs : Hist} {low : Term → U} {ar : List (Blk Term) → Arch Term (Hs.S Term)} {cap : Option Nat}
/-- all terms but the first coin of time τ, its coin keys, the coin z and its al -/
def Fee (τ : Nat) (z x : Term) : Prop := x ≠ .coin (3 * τ) 0 ∧ (∀ a r, x ≠ .h DomainTagNumber.ck (.cons a (.cons (.coin (3 * τ) 0) r))) ∧
  x ≠ z ∧ ∀ r, x ≠ .h DomainTagNumber.al (.cons z r)
variable {z hk v dg j : Term} {τ : Nat} (hz : z = .h DomainTagNumber.co (.ofList [.h DomainTagNumber.ck (.ofList [hk, .coin (3 * τ) 0, v]), dg, j]))
include hz
theorem fee_h {t a} (h : ∀ x r, a = .cons x r → Fee τ z x ∧ ∀ y s, r = .cons y s → Fee τ z y) : Fee τ z (.h t a) := by
  refine ⟨nofun, fun _ _ e => ?_, fun e => ?_, fun _ e => ?_⟩
  · cases e; exact ((h _ _ rfl).2 _ _ rfl).1 rfl
  · cases e.trans hz; exact (h _ _ rfl).1.2.1 _ _ rfl
  · cases e; exact (h _ _ rfl).1.2.2.1 rfl
theorem fee_atom {x} (a : x ≠ .coin (3 * τ) 0) (b : ∀ t r, x ≠ .h t r) : Fee τ z x :=
  ⟨a, fun _ _ => b _ _, hz ▸ b _ _, fun _ => b _ _⟩
theorem fee_tag {t a} (h : t ≠ DomainTagNumber.ck ∧ t ≠ DomainTagNumber.co ∧ t ≠ DomainTagNumber.al) : Fee τ z (.h t a) :=
  ⟨nofun, fun _ _ e => h.1 (by injection e), fun e => h.2.1 (by injection e.trans hz), fun _ e => h.2.2 (by injection e)⟩
omit hz in
theorem fee_co {a} (h : .h DomainTagNumber.co a ≠ z) : Fee τ z (.h DomainTagNumber.co a) := ⟨nofun, nofun, h, nofun⟩
theorem fee_known {K} (h : ∀ k ∈ K, Fee τ z k) (x : Term) : (Term.known K x = true → Fee τ z x) ∧
    (Term.built K.contains true x = true → ∀ y r, x = .cons y r → Fee τ z y ∧ ∀ u s, r = .cons u s → Fee τ z u) := by
  induction x with
  | cons a r iha ihr =>
    refine ⟨nofun, fun e y s q => ?_⟩
    cases q
    exact ⟨iha.1 (Bool.and_eq_true_iff.1 e).1, fun u s q => (ihr.2 (Bool.and_eq_true_iff.1 e).2 u s q).1⟩
  | h t a ih =>
    exact ⟨fun e => (Bool.or_eq_true_iff.1 e).elim (fun m => h _ (List.contains_iff_mem.1 m)) fun b => fee_h hz (ih.2 b), nofun⟩
  | coin => exact ⟨fun e => h _ (List.contains_iff_mem.1 e), nofun⟩
  | _ => exact ⟨fun _ => fee_atom hz nofun nofun, nofun⟩
theorem fee_closed : Closed (symOps lt) (Fee τ z) where
  num _ := fee_atom hz nofun nofun
  H t xs h := fee_h hz fun x r e => by
    match xs, e with
    | [_], e => cases e; exact ⟨h _ (.head _), nofun⟩
    | _ :: _ :: _, e => cases e; exact ⟨h _ (.head _), fun _ _ e => by cases e; exact h _ (.tail _ (.head _))⟩
omit hz

abbrev XP (lt P Hs low ar cap) := (extK (symOps lt) P Hs low ar).prof cap
variable {accts : List Acct} {roles : List Role} {w : World (coreX (XP lt P Hs low ar cap))}
theorem refee_P {mde} (fa : Faithful (symOps lt) P Hs ar) (hc : mde = .fresh ∨ cap = none) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    win mde (symEnv accts roles lt) w .refee = false := Bool.eq_false_iff.2 fun g => by
  obtain ⟨fr, t, n, hn, g⟩ := win_at g
  have lx := (likeK (low := low) fa).prof cap; have M := embP (o := symOps lt) (P := P) (low := low) (ar := ar) cap
  have i := run_inv r
  simp only [winAt, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at g
  obtain ⟨x, mx, pl, all⟩ := g
  obtain ⟨ls, wc⟩ := i.node t n hn
  -- the block, the body, a plan on its id
  obtain ⟨b, anc, sh, ⟨hd, ft⟩, r0, x0, a0, c0, id0⟩ : ∃ (b : Body Term) (anc : Term), b.short = true ∧
      (x.head = (coreX (XP lt P Hs low ar cap)).head b ∧ ∀ f, .v f ∈ b.facts (symOps lt) P anc →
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
  obtain ⟨_, _, sg, _⟩ := lx.sign sg
  obtain ⟨ck, q⟩ := LedgerRules.ite_some sg
  cases q
  have eh : x0.plan.q.hd = b.toHd := Cx.hd ⟨nc_sym lt _, numInj_sym lt, hP⟩ (List.subset_append_left _ _)
    (List.subset_append_right _ _) (by have := List.all_eq_true.1 ck _ (.tail _ (.head _)); rwa [hP.on] at this) sh (by rw [hd] at tx; exact tx)
  obtain ⟨b1, mb1, _, m⟩ := i.made a0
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
  have op : Open (symOps lt) P Hs (Fee b1.τ c.z) :=
    ⟨fun _ _ t => fee_tag hz t.2, fun _ _ => fee_co fun e => (by cases e.trans hz), fun _ _ q => ⟨nofun, nofun,
      fun e => (by cases e.trans hz), fun _ e => by cases e; exact q.2.2.1 rfl⟩, (fee_closed (lt := lt) hz).num,
      fun mk j => (by obtain ⟨t, _, u, e⟩ := nf mk j; exact e ▸ fee_tag hz (by simp only [DomainTagNumber.nf, DomainTagNumber.ck, DomainTagNumber.co, DomainTagNumber.al] at *; omega)),
      fun on => nomatch hv.symm.trans on⟩
  have kn := fun K x (h : ∀ k ∈ K, Fee b1.τ c.z k) => (fee_known hz h x).1
  have sl := SealTimes.run_sealed (c := coreX (XP lt P Hs low ar cap)) (sealP (E := symEnv accts roles lt) (c := coreAt _ P Hs low ar) (fun _ => op.hash) (fun t => fee_atom (x := .coin (3 * t) 63) hz (fun e => by injection e; omega) nofun) cap <| op.seal (E := symEnv accts roles lt) (low := low) (t0 := x0.plan.tmp) hv kn
    (fun _ _ => fee_atom hz (fun e => by injection e; omega) nofun) (fun _ => fee_atom hz (fun e => by injection e; omega) nofun)
    (fun _ _ _ => fee_tag hz (by decide)) (fun _ _ => fee_co fun e => by
      have := H_inj lt (e.trans ez)
      simp only [List.cons.injEq] at this
      have := congrArg UInt64.toNat ((numInj_sym lt).n this.2.2.1)
      simp only [UInt64.toNat_ofNat'] at this; omega)
    (fun _ _ _ t => fee_co fun e => t (same e)) (st _ (fee_closed hz))) r (fun t k cs => fee_atom hz (fun e => by
      obtain ⟨y, my, q⟩ := (i.born b1 mb1).tape.2
      have tp := List.any_eq_false.1 ((fair_read (show fair0 mde w = true from fr)).2 (hc.resolve_right cs)).1 y my
      have z : b1.tape = 0 := by rw [← q]; cases y <;> first | rfl | simpa [Ev.tape] using tp
      have := k b1 mb1
      injection e with e; simp only [Birth.τ, z, ite_true] at e; omega) nofun) (fun _ _ => fee_atom hz nofun nofun)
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

theorem meets_refeeP (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) (K) {mde} (hc : mde = .fresh ∨ cap = none) :
    Solo (designP P two K cap) mde .refee := fun lt _ _ _ _ t =>
  refee_P (arch_faithful _ P _) hc hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hGap_sound _ two hP K (ord_of t) (numInj_sym lt) hl) ch).storeQ c (hGap_pub two K) (archQ a).1 (archQ a).2
end LedgerRules.Safe.X.PoolProfiles
#print axioms LedgerRules.Safe.X.PoolProfiles.meets_refeeP
