import LedgerRules.LikeProfileGames
import LedgerRules.ServiceSigner
/-! Designs whose plans are signed and proved with their cc words. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X.SignedPlans
open LedgerRules.ChainCircuits List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
def coreX (X : Ext o P Hs) : Core W := let c := Safe.X.coreX X
  { Safe.X.coreX X with
    head := fun b => { c.head b with memo := (Body.toHd b).rest.memo }
    sign := fun sd q => (c.sign sd q).map fun r => ({ r.1 with memo := (X.rq.get q).hd.rest.memo }, r.2)
    sreq := fun p => c.sreq (Plan.fin o P p), prove := fun ks dk ch p => c.prove ks dk ch (Plan.fin o P p), job := fun ks ch p => c.job ks ch (Plan.fin o P p) }
variable (o P) in
def disp (q : SReq W) : Display (Note W) W := { q.display o P with memo := q.hd.rest.memo }
theorem fin_get (p : Plan W) : (p.fin o P).q.hd.cc = p.cc o P ∧ (p.fin o P).q.hd.rest = p.q.hd :=
  have := put_get P (h := p.q.hd) (cc := p.cc o P) (by simp [Plan.cc]); ⟨this.1, this.2.1⟩
theorem sign_put {X : Ext o P Hs} (sd p i) : (coreX X).sign sd ((coreX X).sreq p i) =
    (X.sign sd (p.fin o P).q).map fun r => ({ r.1 with memo := (p.fin o P).q.hd.rest.memo }, r.2) :=
  by rw [← X.rq.law]; rfl
theorem sign_fin {X : Ext o P Hs} (lx : Like X) {sd p i D ss} (h : (coreX X).sign sd ((coreX X).sreq p i) = some (D, ss)) :
    ∃ chk D' ss', ChainCircuits.sign o P box chk sd (p.fin o P).q = some (D', ss') ∧ D'.txid = D.txid := by
  obtain ⟨⟨_, _⟩, e, q⟩ := Option.map_eq_some_iff.1 ((sign_put ..).symm.trans h)
  obtain ⟨_, _, s, _⟩ := lx.sign e
  cases q; exact ⟨_, _, _, s, rfl⟩
variable {X : Ext o P Hs} {N : Slot o P Hs} {D : List (Call W)} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)}
  {ls : List (LedgerRules.Link (coreX X))} {i : Nat} {n : Node (coreX X)} {pl : Nat → W → Bool} {Sg : W × W → Prop}
def toW (l : LedgerRules.Link (coreX X)) : WBlk W := (X.blk l.blk, X.lk l.blk (LedgerRules.look l.tab), l.id)
variable (X) in
def ex (pl : Nat → W → Bool) (z : WB W) : Exec (coreX X) := ⟨(coreX X).head z.b, z.mv o P, z.id, z.t / P.E, pl z.id (z.b.m o P)⟩
variable (E w G) in
/-- the device of au ran on q and signed -/
def PrX (au : W) (q : SReq W) : Prop := ∃ p Dp ss, (∃ s, Pressed E w G p s Dp ss ∧ X.rq.get s = q) ∧ q.tau = none ∧ au = box.au o (E.seed p)
variable (E w G) in
abbrev SgX : W × W → Prop := SgOf o P (honestKey E w · = true) (PrX E w G)
theorem wch_chain (lx : Like X) (h : Wch E w ls i n) : Chain o P Hs ((ls.map toW).map (·.1)) n.st := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ a _ _ _ _ _ _ ih => exact .cons ih (lx.apply a)
theorem wch_wd {Hon Pr} (lx : Like X) (c : Cx o P D) (L : Log o P X.sigC D Pr) (sg : ∀ y, SigOk E w y → Box X.msg Hon Pr y)
    (k : (wits w).flatMap (X.wit N.sc) ⊆ D) (h : Wch E w ls i n) :
    ∀ l ∈ ls.map toW, ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (SgOf o P Hon Pr) D l.2.1 f := by
  induction h with
  | nil => nofun
  | @cons _ _ _ l _ _ _ _ _ _ _ a cv g cl _ _ _ ih =>
    refine forall_mem_cons.2 ⟨lx.wd c L a (fun f mf => ?_) fun y m => sg y (cl y m), ih⟩
    obtain ⟨x, mx, rfl⟩ := mem_map.1 (cv.1 ▸ mf : f ∈ l.tab.map Prod.fst)
    obtain ⟨m, s, r, ok⟩ := g x mx
    exact ⟨x.2, cv.2 x mx, s, r, fun y my => sg y (ok y my), fun _ q => k (mem_flatMap.2 ⟨x, m, q⟩)⟩
theorem wch_head (h : Wch E w ls i n) : n.exec.map (·.head) = (mkZ o P (ls.map toW)).map fun z => (coreX X).head z.b := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => rw [map_cons, mkZ, map_append, map_append, ih, Link.heads, blkZ, map_map]; exact congrArg _ (map_map ..)
theorem wch_pl (h : Wch E w ls i n) : ∃ pl : Nat → W → Bool, ∀ l ∈ ls, pl l.id = l.pl := by
  induction h with
  | nil => exact ⟨fun _ _ => false, nofun⟩
  | @cons _ _ _ l _ _ _ _ h lt _ _ _ _ _ _ _ _ ih =>
    obtain ⟨pl, e⟩ := ih
    refine ⟨fun i => if i = l.id then l.pl else pl i, forall_mem_cons.2 ⟨by simp, fun x m => ?_⟩⟩
    have := h.le.2 x.id (h.path_eq ▸ mem_append_left _ (mem_map_of_mem m))
    simp [show x.id ≠ l.id by omega, e x m]
theorem wch_exec (lx : Like X) (c : Cx o P D) (h : Wch E w ls i n) (hp : ∀ l ∈ ls, pl l.id = l.pl)
    (p : ∀ z ∈ mkZ o P (ls.map toW), BOk box N Sg D z)
    (wd : ∀ l ∈ ls.map toW, ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N Sg D l.2.1 f) : n.exec = (mkZ o P (ls.map toW)).map (ex X pl) := by
  induction h with
  | nil => rfl
  | @cons ls _ _ l _ _ _ _ h _ ep _ _ _ _ _ _ _ ih =>
    rw [map_cons, mkZ] at p ⊢
    rw [map_append, ← ih (fun l m => hp l (.tail _ m)) (fun z m => p z (mem_append_left _ m)) fun l m => wd l (.tail _ m), blkZ, map_map]
    refine congrArg _ ((map_map ..).trans (map_congr_left fun y my => ?_))
    have mz := mem_map_of_mem (f := fun y => wbOf o P (toW l).2.1 y.1 (ancIn o (toW l).1 y.1) (map toW ls).length (toW l).2.2) my
    obtain ⟨y', my', e1, e2⟩ := mem_blkZ mz
    have e3 : y.1 = y'.1 := congrArg WB.b e2
    have b := p _ (mem_append_right _ mz)
    have := moves_eq (n := (map toW ls).length) (id := l.id) c.ok (b.cells c).1 (e3 ▸ e1 ▸ wd _ (.head _) y' my')
      fun a m s => let ⟨_, _, q⟩ := b.ap m; q.real s
    replace this := (lx.moves ..).trans this
    simp only [Function.comp, ex, ep, nextEpoch, h.chain_eq, length_map, ← hp l (.head _)] at this ⊢
    congr 1

variable (c : Cx o P D)
include c
/-- the end of a witnessed chain of the game is a witnessed chain -/
theorem wch_ok (lx : Like X) (h : Wch E w ls i n) (k1 : chainC N.sc (X.chs n.chain) ⊆ D)
    (wd : ∀ l ∈ ls.map toW, ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N Sg D l.2.1 f) :
    ∃ Z pl, COk box N Sg D (leaves o P (X.chs n.chain)) (views o P (X.chs n.chain)) Z ∧
    n.exec = Z.map (ex X pl) ∧ Chain o P Hs (X.chs n.chain) n.st := by
  have e : X.chs n.chain = (ls.map toW).map (·.1) := (lx.chs _).trans (by rw [h.chain_eq, map_map]; exact map_map ..)
  have co := h.coins
  rw [← pairwise_map (f := fun x : Exec _ => x.head) (R := fun x y => x.ext.coin ≠ 0 → x.ext.coin ≠ y.ext.coin), wch_head h,
    pairwise_map] at co
  have H := link c (wch_chain lx h) (e ▸ k1) wd co
  obtain ⟨pl, hp⟩ := wch_pl h
  exact ⟨_, pl, e ▸ H, wch_exec lx c h hp (fun z q => (H.body z q).1) wd, e ▸ wch_chain lx h⟩
theorem ex_reads {z} (h : BOk box N Sg D z) : (ex X pl z).mv.ins.map sv = (z.sps o P).map (fun a => (a.cm o P, a.p.v.toNat)) ∧
    (ex X pl z).made = (z.mks o P).map fun n => (n.cm o, n.v.toNat) := by
  refine ⟨(map_map ..).trans (map_congr_left fun a m => Prod.ext (note_cm (mem_filter.1 m).2) rfl), ?_⟩
  simp only [Exec.made, ex, WB.mv, WB.mks, map_append, map_map, map_cons, map_nil, (h.chg c).1]
  refine congrArg (· ++ _) (map_congr_left fun a m => ?_)
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨_, _, p⟩ := h.ap m
  exact Prod.ext (p.out c s).1 rfl
theorem led {lv vs Z} (H : COk box N Sg D lv vs Z) : Led (Z.map (ex X pl)) := by
  have b := fun y (m : y ∈ Z.reverse) => (H.body y (mem_reverse.1 m)).1
  have := Led.of_laws (ex := ex X pl) (H.laws c) ⟨fun y m => .of_eq (ex_reads c (b y m)).1, fun y m => .of_eq (ex_reads c (b y m)).2⟩
    (fun y m => by
      have := (b y m).bal c
      rw [← cast_sum, ← cast_sum] at this
      refine (congrArg List.sum (map_map ..)).trans (this.trans ?_)
      simp [totalS, ex, WB.mv, Function.comp_def]; rfl)
    fun y m z m' => (b y m).m_share c (b z m')
  rwa [reverse_reverse] at this
end
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ext o P Hs}
  (N : Slot o P Hs) (D : List (Call W)) (E : Env W) (w : World (coreX X)) (G : Ghost (coreX X))

/-- an executed transaction is a witnessed body -/
def Ex (x : Exec (coreX X)) (z : WB W) : Prop :=
  BOk box N (SgX E w G) D z ∧ x.head = (coreX X).head z.b ∧ x.mv = z.mv o P ∧ x.epoch ≤ z.b.x.toNat + 1
def Linked : Prop := ∀ n ∈ w.nodes, ∀ x ∈ n.exec, ∃ z, Ex N D E w G x z
def auC (o : Ops W) (sd : W) : List (Call W) := [(0, [o.H DomainTagNumber.key [sd]]), (DomainTagNumber.key, [sd])]
/-- the clear calls of device runs that signed, of accounts and of named notes -/
def clearC (S : SC o P Hs) : List (Call W) :=
  (G.Q.filter fun y => ((coreX X).sign (E.seed y.1) y.2).isSome).flatMap (fun y => devC S (box.au o (E.seed y.1)) (X.rq.get y.2) ++ X.sigC (X.rq.get y.2)) ++
  E.accts.flatMap (fun a => keyC o (pak o box (E.seed a.1) a.2) ++ auC o (E.seed a.1)) ++ (allNotes w).flatMap (noteC o)
/-- the host's calls behind the plans -/
def plansC : List (Call W) := G.B.flatMap (fun y => draftC o y.x.plan.dr) ++ w.planL.flatMap fun y => linkC o P y.1.plan.prev
variable (X) in
/-- the box's key of an account is its authority word; parties have distinct words -/
structure Keys : Prop where
  vk : ∀ a ∈ E.accts, vkOf (coreX X) E a = box.au o (E.seed a.1)
  inj : ∀ a ∈ E.accts, ∀ b ∈ E.accts, box.au o (E.seed a.1) = box.au o (E.seed b.1) → a.1 = b.1
variable {N D E w G} (c : Cx o P D) (k : clearC E w G N.sc ⊆ D)
include c k
omit c in
theorem acct {a} (m : a ∈ E.accts) : keyC o (pak o box (E.seed a.1) a.2) ⊆ D ∧ auC o (E.seed a.1) ⊆ D :=
  append_subset.1 fun _ y => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, m, y⟩)))
theorem keys_ok (pub : E.pub = fun x => o.H 0 [x]) (sd : ∀ a ∈ E.accts, ∀ b ∈ E.accts, E.seed a.1 = E.seed b.1 → a.1 = b.1) :
    Keys X E := ⟨fun a _ => by rw [vkOf, pub]; rfl, fun a ma b mb e => sd a ma b mb <| by
  have x := (acct k ma).2; have y := (acct k mb).2
  exact (cons.inj (c.nc.args (x (.tail _ (.head _))) (y (.tail _ (.head _)))
    (cons.inj (c.nc.args (x (.head _)) (y (.head _)) e).2).1).2).1⟩
theorem nidInj : NidInj w := fun a ma b mb e =>
  c.note (fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨a, ma, y⟩))) (fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨b, mb, y⟩))) e
omit k in
theorem sameId (L : Linked N D E w G) : SameId w := fun n mn n' mn' x mx y my e => by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨z', h', a', b', _⟩ := L n' mn' y my
  rw [a, a'] at e ⊢; rw [b, b']
  obtain ⟨hd, i, u, _⟩ := c.same_id c h h' e
  refine ⟨?_, ?_, ?_, .of_eq i, .of_eq u⟩ <;> simp only [coreX, Safe.X.coreX, coreAt, hd]
variable (lx : Like X)
include lx
theorem signed {p t Dp ss} (m : (p, t) ∈ G.Q) (e : (coreX X).sign (E.seed p) t = some (Dp, ss)) : let q := X.rq.get t; Dp = disp o P q ∧
    ((∀ y ∈ ss, q.tau = none ∧ y = (box.au o (E.seed p), X.msg q)) ∧ q.cells ≠ [] ∧ X.sigC q ⊆ D) ∧
    ∃ ks, Dev o P D (q.tau.getD (box.au o (E.seed p))) q ks := by
  obtain ⟨⟨_, _⟩, e0, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨_, ss', e', g⟩ := lx.sign e0
  have s := append_subset.1 fun _ y => k (mem_append_left _ (mem_append_left _
    (mem_flatMap.2 ⟨(p, t), mem_filter.2 ⟨m, Option.isSome_iff_exists.2 ⟨_, e⟩⟩, y⟩)))
  obtain ⟨a, b, d⟩ := c.sign (N := N) e' s.1
  refine ⟨a ▸ rfl, ⟨fun y my => ?_, sign_some c.ok e', s.2⟩, _, d⟩
  obtain ⟨y', m', e1, e2⟩ := g y my
  obtain ⟨t, rfl⟩ := b y' m'
  exact ⟨t, Prod.ext e1 (e2 rfl)⟩
theorem pressed {p t Dp ss} (h : Pressed E w G p t Dp ss) : let q := X.rq.get t; Dp = disp o P q ∧
    ((∀ y ∈ ss, q.tau = none ∧ y = (box.au o (E.seed p), X.msg q)) ∧ q.cells ≠ [] ∧ X.sigC q ⊆ D) ∧
    ∃ ks, Dev o P D (q.tau.getD (box.au o (E.seed p))) q ks := by
  obtain ⟨⟨D0, s0⟩, e, t⟩ := Option.map_eq_some_iff.1 h.sign
  cases t
  exact (signed c k lx h.req e).imp_right (·.imp_left (·.imp_left fun b y m => b y (mem_filter.1 m).1))
theorem logX : Log o P X.sigC D (PrX E w G) := ⟨fun _ _ ⟨_, _, _, ⟨_, pr, g⟩, t, e⟩ => by
  subst g; exact let ⟨_, u, d⟩ := pressed c k lx pr; ⟨by rw [t] at d; exact e ▸ d, u.2⟩, fun _ _ ⟨_, _, _, _, t, _⟩ => t⟩
theorem boxX (i : Inv E w G) (y) (h : SigOk E w y) : Box X.msg (honestKey E w · = true) (PrX E w G) y := fun hn => by
  obtain ⟨p, q, Dp, ss, pr, ms⟩ := i.log _ (h.log hn)
  obtain ⟨t, rfl⟩ := (pressed c k lx pr).2.1.1 _ ms
  exact ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, t, rfl⟩, rfl⟩
omit k lx in
theorem agrees {x z au q ks} (e : Ex N D E w G x z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) : Agrees x (disp o P q) := by
  obtain ⟨h, a, b, ep⟩ := e
  have s := c.shown h d hd
  refine ⟨?_, ?_, ?_, ?_, fun e m => ?_, ?_, fun m e => ?_, fun e => ?_, ?_, b ▸ s.conds, .inl ?_⟩
  iterate 4 simp only [a, disp, SReq.display, coreX, Safe.X.coreX, coreAt, hd]
  · obtain ⟨y, my, rfl⟩ := mem_map.1 (min?_mem m)
    have := UInt64.le_iff_toNat_le.1 (s.win y my); omega
  · exact (by omega : ∀ a b d : Int, a = b + d + (a - b - d)) (sumV (q.acts true)) (sumV (q.acts false)) (sumV (q.chg o P).toList)
  · obtain ⟨f, g, u, _⟩ := s.chg m e
    rw [a, b, u]
    refine ⟨f, rfl, ?_, rfl⟩
    show (UInt64.ofNat (m.v.toNat - z.b.fee.toNat)).toNat + z.b.fee.toNat = m.v.toNat
    have := UInt64.le_iff_toNat_le.1 g
    rw [← UInt64.toNat_sub_of_le _ _ g, UInt64.ofNat_toNat, UInt64.toNat_sub_of_le _ _ g]; omega
  · have : q.chg o P = none := e
    simp [disp, SReq.display, this]
  · exact b ▸ s.inz
  · have : (z.mv o P).ins.length + (z.mv o P).outs.length ≤ (disp o P q).rest + (disp o P q).ins.length +
        (disp o P q).outs.length + (disp o P q).conds.length := by
      have := s.rest; simp only [disp, SReq.display, hd, length_map]; omega
    exact b ▸ this

/-- Every executed transaction is covered by presses of the owners of its honest inputs and coin. -/
theorem covered (i : Inv E w G) (L : Linked N D E w G) (l : Leds w) (ky : Keys X E) :
    Covered E w := fun n mn x mx => by
  obtain ⟨z, e⟩ := L n mn x mx
  have ⟨h, a, b, _⟩ := e
  let R := fun (y : Nat × Display (Note W) W) s => ∃ q ss, Pressed E w G y.1 q y.2 ss ∧ (X.rq.get q).hd = z.b.toHd ∧ s = rng (X.rq.get q)
  let Hn := fun j t => ∃ m ∈ insOf (z.ks o P j), honestAcct E w m = some t
  have opn : ∀ {j t}, Hn j t → t ∈ E.accts ∧ t.1 ∉ w.bad ∧ keyC o (pak o box (E.seed t.1) t.2) ⊆ D ∧ ∃ y ∈ z.cell o P j,
      y.p.sp = true ∧ (y.note o P).pk = (pak o box (E.seed t.1) t.2).pk o P := fun {j t} ⟨m, mm, ht⟩ => by
    obtain ⟨ma, pk, hon⟩ := honestAcct_some ht
    have := ins_cells (o := o) (P := P) (z := z) [j]
    rw [flatMap_singleton, flatMap_singleton] at this; rw [this] at mm
    obtain ⟨y, my, rfl⟩ := mem_map.1 mm
    exact ⟨ma, hon, (acct k ma).1, y, (mem_filter.1 my).1, (mem_filter.1 my).2, pk.symm⟩
  have own : ∀ {y s j t}, R y s → j ∈ s → Hn j t → y.1 = t.1 := fun ⟨q, ss, p, hd, es⟩ r ht => by
    obtain ⟨ma, _, kc, y, my, sp, pk⟩ := opn ht
    obtain ⟨t', ma', ep⟩ := p.party
    obtain ⟨_, _, _, d⟩ := pressed c k lx p
    have := c.press_owner h d hd (es ▸ r) my sp kc pk
    rw [d.tmp (ne_nil_of_mem ((c.shown h d hd).spend (es ▸ r) my sp))] at this
    exact ep ▸ ky.inj _ ma' _ ma (ep ▸ this)
  refine cover_of_ranges z.c (fun j => insOf (z.ks o P j)) (fun j => outsOf (z.ks o P j))
    (fun y s => R y s ∧ ((∃ j ∈ s, ∃ t, Hn j t) ∨ y.1 = coinOwner x.head.ext.coin)) ((l n mn).ins_nodup mx)
    (.of_eq (b ▸ mv_ins.trans filterMap_flatMap)) (.of_eq (b ▸ (c.mv_outs h).trans filterMap_flatMap)) ?_ ?_ (fun j lt m mm t ht => ?_) (fun odd => ?_) ?_
  · rintro y _ ⟨⟨q, ss, p, hd, rfl⟩, _⟩
    obtain ⟨u, _, _, d⟩ := pressed c k lx p
    have s := c.shown h d hd
    exact ⟨p.press, nodup_range', s.sub, u ▸ agrees c e d hd, u ▸ .of_eq (s.ins.trans filterMap_flatMap),
      u ▸ (Perm.of_eq (s.outs.trans filterMap_flatMap)).subperm, u ▸ s.last.1⟩
  · rintro y s y' s' ⟨r, v⟩ ⟨r', v'⟩ u mu mu'
    have es : s = s' := by
      obtain ⟨q, ss, p, hd, rfl⟩ := r; obtain ⟨q', ss', p', hd', rfl⟩ := r'
      obtain ⟨_, _, _, d⟩ := pressed c k lx p; obtain ⟨_, _, _, d'⟩ := pressed c k lx p'
      exact c.ranges h d d' hd hd' mu mu'
    subst es
    have g : (∃ j ∈ s, ∃ t, Hn j t) → y.1 = y'.1 := fun ⟨_, mj, _, ht⟩ => (own r mj ht).trans (own r' mj ht).symm
    exact ⟨rfl, v.elim g fun v => v'.elim g fun v' => v.trans v'.symm⟩
  · obtain ⟨ma, hon, kc, y, my, sp, pk⟩ := opn ⟨m, mm, ht⟩
    have au : (z.sw j).au = box.au o (E.seed t.1) := c.owner h lt my sp kc pk
    obtain ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, tn, _⟩, em⟩ := (h.s j lt).2.2 (any_eq_true.2 ⟨t, ma, by simp [hon, au, ky.vk t ma]⟩)
    obtain ⟨_, u, _, d⟩ := pressed c k lx pr
    obtain ⟨hd, r⟩ := c.press_range h d lt tn em.symm
    have g : R (p, Dp) (rng (X.rq.get q)) := ⟨q, _, pr, hd, rfl⟩
    exact ⟨_, _, ⟨g, .inl ⟨j, r, t, m, mm, ht⟩⟩, own g r ⟨m, mm, ht⟩, r⟩
  · obtain ⟨_, _, wc⟩ := i.wch mn
    obtain ⟨y, my, ⟨v, t⟩, _⟩ := (wc.ext mx).2 odd
    obtain ⟨q, ss, p⟩ := i.press y my
    obtain ⟨u, _, _, d⟩ := pressed c k lx p
    rw [u, a] at t
    exact ⟨y, _, ⟨⟨q, ss, p, c.dev_hd h d t, rfl⟩, .inr v⟩, v⟩
  · rintro y _ y' _ ⟨⟨q, ss, p, hd, rfl⟩, _⟩ ⟨⟨q', ss', p', hd', rfl⟩, _⟩ _ u v
    obtain ⟨a, _, _, d⟩ := pressed c k lx p; obtain ⟨a', _, _, d'⟩ := pressed c k lx p'
    rw [a] at u; rw [a'] at v
    exact ⟨_, (c.shown h d hd).pay u, (c.shown h d' hd').pay v⟩
omit k lx in
theorem born_built (i : Inv E w G) {y} (my : y ∈ G.B) : Drafted o y.x.req y.x.plan.dr ∧ Built o P y.x.req y.x.plan.dr y.x.plan := by
  obtain ⟨_, _, _, _, _, pt⟩ := (i.born y my).made
  obtain ⟨pl, bd, e⟩ := Option.map_eq_some_iff.1 pt
  obtain ⟨d, a, b⟩ := Option.bind_eq_some_iff.1 bd
  obtain ⟨a, m⟩ := drafted c.ok a
  obtain ⟨b, e⟩ := closed c.ok a m ((Prod.mk.inj e).1 ▸ b)
  rw [e]; exact ⟨⟨a.1, a.2, a.3, a.4⟩, b.1, b.2, b.3, b.4⟩
omit k lx in
theorem plan_built (i : Inv E w G) {j r} (hr : w.plan? j = some r) (cl : r.closed = true) :
    ∃ y ∈ G.B, y.r = j ∧ Built o P r.req y.x.plan.dr r.plan ∧ r.plan.outs = r.plan.q.acts false := by
  obtain ⟨y, my, yr, po⟩ := i.plan j r hr
  obtain ⟨_, _, _, jn, _⟩ := po.join cl
  obtain ⟨a, b⟩ := born_built c i my
  simp only [coreX, Safe.X.coreX, coreAt] at jn; split at jn
  · obtain ⟨p, jn, e⟩ := Option.map_eq_some_iff.1 jn
    have := (closed c.ok (d := { y.x.plan.dr with hd.memo := y.x.plan.q.hd.memo }) ⟨a.1, a.2, a.3, a.4⟩ b.memo jn).1
    rw [← e, po.same.2.2.1]; exact ⟨y, my, yr, ⟨this.1, this.2, this.3, this.4⟩, rfl⟩
  · cases jn
theorem planMatch (i : Inv E w G) (L : Linked N D E w G) : PlanMatch w := fun n mn x mx j r hr t => by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨y, my, _, po⟩ := i.plan j r hr
  obtain ⟨cl, Dp, ss, p, t⟩ := po.of_id t
  obtain ⟨rfl, _, _, d⟩ := signed c k lx (po.req cl) p
  erw [X.rq.law] at d t
  have hd : (r.plan.fin o P).q.hd = z.b.toHd := c.dev_hd h d (a ▸ t :)
  have s := c.shown h d hd
  obtain ⟨_, _, _, ⟨rg, me, _⟩, ou⟩ := plan_built c i hr cl
  replace rg : rng (r.plan.fin o P).q = range (r.plan.fin o P).q.hd.As.length := rg
  rw [← (fin_get (o := o) (P := P) r.plan).2] at me
  rw [hd] at rg me
  obtain ⟨m, em⟩ := Option.isSome_iff_exists.1 (s.last.2 (rg ▸ mem_range.2 (Nat.sub_lt (c.cells h).1 Nat.one_pos)))
  rw [a, b]
  refine ⟨me, .of_eq ?_, .of_eq ?_⟩
  · rw [c.mv_outs h]; exact (rg ▸ s.outs).symm.trans (congrArg _ ou.symm)
  · rw [(s.chg m em).2.2.1]
    show _ = ((r.plan.q.chg o P).toList.map _).map _
    rw [show r.plan.q.chg o P = some m from em]; rfl
theorem no_authority_K {mde} (i : Inv E w G) (L : Linked N D E w G) (l : Leds w) (ky : Keys X E) :
    win mde E w .authority = false := no_authority (covered c k lx i L l ky)
theorem no_nm_K {mde} (i : Inv E w G) (L : Linked N D E w G) : win mde E w .nm = false :=
  no_nm (nidInj c k) (sameId c L) (planMatch c k lx i L)
omit c lx in
theorem named {m} (h : m ∈ allNotes w) : noteC o m ⊆ D := fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨m, h, y⟩))
/-- GRAFT. A transaction makes a note of honest plan r only if the payer pressed on it, is corrupted, or funds the plan
    with the coalition's own coin. -/
theorem graft_K (i : Inv E w G) (L : Linked N D E w G) (ky : Keys X E) (pc : plansC w G ⊆ D) {n} (mn : n ∈ w.nodes)
    {x} (mx : x ∈ n.exec) {s} (ms : s ∈ x.made) {r m} (es : m.cm o = s.1) (am : m ∈ allNotes w) (src : Src w G r m) :
    ∃ y ∈ G.B, y.r = r ∧ ((∃ t ∈ w.presses, t.1 = y.x.p ∧ t.2.txid = x.head.txid) ∨ y.x.p ∈ w.bad ∨
      x.head.ext.coin = y.x.req.ext.coin ∧ x.head.ext.coin ≠ 0 ∧ x.head.ext.coin % 2 = 0) := by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨y, my, yr, sr⟩ : ∃ y ∈ G.B, y.r = r ∧ (m ∈ y.x.plan.dr.outs ∨
      ∃ l : Lk W, linkC o P l ⊆ D ∧ l.rho = y.x.plan.dr.rho ∧ m.psi = l.cell (val o) P) := by
    rcases src with ⟨y, my, yr, t⟩ | ⟨q, f, hq, t, u⟩ | ⟨q, hq, t, u⟩
    · exact ⟨y, my, yr, .inl ((born_built c i my).2.made.subset t)⟩
    · obtain ⟨y, my, yr, bq, _⟩ := plan_built c i hq t
      obtain ⟨k', mk, rfl⟩ := mem_map.1 u
      exact ⟨y, my, yr, .inr ⟨_, fun _ t => pc (mem_append_right _ (mem_flatMap.2 ⟨_, mem_planL.2 hq, t⟩)),
        bq.chg.1, bq.chg.2 k' (Option.mem_toList.1 mk)⟩⟩
    · obtain ⟨y, my, yr, po⟩ := i.plan r q hq
      rw [po.same.2.2.2.2.1 t, (i.born y my).align] at u
      obtain ⟨_, v, e⟩ := mem_map.1 u
      obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨y, my, yr, .inl ((born_built c i my).2.made.subset (align_mem v))⟩
  obtain ⟨_, _, _, _, fu, _⟩ := (i.born y my).made
  obtain ⟨mk, mm, em⟩ : ∃ t ∈ z.mks o P, t.cm o = s.1 := mem_map.1 <| by
    have : s ∈ (z.mv o P).outs ++ (z.mv o P).chg := by rw [Exec.made, b] at ms; exact ms
    have := mem_map_of_mem (f := Prod.fst) this
    rw [(h.words c).1]; simpa only [WB.mv, map_append, map_map, map_cons, map_nil, Function.comp_def] using this
  refine ⟨y, my, yr, ?_⟩
  rcases c.graft h (born_built c i my).1 (fun _ t => pc (mem_append_left _ (mem_flatMap.2 ⟨y, my, t⟩)))
    (fun t mt => let ⟨_, _, _, cr⟩ := fu t mt; named k (i.creditIn _ cr)) (named k am) sr mm (em.trans es.symm) with ⟨t, mt, sp⟩ | ⟨nz, e⟩
  · refine (Classical.em _).symm.imp (fun hon => ?_) .inl
    obtain ⟨ep, _, _, cr⟩ := fu t mt
    obtain ⟨ma, _, _, _, _, _, ac, _⟩ := i.credit _ cr
    have pk : t.2.pk = (pak o box (E.seed t.1.1) t.1.2).pk o P := by
      simp only [coreX, Safe.X.coreX, coreAt, accept, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ac; exact ac.1.1
    obtain ⟨v, mv, ev⟩ := mem_map.1 sp
    obtain ⟨msg, sg, au⟩ := c.authority h mv (acct k ma).1 (ev ▸ pk)
    obtain ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, tn, ea⟩, em⟩ := sg (any_eq_true.2 ⟨t.1, ma, by simp [hon, ep, ky.vk _ ma, pak, pakV]⟩)
    obtain ⟨rfl, u, _, d⟩ := pressed c k lx pr
    obtain ⟨t', ma', e'⟩ := pr.party
    exact ⟨_, pr.press, ep ▸ e' ▸ ky.inj _ ma' _ ma (e' ▸ ea.symm),
      by rw [a]; exact congrArg (Hd.m o P) (au _ _ _ d tn em.symm).2.1⟩
  · have e : x.head.ext.coin = y.x.req.ext.coin := by rw [a]; exact e
    refine (Nat.mod_two_eq_zero_or_one _).symm.imp (fun v => ?_) fun v => .inr ⟨e, e ▸ nz, v⟩
    obtain ⟨_, _, wc⟩ := i.wch mn
    obtain ⟨t, mt, ⟨u, tx⟩, _⟩ := (wc.ext mx).2 v
    exact ⟨t, mt, u.trans (e ▸ ((i.born y my).coin.resolve_left nofun).resolve_left (by omega)), tx⟩
theorem no_graft_K {mde} (i : Inv E w G) (L : Linked N D E w G) (ky : Keys X E) (pc : plansC w G ⊆ D) :
    win mde E w .graft = false := Bool.eq_false_iff.2 fun g => by
  obtain ⟨_, n, mn, x, mx, s, ms, r, m, es, am, src, ⟨_, _, no⟩, ⟨q, hq, nb, cn⟩, _⟩ := i.graft g
  obtain ⟨y, my, rfl, h⟩ := graft_K c k lx i L ky pc mn (fresh_sub mx) ms es am src
  obtain ⟨y', my', e, po⟩ := i.plan _ q hq
  have : y' = y := inj_on_of_nodup_map (f := Birth.r) (pairwise_map.2 (Pairwise.imp (fun v => Nat.ne_of_lt v.2) i.rise)) my' my e
  subst this
  rw [po.same.1] at nb; rw [po.same.2.2.1] at cn
  rcases h with ⟨t, mt, a, b⟩ | h | h
  · exact no t mt b q hq (po.same.1.trans a.symm)
  · exact nb h
  · omega
end
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ext o P Hs} {N : Slot o P Hs} {D : List (Call W)}
  {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)}
/-- the clear calls of a run: chains, devices, keys, named notes, Scan -/
def runB (N : SC o P Hs) (E : Env W) (w : World (coreX X)) (G : Ghost (coreX X)) : List (Call W) := w.nodes.flatMap (fun n => chainC N (X.chs n.chain)) ++ (clearC E w G N ++ plansC w G) ++
  w.credits.flatMap fun y => (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) :: openC o (keys (coreX X) E y.1.1 y.1) y.2.1

variable (lx : Like X) (c : Cx o P D) (k : runB N.sc E w G ++ (wits w).flatMap (X.wit N.sc) ⊆ D) (I : Inv E w G)
include lx c k I
/-- every node is a witnessed chain -/
theorem node_ok (m : n ∈ w.nodes) : ∃ Z pl, COk box N (SgX E w G) D (leaves o P (X.chs n.chain)) (views o P (X.chs n.chain)) Z ∧
    n.exec = Z.map (ex X pl) ∧ Chain o P Hs (X.chs n.chain) n.st := by
  obtain ⟨i, ls, h⟩ := I.wch m
  simp only [runB, append_subset] at k
  exact wch_ok c lx h (fun _ q => k.1.1.1 (mem_flatMap.2 ⟨n, m, q⟩)) (wch_wd lx c (logX c k.1.1.2.1 lx) (boxX c k.1.1.2.1 lx I) k.2 h)
theorem leds : Leds w := fun _ m => let ⟨_, _, H, e, _⟩ := node_ok lx c k I m; e ▸ led c H
theorem linked : Linked N D E w G := fun n m x mx => by
  obtain ⟨Z, pl, H, e, _⟩ := node_ok lx c k I m
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (e ▸ mx)
  exact ⟨z, (H.body z mz).1, rfl, rfl, H.age z mz⟩
omit lx c I in
theorem credit_calls {y} (m : y ∈ w.credits) : (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) ∈ D ∧ openC o (keys (coreX X) E y.1.1 y.1) y.2.1 ⊆ D :=
  cons_subset.1 fun _ q => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)))
/-- Scan is sound -/
theorem creditSound : CreditSound E w := fun y my n e => by
  obtain ⟨_, n', _, _, e', _, a, _⟩ := I.credit y my
  cases e.symm.trans e'
  obtain ⟨Z, pl, H, ex', ch⟩ := node_ok lx c k I (mem_of_getElem? e)
  have oc := (credit_calls k my).2
  change accept o P Hs (X.ar (X.chs n.chain)) _ _ = true at a
  simp only [accept, Arch.live, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, all_eq_true,
    (lx.ar _ _ ch).1, (lx.ar _ _ ch).2] at a
  obtain ⟨⟨pk, l, ml, m⟩, u⟩ := a
  obtain ⟨z, mz, x, mx, e1, _, e2, _⟩ := H.leaf_made c oc ml m
  refine ⟨pk, ex' ▸ mem_flatMap.2 ⟨_, mem_map_of_mem mz, (ex_reads c (H.body z mz).1).2 ▸ mem_map.2 ⟨x, mx, by rw [e1, e2]; rfl⟩⟩, fun q => ?_⟩
  obtain ⟨t, q, e3⟩ := mem_map.1 q
  obtain ⟨_, q1, q⟩ := mem_flatMap.1 q
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
  obtain ⟨a, ma, rfl⟩ := mem_map.1 q
  obtain ⟨g, mg, le, e4⟩ := H.spent_shows c oc pk mz ma ((note_cm (mem_filter.1 ma).2).symm.trans e3)
  obtain ⟨v, mv, mg⟩ := mem_flatMap.1 mg
  have := u v mv g mg
  rw [getElem?_map, getElem?_range (by omega), e4] at this
  simp at this
/-- credited notes of one class are one note -/
theorem clsInj : ClsInj w := fun n m x mx y my px py _ e => by
  obtain ⟨Z, pl, H, ex', _⟩ := node_ok lx c k I m
  have born : ∀ x ∈ w.credits, x.2.2 ∈ n.path → ∃ z ∈ Z, ∃ b ∈ z.mks o P, b.cm o = Note.cm o x.2.1 ∧ b.psi = x.2.1.psi := by
    intro x mx px
    obtain ⟨n', e', a⟩ := I.tree.anc n m _ px
    have : sv x.2.1 ∈ made n.exec := by rw [a, made_append]; exact mem_append_left _ (creditSound lx c k I x mx n' e').2.1
    obtain ⟨_, q1, q⟩ := mem_flatMap.1 this
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
    obtain ⟨b, mb, q⟩ := mem_map.1 ((ex_reads c (H.body z mz).1).2 ▸ q)
    have q : b.cm o = Note.cm o x.2.1 := congrArg Prod.fst q
    exact ⟨z, mz, b, mb, q, (c.cm ((H.body z mz).1.made c mb).1 ((credit_calls k mx).2 (.head _)) q).2.1⟩
  obtain ⟨z, mz, b, mb, e1, e2⟩ := born x mx px
  obtain ⟨z', mz', b', mb', e1', e2'⟩ := born y my py
  cases H.psi c mz mz' mb mb' (by rw [e2, e2', (c.two (credit_calls k mx).1 (credit_calls k my).1 e).2])
  exact nidInj (E := E) (G := G) (N := N) c (fun _ q => k (by simp [runB, q])) _ (I.creditIn x mx) _ (I.creditIn y my) (e1.symm.trans e1')
theorem sound (ev : EnvOk o E) : LedgerRules.Sound E w :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  ⟨leds lx c k I, creditSound lx c k I, nidInj c k', clsInj lx c k I, sameId c (linked lx c k I), planMatch c k' lx I (linked lx c k I),
    covered c k' lx I (linked lx c k I) (leds lx c k I) (keys_ok c k' ev.pub ev.seed)⟩
theorem no_win (ev : EnvOk o E) (mde) : ∀ g ∈ .graft :: integrity, win mde E w g = false :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  forall_mem_cons.2 ⟨no_graft_K c k' lx I (linked lx c k I) (keys_ok c k' ev.pub ev.seed) fun _ q => k (by simp [runB, q]),
    I.no_win (sound lx c k I ev)⟩
end
end LedgerRules.Safe.X.SignedPlans
