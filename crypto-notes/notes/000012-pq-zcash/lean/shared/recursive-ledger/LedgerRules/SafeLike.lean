import LedgerRules.SafeNodeLemmas
import LedgerRules.ProfileRefine
/-! Designs like the recursive design: its notes, bodies, state, keys, wallet and displays; free facts, witnesses, packs, block wrappers, relation,
    signed message, prover, strangers. Nodes are witnessed chains. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- the device's request: the recursive design's request, and whatever else is sent along -/
structure Rq (W : Type) : Type 1 where
  T : Type
  get : T → SReq W
  put : Plan W → T
  doc : T → Doc W
  law : ∀ p, get (put p) = p.q
@[reducible] def Rq.id : Rq W := ⟨SReq W, fun q => q, (·.q), dSReq, fun _ => rfl⟩
structure Ext (o : Ops W) (P : Par) (Hs : Hist) : Type 1 where
  low : W → U
  ar : List (Blk W) → Arch W (Hs.S W)
  (Blk Pack Fact Wit Op Ask : Type)
  docAsk : Ask → Doc W
  want : Ask → List (Nat × W)
  ask : (Acct → PK W) → Unit → List Blk → Acct × Note W → Pol → Option Ask → (Nat → W) → Option (Ask × Unit)
  dF : DecidableEq Fact
  docBlk : Blk → Doc W
  docPack : Pack → Doc W
  docWit : Wit → Doc W
  docOp : Op → Doc W
  docFact : Fact → Doc W
  apply : St W (Hs.S W) → Blk → Option (St W (Hs.S W) × List Fact × List (W × W))
  R : Fact → Wit → Option (List (W × W))
  postF : Op → List Fact → Option Fact
  post : Op → List (Fact × Wit) → Option (Fact × Wit)
  moves : Blk → (Fact → Option Wit) → Body W → Moves (Note W) W
  sign : W → SReq W → Option (Display (Note W) W × List (W × W))
  prove : (Acct → PK W) → Unit → List Blk → Plan W → List (W × W) → List Pack → Nat → Nat → (Nat → W) →
    Option (Pack × List (Step Fact Wit Op) × Unit)
  job : (Acct → PK W) → List Blk → Plan W → List (W × W) → Nat → Nat → Doc W × List (W × W)
  serve : List Blk → Ask → (Nat → W) → List (Step Fact Wit Op) × Option Pack
  store : List Blk → List (Step Fact Wit Op)
  rowKey : Fact → Option (Nat × Option W × Option W)
  absorb : (Acct → PK W) → Unit → List Blk → List Fact → Unit
  packTxs : Pack → List (Body W)
  claims : Pack → List Fact × List (W × W)
  agg : List Blk → AggOp → List Pack → (Nat → W) → Option (Pack × List (Step Fact Wit Op))
  mkBlk : List Blk → List Pack → Blk
  /-- the recursive design's block inside a block; the same along a chain -/
  blk : Blk → ChainCircuits.Blk W
  chs : List Blk → List (ChainCircuits.Blk W)
  /-- for the proofs: the recursive design's witnesses read off a table, the signed message and its calls, the calls of a witness -/
  lk : Blk → (Fact → Option Wit) → Look W
  msg : SReq W → W
  sigC : SReq W → List (Call W)
  wit : SC o P Hs → Fact × Wit → List (Call W)
  bare : Fact → Bool := fun _ => false
  rq : Rq W := .id
def coreX (X : Ext o P Hs) : Core W := let c := coreAt o P Hs X.low X.ar
  { coreAt o P Hs X.low X.ar with
    Blk := X.Blk, docBlk := X.docBlk, txs := fun b => c.txs (X.blk b), tagOf := fun ch b => c.tagOf (X.chs ch) (X.blk b),
    accept := fun k d ch => c.accept k d (X.chs ch), part := fun k d ch => c.part k d (X.chs ch), Ask := X.Ask, docAsk := X.docAsk, want := X.want, ask := X.ask,
    Pack := X.Pack, Fact := X.Fact, Wit := X.Wit, Op := X.Op, dF := X.dF, docPack := X.docPack, docWit := X.docWit,
    docOp := X.docOp, docFact := X.docFact, apply := X.apply, R := X.R, postF := X.postF, post := X.post, moves := X.moves,
    SReq := X.rq.T, docSReq := X.rq.doc, sreq := fun p _ => X.rq.put p, sign := fun sd q => X.sign sd (X.rq.get q), prove := X.prove, job := X.job, serve := X.serve, store := X.store, rowKey := X.rowKey, absorb := X.absorb,
    packTxs := X.packTxs, claims := X.claims, agg := X.agg, mkBlk := X.mkBlk, bare := X.bare }
theorem sign_put {X : Ext o P Hs} (sd p i) : (coreX X).sign sd ((coreX X).sreq p i) = X.sign sd p.q := congrArg _ (X.rq.law p)
/-- what a design like the recursive design owes -/
structure Like (X : Ext o P Hs) : Prop where
  ar : ∀ ch s, Chain o P Hs ch s → (X.ar ch).views = views o P ch ∧ (X.ar ch).leaves = leaves o P ch
  chs : ∀ ch, X.chs ch = ch.map X.blk
  apply : ∀ {s b r}, X.apply s b = some r → ChainCircuits.apply o P Hs s (X.blk b) = .ok r.1
  moves : ∀ b l t, X.moves b l t = moves o P (X.blk b) (X.lk b l) t
  sign : ∀ {sd q Dp ss}, X.sign sd q = some (Dp, ss) → ∃ chk ss', ChainCircuits.sign o P box chk sd q = some (Dp, ss') ∧
    ∀ y ∈ ss, ∃ y' ∈ ss', y.1 = y'.1 ∧ (y'.2 = q.msg o P → y.2 = X.msg q)
  /-- refinement: the evidence that apply demands gives the box's facts -/
  wd : ∀ {N : Slot o P Hs} {D Hon Pr s b r look}, Cx o P D → Log o P X.sigC D Pr → X.apply s b = some r →
    (∀ f ∈ r.2.1, ∃ w, look f = some w ∧ ∃ sg, X.R f w = some sg ∧ (∀ y ∈ sg, Box X.msg Hon Pr y) ∧ X.wit N.sc (f, w) ⊆ D) →
    (∀ y ∈ r.2.2, Box X.msg Hon Pr y) → ∀ y ∈ (X.blk b).flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (SgOf o P Hon Pr) D (X.lk b look) f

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
/-- A chain that is witnessed in the games' sense (Wch) is witnessed in the sense of the safety theorems (COk). -/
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
end LedgerRules.Safe.X
