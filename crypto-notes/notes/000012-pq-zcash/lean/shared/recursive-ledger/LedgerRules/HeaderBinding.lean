import LedgerRules.LanePort
import LedgerRules.FactHomomorphism
/-! A header names one byte string: equal blkRoot gives equal pool bytes, or two listed calls collide. So a verdict other than
    'not this block' may be cached by header. No preimage of 0 is needed for blkRoot. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.HeaderBytes
open List Codec
theorem map_inj {f : α → β} : ∀ {u v : List α}, (∀ a ∈ u, ∀ b ∈ v, f a = f b → a = b) → u.map f = v.map f → u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, h, e => by
    rw [h a (.head _) b (.head _) (cons.inj e).1, map_inj (fun x m y n => h x (.tail _ m) y (.tail _ n)) (cons.inj e).2]
theorem split {f : α → γ} {g : β → γ} {v v' : List β} : ∀ {u u' : List α}, (∀ a ∈ u, ∀ b ∈ v', f a ≠ g b) → (∀ b ∈ v, ∀ a ∈ u', g b ≠ f a) →
    u.map f ++ v.map g = u'.map f ++ v'.map g → u.map f = u'.map f ∧ v.map g = v'.map g
  | [], [], _, _, e => ⟨rfl, e⟩
  | [], a :: _, _, k, e => by cases v; cases e; exact absurd (cons.inj e).1 (k _ (.head _) a (.head _))
  | a :: _, [], h, _, e => by cases v'; cases e; exact absurd (cons.inj e).1 (h a (.head _) _ (.head _))
  | _ :: _, _ :: _, h, k, e => have := split (fun x m => h x (.tail _ m)) (fun b m x n => k b m x (.tail _ n)) (cons.inj e).2
    ⟨by rw [map_cons, map_cons, this.1, (cons.inj e).1], this.2⟩
theorem chunks_len (C c) (l : List α) : (chunks C c l).length = c := by induction c generalizing l <;> simp_all [chunks]
theorem chunks_flat {C c} {l : List α} (h : l.length ≤ c * C) : (chunks C c l).flatten = l := by
  induction c generalizing l with
  | zero => exact (eq_nil_of_length_eq_zero (by omega)).symm
  | succ c ih => rw [chunks, flatten_cons, ih (by rw [length_drop, Nat.succ_mul] at *; omega), take_append_drop]
def flat (l : List (α × α)) : List α := l.flatMap fun g => [g.1, g.2]
theorem flat_inj : ∀ {u v : List (α × α)}, flat u = flat v → u = v
  | [], [], _ => rfl
  | a :: u, b :: v, e => by
    have e : a.1 :: a.2 :: flat u = b.1 :: b.2 :: flat v := e
    rw [flat_inj (cons.inj (cons.inj e).2).2, Prod.ext (cons.inj e).1 (cons.inj (cons.inj e).2).1]
theorem ofNat_inj {a b : Nat} (x : a < 2 ^ 64) (y : b < 2 ^ 64) (e : UInt64.ofNat a = .ofNat b) : a = b := by
  have := congrArg UInt64.toNat e; simp at this; omega
/-- with no bound on the lengths -/
theorem words_inj {s t} (h : toWords s = toWords t) : s = t := by
  have g : ∀ k s, (grp k s).length = k := fun k => by induction k <;> simp_all [grp]
  have a := congrArg (·.a.toNat) (cons.inj h).1; have b := congrArg length (cons.inj h).2
  simp only [W4.ofNat, UInt64.toNat_ofNat', g] at a b
  have e : s.length = t.length := by omega
  exact grp_inj e (k := (s.length + 31) / 32) (by omega) (by have := (cons.inj h).2; rwa [← e] at this)

abbrev Cl := Nat × List W4
variable (P : Par) (o : Ops W4)
/-- no call of u collides with a call of v -/
def Apart (u v : List Cl) : Prop := ∀ a ∈ u, ∀ b ∈ v, o.H a.1 a.2 = o.H b.1 b.2 → a = b
def treeC (t : Nat) (l : List W4) : List Cl := (rootIn o t (2 * l.length - 1).log2 l).map (t, ·)
def memoIn (l : List W4) : List (List W4) := chunks 8 ((l.length + 7) / 8) l
def mIn (b : Hd W4) : List W4 := [(val o).pk b.n b.vbal b.branch b.till, (val o).n2 (.ofNat b.As.length) (.ofNat b.memo.length),
  o.num b.coin, b.lane, memoRoot o b.memo, tree o DomainTagNumber.ta b.As]
def bodyCl (sd : W4) (b : Body W4) : List Cl := (DomainTagNumber.wtx, b.wtxIn o P sd) :: (DomainTagNumber.m, mIn o b.toHd) :: (treeC o DomainTagNumber.wt (b.cellW o P) ++ (treeC o DomainTagNumber.ta b.As ++
  (treeC o DomainTagNumber.tm ((memoIn b.memo).map (o.H DomainTagNumber.mm)) ++ ((memoIn b.memo).map (DomainTagNumber.mm, ·) ++ (chunks P.C b.As.length b.pairs).map fun l => (DomainTagNumber.wc, flat l)))))
def stampCl (y : Pack W4 × Bytes) : Cl := (DomainTagNumber.sd, o.num y.1.length :: toWords ((offC P y.1.length).enc (y.1.map (·.2.1)) ++ y.2))
def mintCl (m : Mint) : List Cl := [(DomainTagNumber.cm, [m.2.1, mintPsi o m.1, (val o).n m.2.2]), (DomainTagNumber.mt, [o.num m.1])]
def txs (l : List (Pack W4 × Bytes)) : List (Body W4) := l.flatMap (·.1.map (·.1))
def blkCl (l : List (Pack W4 × Bytes)) (ms : List Mint) : List Cl := let ws := wtxids P o l; let r := blkRest P o l ms
  (DomainTagNumber.wh, [(val o).pk (.ofNat ws.length) (.ofNat r.length) (.ofNat ((Blk.leaves (l.map (·.1))).length + ms.length)) 0, tree o DomainTagNumber.wb (ws ++ r)]) ::
    (treeC o DomainTagNumber.wb (ws ++ r) ++ ((txs l).flatMap (bodyCl P o .z) ++ (l.map (stampCl P o) ++ ms.flatMap (mintCl o))))
def unw (ws : List WPack) : List (Pack W4 × Bytes) := ws.map fun w => ((w.txs.zip w.off).map fun z => (z.1, z.2, .z), w.ev)
/-- the calls that rootOf makes on x -/
def calls (x : Bytes) : List Cl := (((blkC P).parse x).map fun y => blkCl P o (unw y.1) y.2).getD []
variable {P o}
theorem Apart.mono {u v u' v'} (h : Apart o u v) (a : u' ⊆ u) (b : v' ⊆ v) : Apart o u' v' := fun x m y n => h x (a m) y (b n)
theorem Apart.tl {a b u v} (h : Apart o (a :: u) (b :: v)) : Apart o u v := h.mono (subset_cons_self ..) (subset_cons_self ..)
theorem Apart.l {u v x y} (h : Apart o (u ++ x) (v ++ y)) : Apart o u v := h.mono (subset_append_left ..) (subset_append_left ..)
theorem Apart.r {u v x y} (h : Apart o (u ++ x) (v ++ y)) : Apart o x y := h.mono (subset_append_right ..) (subset_append_right ..)
theorem Apart.hd {t a b u v} (h : Apart o ((t, a) :: u) ((t, b) :: v)) (e : o.H t a = o.H t b) : a = b :=
  (Prod.mk.inj (h _ (.head _) _ (.head _) e)).2
theorem Apart.tree {t x y} (h : Apart o (treeC o t x) (treeC o t y)) (l : x.length = y.length) (e : tree o t x = tree o t y) : x = y :=
  (wtree_bind o t x y l e).resolve_right fun ⟨_, m, _, n, q, g⟩ => q (Prod.mk.inj (h _ (mem_map_of_mem m) _ (mem_map_of_mem (l ▸ n)) g)).2
theorem Apart.each {t} {f : α → List W4} {u v : List α} (h : Apart o (u.map fun a => (t, f a)) (v.map fun a => (t, f a)))
    (i : ∀ a b, f a = f b → a = b) (e : u.map (fun a => o.H t (f a)) = v.map fun a => o.H t (f a)) : u = v :=
  map_inj (fun _ m _ n g => i _ _ (Prod.mk.inj (h _ (mem_map_of_mem m) _ (mem_map_of_mem n) g)).2) e
theorem or_clash {u v} {p : Prop} (h : Apart o u v → p) : p ∨ ∃ a ∈ u, ∃ b ∈ v, a ≠ b ∧ o.H a.1 a.2 = o.H b.1 b.2 :=
  (Classical.em _).symm.imp_left fun n => h fun a m b k e => Classical.byContradiction fun q => n ⟨a, m, b, k, q, e⟩
theorem unw_wire {ws ms} (k : (blkC P).ok (ws, ms)) : (unw ws).map (fun y => wire y.1 y.2) = ws := by
  rw [unw, map_map]; refine (map_congr_left fun w m => ?_).trans (map_id _)
  have := ((packC_ok P).1 (((blkC_ok P).1 k).1.2 w m)).2.1.2.1
  simp only [Function.comp_def, wire, map_map, id]
  rw [show (fun x : Body W4 × Nat => x.1) = Prod.fst from rfl, show (fun x : Body W4 × Nat => x.2) = Prod.snd from rfl,
    map_fst_zip (by omega), map_snd_zip (by omega)]
theorem txs_len {l : List (Pack W4 × Bytes)} (k : ∀ y ∈ l, y.1.length < 2 ^ 32) : (txs l).length ≤ l.length * 2 ^ 32 := by
  induction l with
  | nil => simp [txs]
  | cons y l ih =>
    have := ih fun z m => k z (.tail _ m); have := k y (.head _)
    simp only [txs, flatMap_cons, length_append, length_map, length_cons] at *; omega
theorem wires : ∀ {l l' : List (Pack W4 × Bytes)}, l.map (fun y => (y.1.map (·.2.1), y.2)) = l'.map (fun y => (y.1.map (·.2.1), y.2)) →
    txs l = txs l' → l.map (fun y => wire y.1 y.2) = l'.map fun y => wire y.1 y.2
  | [], [], _, _ => rfl
  | y :: l, z :: l', a, b => by
    have c := Prod.mk.inj (cons.inj a).1
    have d := append_inj (show y.1.map (·.1) ++ txs l = z.1.map (·.1) ++ txs l' from b) (by simpa using congrArg length c.1)
    rw [map_cons, map_cons, wires (cons.inj a).2 d.2, wire, wire, c.1, c.2, d.1]
theorem map_via {f : α → β} {g : α → γ} : ∀ {u v : List α}, (∀ a ∈ u, ∀ b ∈ v, f a = f b → g a = g b) → u.map f = v.map f → u.map g = v.map g
  | [], [], _, _ => rfl
  | a :: u, b :: v, h, e => by
    rw [map_cons, map_cons, h a (.head _) b (.head _) (cons.inj e).1, map_via (fun x m y n => h x (.tail _ m) y (.tail _ n)) (cons.inj e).2]
variable (n : NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C)
include n
theorem stamp_bind {y z : Pack W4 × Bytes} (a : (packC P).ok (wire y.1 y.2)) (b : (packC P).ok (wire z.1 z.2)) (e : stampCl P o y = stampCl P o z) :
    (y.1.map (·.2.1), y.2) = (z.1.map (·.2.1), z.2) := by
  have a := (packC_ok P).1 a; have b := (packC_ok P).1 b
  simp only [wire, length_map] at a b
  have e := cons.inj (Prod.mk.inj e).2
  have l := n _ _ (by omega) (by omega) e.1
  have := (offC P z.1.length).enc_inj ((offC_ok P).2 ⟨b.2.1.1, by simpa using l, a.2.1.2.2⟩) ((offC_ok P).2 ⟨b.2.1.1, by simp, b.2.1.2.2⟩)
    (l ▸ words_inj e.2)
  rw [this.1, this.2]
theorem mint_bind {a b : Mint} (x : a.1 < 2 ^ 256) (y : b.1 < 2 ^ 256) (h : Apart o (mintCl o a) (mintCl o b)) (e : mintCm o a = mintCm o b) : a = b := by
  have g := h.hd e; simp only [cons.injEq, and_true] at g
  exact Prod.ext (n _ _ x y (cons.inj (h.tl.hd g.2.1)).1) (Prod.ext g.1 (n.pk g.2.2).1)
include on hC
theorem body_bind {b b' : Body W4} {s s'} (w : b.wf P) (w' : b'.wf P) (h : Apart o (bodyCl P o s b) (bodyCl P o s' b'))
    (e : wtxid o P b s = wtxid o P b' s') : b = b' ∧ s = s' := by
  have m : ∀ b : Hd W4, b.m o P = o.H DomainTagNumber.m (mIn o b) := fun b => by simp only [Hd.m, mIn, u, uN, on, Bool.false_eq_true, ite_false]
  have g := h.hd e; simp only [Body.wtxIn, cons.injEq, and_true, m] at g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have k := h.tl.hd g4; simp only [mIn, cons.injEq, and_true] at k
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  obtain ⟨_, _, _, _, w1, w2, w3, w4⟩ := w; obtain ⟨_, _, _, _, v1, v2, v3, v4⟩ := w'
  obtain ⟨a1, a2, a3, a4⟩ := n.pk k1
  have lA : b.As.length = b'.As.length := by rw [w2, v2, a1]
  have lM := ofNat_inj (by omega) (by omega) (n.pk k2).2.1
  have h := h.tl.tl
  have eM := congrArg flatten (h.r.r.r.l.each (f := id) (fun _ _ => id) (h.r.r.l.tree (by simp only [memoIn, length_map, chunks_len, lM]) k5))
  have eP := congrArg flatten (h.r.r.r.r.each (fun _ _ => flat_inj) (h.l.tree (by simp only [Body.cellW, length_map, chunks_len, lA]) g5))
  have c : ∀ k, k ≤ P.cells k * P.C := fun k => by
    have := Nat.div_add_mod (k + P.C - 1) P.C; have := Nat.mod_lt (k + P.C - 1) hC; rw [Par.cells, Nat.mul_comm]; omega
  rw [memoIn, memoIn, chunks_flat (by omega), chunks_flat (by omega)] at eM
  rw [chunks_flat (by rw [w2, w3]; exact c _), chunks_flat (by rw [v2, v3]; exact c _)] at eP
  have eA := h.r.l.tree lA k6; have eC := n _ _ w4 v4 k3; have x := n.pk g1
  obtain ⟨⟨⟩⟩ := b; obtain ⟨⟨⟩⟩ := b'
  exact ⟨by simp only [Body.mk.injEq, Hd.mk.injEq]; exact ⟨⟨a1, eA, a2, a3, a4, eC, k4, eM⟩, x.1, eP, x.2.1, g2⟩, g3⟩
theorem header_bind {l l' ms ms'} {s s' : St W4 X} (k : (blkC P).ok (l.map fun y => wire y.1 y.2, ms)) (k' : (blkC P).ok (l'.map fun y => wire y.1 y.2, ms'))
    (h : Apart o (blkCl P o l ms) (blkCl P o l' ms')) (e : (header P o s l ms).2 = (header P o s' l' ms').2) : printBlk P l ms = printBlk P l' ms' := by
  have wt : ∀ l, wtxids P o l = (txs l).map (wtxid o P · .z) := fun l => by simp only [wtxids, txs, map_flatMap, map_map, Function.comp_def]
  have ok : ∀ {l : List (Pack W4 × Bytes)} {ms}, (blkC P).ok (l.map fun y => wire y.1 y.2, ms) → (∀ y ∈ l, (packC P).ok (wire y.1 y.2)) ∧
      (∀ b ∈ txs l, b.wf P) ∧ (wtxids P o l).length < 2 ^ 64 ∧ (blkRest P o l ms).length < 2 ^ 64 ∧ ∀ m ∈ ms, m.1 < 2 ^ 256 := fun {l ms} k => by
    obtain ⟨⟨a, b⟩, c, d⟩ := (blkC_ok P).1 k
    have b := fun y m => b _ (mem_map_of_mem (a := y) m)
    have := txs_len fun y m => by simpa [wire] using ((packC_ok P).1 (b y m)).1.1
    rw [length_map] at a
    exact ⟨b, fun x m => let ⟨y, p, q⟩ := mem_flatMap.1 m; ((packC_ok P).1 (b y p)).1.2 x q, by rw [wt, length_map]; omega,
      by simp only [blkRest, length_append, length_map]; omega, d⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := ok k; obtain ⟨b1, b2, b3, b4, b5⟩ := ok k'
  have g := h.hd e; simp only [cons.injEq, and_true] at g
  have l1 := ofNat_inj a3 b3 (n.pk g.1).1; have l2 := ofNat_inj a4 b4 (n.pk g.1).2.1
  have h := h.tl
  obtain ⟨e1, e2⟩ := append_inj (h.l.tree (by rw [length_append, length_append, l1, l2]) g.2) l1
  have st : ∀ {l : List (Pack W4 × Bytes)} {ms : List Mint} {y}, y ∈ l → stampCl P o y ∈ l.map (stampCl P o) ++ ms.flatMap (mintCl o) :=
    fun m => mem_append_left _ (mem_map_of_mem m)
  have mt : ∀ {l : List (Pack W4 × Bytes)} {ms : List Mint} {y}, y ∈ ms → mintCl o y ⊆ l.map (stampCl P o) ++ ms.flatMap (mintCl o) :=
    fun m _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)
  obtain ⟨e2, e3⟩ := split (fun _ p _ q g => nomatch (Prod.mk.inj (h.r.r _ (st p) _ (mt q (.head _)) g)).1)
    (fun _ p _ q g => nomatch (Prod.mk.inj (h.r.r _ (mt p (.head _)) _ (st q) g)).1) e2
  rw [wt, wt] at e1
  rw [printBlk, printBlk, map_inj (fun x p y q => mint_bind n (a5 x p) (b5 y q) (h.r.r.mono (mt p) (mt q))) e3,
    wires (map_via (fun x p y q g => stamp_bind n (a1 x p) (b1 y q) (h.r.r _ (st p) _ (st q) g)) e2)
      (map_inj (fun x p y q g => (body_bind n on hC (a2 x p) (b2 y q)
        (h.r.l.mono (fun _ m => mem_flatMap.2 ⟨_, p, m⟩) fun _ m => mem_flatMap.2 ⟨_, q, m⟩) g).1) e1)]
/-- One root, one byte string -/
theorem rootOf_bind {x x' r} (a : rootOf P o x = some r) (b : rootOf P o x' = some r) :
    x = x' ∨ ∃ c ∈ calls P o x, ∃ d ∈ calls P o x', c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2 := or_clash fun h => by
  obtain ⟨y, p, e⟩ := Option.map_eq_some_iff.1 a; obtain ⟨z, q, e'⟩ := Option.map_eq_some_iff.1 b
  simp only [calls, p, q, Option.map_some, Option.getD_some] at h
  obtain ⟨k, rfl⟩ := enc_parse _ p; obtain ⟨k', rfl⟩ := enc_parse _ q
  have := header_bind n on hC ((unw_wire k).symm ▸ k) ((unw_wire k').symm ▸ k') h (e.trans e'.symm)
  rwa [printBlk, printBlk, unw_wire k, unw_wire k'] at this
/-- Two verdicts on one header, neither 'not this block', share the lane word, and are on the same pool bytes or two listed calls collide. -/
theorem verdict_bind {Lb : LaneB W4} {l l' t t' hd lb lb' x x' e y} {r r' : Unit → Except Rej ((X × Unit) × Blk W4 × List Mint)}
    (a : withLane P o Lb l t hd lb x r = .error (some e)) (b : withLane P o Lb l' t' hd lb' x' r' = .ok y) : Lb.word lb = Lb.word lb' ∧
    (x = x' ∨ ∃ c ∈ calls P o x, ∃ d ∈ calls P o x', c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2) :=
  have a := withLane_no _ _ _ a; have b := ((withLane_ok ..).1 b).2.1
  ⟨a.2.trans b.2.symm, rootOf_bind n on hC a.1 b.1⟩
/-- CACHE. If the node refuses bytes with a verdict and accepts bytes under the same state and header, then two lane strings
    share a word, or two listed calls collide. -/
theorem cache_safe {Hs L} {Lb : LaneB W4} {Check s hd lb lb' x x' e y} (a : checkNode P o Hs L Lb Check s hd lb x = .error (some e))
    (b : checkNode P o Hs L Lb Check s hd lb' x' = .ok y) :
    (lb ≠ lb' ∧ Lb.word lb = Lb.word lb') ∨ ∃ c ∈ calls P o x, ∃ d ∈ calls P o x', c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2 :=
  have ⟨p, q⟩ := verdict_bind n on hC a b
  q.imp_left fun q => ⟨fun g => (by subst q g; rw [a] at b; cases b), p⟩
variable (P o) in
omit n on hC in
def poolCl (b : Body W4) (y : Pack W4 × Bytes) (lw : Bytes) : List Cl := let c : Cl := (DomainTagNumber.lw, stampW P o y :: toWords lw)
  c :: stampCl P o y :: bodyCl P o (if lw = [] then stampW P o y else o.H c.1 c.2) b
/-- a transaction id fixes body, stamp word and lane witness -/
theorem wtxidL_bind {b b' y y' lw lw'} (w : b.wf P) (w' : b'.wf P) (e : wtxidL P o b (stampW P o y) lw = wtxidL P o b' (stampW P o y') lw') :
    (b = b' ∧ stampCl P o y = stampCl P o y' ∧ lw = lw') ∨
    ∃ c ∈ poolCl P o b y lw, ∃ d ∈ poolCl P o b' y' lw', c ≠ d ∧ o.H c.1 c.2 = o.H d.1 d.2 := or_clash fun h => by
  obtain ⟨p, q⟩ := body_bind n on hC w w' h.tl.tl e
  have s := h _ (.tail _ (.head _)) _ (.tail _ (.head _))
  refine ⟨p, ?_⟩
  split at q <;> split at q
  · exact ⟨s q, by simp [*]⟩
  · exact nomatch (Prod.mk.inj (h _ (.tail _ (.head _)) _ (.head _) q)).1
  · exact nomatch (Prod.mk.inj (h _ (.head _) _ (.tail _ (.head _)) q)).1
  · exact ⟨s (cons.inj (h.hd q)).1, words_inj (cons.inj (h.hd q)).2⟩
omit n on hC
theorem laneW_bind {a b} (e : laneW o a = laneW o b) : a = b ∨ (toWords a ≠ toWords b ∧ o.H DomainTagNumber.lb (toWords a) = o.H DomainTagNumber.lb (toWords b)) ∨
    o.H DomainTagNumber.lb (toWords a) = .z ∨ o.H DomainTagNumber.lb (toWords b) = .z := by
  unfold laneW at e; split at e <;> split at e
  · exact .inl (by simp [*])
  · exact .inr (.inr (.inr e.symm))
  · exact .inr (.inr (.inl e))
  · exact (Decidable.em _).imp words_inj fun q => .inl ⟨q, e⟩
theorem calls_tag {x c} (m : c ∈ calls P o x) : c.1 < 64 := by
  unfold calls at m; cases p : (blkC P).parse x <;> simp only [p, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, not_mem_nil] at m
  simp only [blkCl, bodyCl, treeC, stampCl, mintCl, mem_cons, mem_append, mem_map, mem_flatMap, not_mem_nil, or_false] at m
  rcases m with m | ⟨_, _, m⟩ | ⟨_, _, m | m | ⟨_, _, m⟩ | ⟨_, _, m⟩ | ⟨_, _, m⟩ | ⟨_, _, m⟩ | ⟨_, _, m⟩⟩ | ⟨_, _, m⟩ | ⟨_, _, m | m⟩ <;>
    subst m <;> dsimp only <;> decide
/-- on bytes: two different strings under BLAKE3 -/
theorem rootOf_bytes {net chid x x' r} (hP : P.Ok) (a : rootOf P (opsB net chid) x = some r) (b : rootOf P (opsB net chid) x' = some r) :
    x = x' ∨ ∃ c ∈ calls P (opsB net chid) x, ∃ d ∈ calls P (opsB net chid) x', let s := tagBlock net chid 0 c.1 ++ c.2; let t := tagBlock net chid 0 d.1 ++ d.2
      s.flatMap w4.enc ≠ t.flatMap w4.enc ∧ ByteBridge.hash s = ByteBridge.hash t :=
  (rootOf_bind (fun _ _ => num_inj net chid) hP.on hP.C.1 a b).imp_right fun ⟨c, m, d, k, q, e⟩ => ⟨c, m, d, k, fun g =>
    have := input_inj (Nat.lt_trans (calls_tag m) (by decide)) (Nat.lt_trans (calls_tag k) (by decide)) g; q (Prod.ext this.2.2.2.1 this.2.2.2.2), e⟩
#print axioms rootOf_bind
#print axioms rootOf_bytes
#print axioms cache_safe
#print axioms wtxidL_bind
#print axioms laneW_bind
end LedgerRules.ChainCircuits.HeaderBytes
namespace LedgerRules.ChainCircuits.HeaderBytes
open List
/-! Paths for light clients: a cell under txid, a chunk of the memo, a wtxid under the header. Any word type; no preimage of 0. -/
section
variable {W : Type} [DecidableEq W] (o : Ops W) (t : Nat)
def stepIn (x : W) (s : Bool × W) : List W := if s.1 then [s.2, x] else [x, s.2]
/-- inputs hashed by climb -/
def climbIn : W → Path W Bool → List (List W) | _, [] => [] | x, s :: p => stepIn x s :: climbIn (o.H t (stepIn x s)) p
theorem nd_eq (x : W) (s : Bool × W) : (val o).nd t s.1 x s.2 = o.H t (stepIn x s) := by obtain ⟨_ | _, _⟩ := s <;> rfl
theorem climb_snoc (x : W) (p : Path W Bool) (s) : (val o).climb t x (p ++ [s]) = o.H t (stepIn ((val o).climb t x p) s) := by
  simp only [Alg.climb, foldl_append, foldl_cons, foldl_nil, nd_eq]
theorem climbIn_snoc (s) : ∀ (p : Path W Bool) (x : W), climbIn o t x (p ++ [s]) = climbIn o t x p ++ [stepIn ((val o).climb t x p) s]
  | [], _ => rfl
  | a :: p, x => by rw [cons_append, climbIn, climbIn, climbIn_snoc s p, ← nd_eq]; rfl
theorem bits_snoc (b : Bool) : ∀ l : List Bool, ofBits (l ++ [b]) = ofBits l + 2 ^ l.length * b.toNat
  | [] => by simp [ofBits]
  | a :: l => by
    have := bits_snoc b l
    simp only [ofBits, cons_append, foldr_cons, length_cons, Nat.pow_succ] at this ⊢
    rw [this, Nat.mul_comm _ 2, Nat.mul_assoc]; omega
theorem root_has {x : W} : ∀ (d) (l : List W) (p : Path W Bool), p.length = d → ofBits (p.map (·.1)) < l.length → (val o).climb t x p = root o t d l →
    l[ofBits (p.map (·.1))]? = some x ∨ Clash o t (climbIn o t x p) (rootIn o t d l)
  | _, [], _, _, h, _ => nomatch h
  | 0, _ :: _, [], _, _, e => .inl (congrArg some e.symm)
  | d + 1, a :: l, p, n, h, e => by
    obtain rfl | ⟨q, s, rfl⟩ := eq_nil_or_concat p; · cases n
    rw [concat_eq_append] at *
    replace n : q.length = d := by simpa using n
    have lt := ofBits_lt (q.map (·.1))
    rw [map_append, map_singleton, bits_snoc] at h ⊢; rw [length_map, n] at h lt ⊢
    rw [climb_snoc] at e; rw [climbIn_snoc]
    by_cases g : stepIn ((val o).climb t x q) s = [root o t d ((a :: l).take (2 ^ d)), root o t d ((a :: l).drop (2 ^ d))]
    · obtain ⟨_ | _, y⟩ := s <;> simp only [stepIn, Bool.false_eq_true, ite_true, ite_false, cons.injEq, and_true, Bool.toNat_false, Bool.toNat_true,
        Nat.mul_zero, Nat.mul_one, Nat.add_zero] at g h ⊢
      · refine (root_has d _ q n (by rw [length_take]; omega) g.1).imp (fun k => ?_)
          fun ⟨c, m, k, u, z⟩ => ⟨c, mem_append_left _ m, k, mem_append_left _ (.tail _ u), z⟩
        rwa [getElem?_take_of_lt lt] at k
      · refine (root_has d _ q n (by rw [length_drop]; omega) g.2).imp (fun k => ?_)
          fun ⟨c, m, k, u, z⟩ => ⟨c, mem_append_left _ m, k, mem_append_right _ u, z⟩
        rwa [getElem?_drop, Nat.add_comm] at k
    · exact .inr ⟨_, mem_append_right _ (.head _), _, .head _, g, e⟩
theorem root_path {x : W} : ∀ (d) (l : List W) (i), i < 2 ^ d → l[i]? = some x → let p := pathOf o t d l i
    p.length = d ∧ ofBits (p.map (·.1)) = i ∧ (val o).climb t x p = root o t d l
  | _, [], _, _, e => nomatch e
  | 0, _ :: _, 0, _, e => ⟨rfl, rfl, (Option.some.inj e).symm⟩
  | 0, _ :: _, _ + 1, h, _ => absurd h (by omega)
  | d + 1, a :: l, i, h, e => by
    simp only [pathOf]; split
    · obtain ⟨n, b, c⟩ := root_path d ((a :: l).take (2 ^ d)) i ‹_› (by rwa [getElem?_take_of_lt ‹_›])
      exact ⟨by simp [n], by rw [map_append, map_singleton, bits_snoc, b]; rfl, by rw [climb_snoc, c]; rfl⟩
    · obtain ⟨n, b, c⟩ := root_path d ((a :: l).drop (2 ^ d)) (i - 2 ^ d) (by omega) (by rwa [getElem?_drop, Nat.add_sub_cancel' (by omega)])
      exact ⟨by simp [n], by rw [map_append, map_singleton, bits_snoc, b, length_map, n]; simp; omega, by rw [climb_snoc, c]; rfl⟩
theorem tree_has {x : W} {l} {p : Path W Bool} (n : p.length = (2 * l.length - 1).log2) (h : ofBits (p.map (·.1)) < l.length)
    (e : (val o).climb t x p = tree o t l) : l[ofBits (p.map (·.1))]? = some x ∨ Clash o t (climbIn o t x p) (rootIn o t (2 * l.length - 1).log2 l) :=
  root_has o t _ l p n h e
theorem tree_path {x : W} {l : List W} {i} (e : l[i]? = some x) : let p := pathOf o t (2 * l.length - 1).log2 l i
    p.length = (2 * l.length - 1).log2 ∧ ofBits (p.map (·.1)) = i ∧ (val o).climb t x p = tree o t l :=
  root_path o t _ l i (by have := (List.getElem?_eq_some_iff.1 e).1; have := @Nat.lt_log2_self (2 * l.length - 1); omega) e
variable {o}
/-- counts are 64-bit limbs -/
theorem blkHas_sound (n : NumInj o) {ws ms : List W} {nl nw nm nl' x p} (a : ws.length < 2 ^ 64 ∧ ms.length < 2 ^ 64 ∧ nl < 2 ^ 64)
    (b : nw < 2 ^ 64 ∧ nm < 2 ^ 64 ∧ nl' < 2 ^ 64) (h : blkHas o (blkRoot o ws ms nl) nw nm nl' x p = true) :
    ((nw = ws.length ∧ nm = ms.length ∧ nl' = nl) ∧ ws[ofBits (p.map (·.1))]? = some x) ∨
    Clash o DomainTagNumber.wh [[(val o).pk (.ofNat nw) (.ofNat nm) (.ofNat nl') 0, (val o).climb DomainTagNumber.wb x p]]
      [[(val o).pk (.ofNat ws.length) (.ofNat ms.length) (.ofNat nl) 0, tree o DomainTagNumber.wb (ws ++ ms)]] ∨
    Clash o DomainTagNumber.wb (climbIn o DomainTagNumber.wb x p) (rootIn o DomainTagNumber.wb (2 * (ws ++ ms).length - 1).log2 (ws ++ ms)) := by
  simp only [blkHas, blkRoot, blkTop, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine (Decidable.em _).elim (fun g => ?_) fun g => .inr (.inl ⟨_, .head _, _, .head _, g, h.2⟩)
  simp only [cons.injEq, and_true] at g
  obtain ⟨c1, c2, c3, _⟩ := n.pk g.1
  obtain rfl := ofNat_inj b.1 a.1 c1; obtain rfl := ofNat_inj b.2.1 a.2.1 c2; obtain rfl := ofNat_inj b.2.2 a.2.2 c3
  refine (tree_has o DomainTagNumber.wb (by rw [length_append]; exact h.1.1) (by rw [length_append]; omega) g.2).imp (fun k => ⟨⟨rfl, rfl, rfl⟩, ?_⟩) .inr
  rwa [getElem?_append_left h.1.2] at k
theorem blkHas_path {ws ms : List W} {nl i x} (e : ws[i]? = some x) :
    blkHas o (blkRoot o ws ms nl) ws.length ms.length nl x (blkPath o ws ms i) = true := by
  have l := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨a, b, c⟩ := tree_path o DomainTagNumber.wb (l := ws ++ ms) (by rwa [getElem?_append_left l])
  simp only [blkHas, blkRoot, blkPath, a, b, c, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨by rw [length_append], l⟩, trivial⟩
end
#print axioms blkHas_sound
#print axioms blkHas_path
end LedgerRules.ChainCircuits.HeaderBytes
