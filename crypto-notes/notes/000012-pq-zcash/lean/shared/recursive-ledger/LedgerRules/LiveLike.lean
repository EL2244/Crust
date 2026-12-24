import LedgerRules.LiveGames
import LedgerRules.FaithfulPayGames
import LedgerRules.LikeCoreGames
/-! Designs like the recursive design in the liveness games: what they owe (Lv), nodes, plans. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}

/-- the proof box with no knowledge test, free of the world -/
def runS {F V Op : Type} [DecidableEq F] (R : F → V → Option (List (W × W))) (postF : Op → List F → Option F)
    (post : Op → List (F × V) → Option (F × V)) (ok : W × W → Bool) : List (F × V) → List (Step F V Op) → Option (List (F × V))
  | tab, [] => some tab
  | tab, .own f x :: r => (R f x).bind fun s => if s.all ok then runS R postF post ok ((f, x) :: tab) r else none
  | tab, .via op ps :: r => (ps.mapM fun f => ((tab.find? (·.1 == f)).map (·.2)).map (f, ·)).bind fun prem => (post op prem).bind fun y =>
      (R y.1 y.2).bind fun s => if postF op ps == some y.1 && s.all (prem.flatMap fun y => (R y.1 y.2).getD []).contains then
        runS R postF post ok (y :: tab) r else none
theorem runS_eq {c : Core W} (w : World c) (ss) : ∀ (st : Steps c) (tab : Tab c),
    runSteps E w none ss tab st = @runS W _ _ _ _ c.dF c.R c.postF c.post (sigOk E w ss) tab st
  | [], _ => rfl
  | .own f x :: r, tab => by
    simp only [runSteps, runS, ← runS_eq w ss r, Option.all_none, guard, if_true]
    refine congrArg (c.R f x).bind (funext fun s => ?_)
    split <;> rfl
  | .via op ps :: r, tab => by
    simp only [runSteps, runS, ← runS_eq w ss r, Option.all_none, guard, if_true]
    refine congrArg (Option.bind _) (funext fun prem => congrArg (c.post op prem).bind (funext fun y => congrArg (c.R y.1 y.2).bind (funext fun s => ?_)))
    split <;> rfl
variable (X) in
/-- What liveness asks of a design that extends the recursive one: a recursive pack inside each of its packs, the V facts among its facts, and the keys that it needs to be free. -/
structure Lv where
  pk : X.Pack → Pack W
  emb : VPub W U Bool → X.Fact
  embW : Wit W → X.Wit
  keys : Plan W → List W
  like : Safe.X.Like X
  ar : X.ar = arch o P Hs
  txs : ∀ k, X.packTxs k = (pk k).map (·.1)
  mk1 : ∀ ch ch' k, X.blk (X.mkBlk ch [k]) = [pk k] ∧ X.mkBlk ch [k] = X.mkBlk ch' [k]
  mk0 : ∀ ch, X.blk (X.mkBlk ch []) = [] ∧ ∀ s s', apply o P Hs s [] = .ok s' → X.apply s (X.mkBlk ch []) = some (s', [], [])
  again : ∀ {s b r s1 s2}, X.apply s b = some r → apply o P Hs s1 (X.blk b) = .ok s2 → X.apply s1 b = some (s2, r.2)
  agg : ∀ {ch op ks co r}, X.agg ch op ks co = some r → ∃ y, agg o P (arch o P Hs (X.chs ch)) op (ks.map pk) = some y ∧ pk r.1 ⊆ y.1
  inv : ∀ {ks d ch p ss hs fee dp co r}, X.prove ks d ch p ss hs fee dp co = some r → ∃ st,
    prove o P Hs (arch o P Hs (X.chs ch)) (fun j => (ks (0, j)).nk) p [] fee (ch.length - dp) = some (pk r.1, st) ∧
    ∀ x v, .own (.v x) v ∈ st → .own (emb x) (embW v) ∈ r.2.1
  wit : ∀ S x v, witC S (.v x, v) ⊆ X.wit S (emb x, embW v)
  sign : ∀ sd q, X.sign sd q = (sign o P box (fun _ => SReq.plain) sd q).map fun r => (r.1, r.2.map fun s => (s.1, X.msg q))
  few : ∀ p, (p.q.cells.length = 1 → keys p = []) ∧ ∀ k ∈ keys p, ∃ xs, k = box.au o (o.H DomainTagNumber.co xs)
  goes : P.Ok → ∀ {ks ch p all f x1 an ws fee dp s s' b} (ss co tab) (ok : W × W → Bool), PlanOk o P p (fun j => (ks (0, j)).nk) all f x1 →
    (∃ find hist, p.wits o P (fun j => (ks (0, j)).nk) an find hist [] = some ws) → (∃ x, b = p.body o P Hs x fee ws) →
    prove o P Hs (arch o P Hs (X.chs ch)) (fun j => (ks (0, j)).nk) p [] fee (ch.length - dp) =
      some ([(b, ch.length - dp, an.word o P)], (tabOf o P b (an.word o P) ws).map fun y => .own y.1 y.2) →
    (∀ (k : Nat) y, ws[k]? = some y → R o P Hs box (.v (b.vpub o P (an.word o P) k)) (.v [] y.1) = some [] ∧
      R o P Hs box (.s (b.spub o P k)) (.s y.2) = some [(p.au, p.q.msg o P)]) →
    (b.pairs.flatMap fun g => [g.1, g.2]).Nodup → ok (p.au, X.msg p.q) = true → (∀ k ∈ keys p, ∀ m, ok (k, m) = true) →
    apply o P Hs s [[(b, ch.length - dp, an.word o P)]] = .ok s' →
    ∃ k st tb fs, X.prove ks () ch p ss [] fee dp co = some (k, st, ()) ∧ pk k = [(b, ch.length - dp, an.word o P)] ∧
      @runS W _ _ _ _ X.dF X.R X.postF X.post ok tab st = some tb ∧ (X.claims k).1 ⊆ tb.map (·.1) ∧
      X.apply s (X.mkBlk ch [k]) = some (s', fs, []) ∧ fs ⊆ (X.claims k).1 ∧ ∀ lk, (∀ g ∈ fs, lk g = LedgerRules.look (c := coreX X) tb g) →
        ∀ (j : Nat) y, ws[j]? = some y → X.lk (X.mkBlk ch [k]) lk (.v (b.vpub o P (an.word o P) j)) = some (.v [] y.1)

abbrev ch (n : Node (coreX X)) : List (Blk W) := X.chs n.chain
abbrev ar (n : Node (coreX X)) : Arch W (Hs.S W) := arch o P Hs (ch n)
def spentAt (n : Node (coreX X)) (m : Note W) : Prop := ∃ x ∈ n.exec, m ∈ x.mv.ins
def usedAt (n : Node (coreX X)) (u : Nat) : Prop := ∃ x ∈ n.exec, x.head.ext.coin = u
variable (N D) in
structure NodeAt (n : Node (coreX X)) : Prop where
  chain : Chain o P Hs (ch n) n.st
  len : (ar n).views.length = n.chain.length
  guard : Guard box N D (ar n).leaves (ar n).views (spentAt n) (usedAt n)
  ancs : ancsC o P (ar n).ancs ⊆ D
  led : Led n.exec
  made : ∀ s ∈ LedgerRules.made n.exec, ∃ l ∈ (ar n).leaves, s.1 ∈ l
  dead : ∀ {z a}, BOk box N (fun _ => True) D z → a ∈ z.sps o P → spentAt n (a.note o P) → (ar n).live o P Hs (a.mkk o P) ≠ true
  birth : ∀ {z a}, BOk box N (fun _ => True) D z → Anch o P Hs (ar n).leaves (ar n).views z → a ∈ z.sps o P →
    (a.cm o P, a.p.v.toNat) ∈ LedgerRules.made n.exec
/-- the calls of the chains and of all proofs held -/
def baseC (N : SC o P Hs) (w : World (coreX X)) : List (Safe.Call W) :=
  w.nodes.flatMap (fun n => chainC N (ch n)) ++ (wits w).flatMap (X.wit N)
theorem NodeAt.st (h : NodeAt N D n) : (ar n).st = n.st := h.chain.arch.1
theorem fair_room [Flo P Hs] (hP : P.Ok) (f : fair mde w = true) (hn : w.nodes[t]? = some n) :
    n.chain.length + 2 < 2 ^ P.dH ∧ ∀ k ≤ n.chain.length + 1, P.x k ≤ Hs.cap := by
  have e : n.chain.length / P.E + 1 < min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2) := (fair_cap (c := coreX X) (Flo.floors (o := o) (low := X.low) (ar := X.ar)) f).2 n (mem_of_getElem? hn)
  have e := Nat.lt_min.1 e
  have p := P.E_pos
  have a := Nat.lt_div_mul_add (a := n.chain.length) p
  refine ⟨?_, fun k l => ?_⟩
  · have := Nat.mul_le_mul_right P.E (show n.chain.length / P.E + 3 ≤ 2 ^ (P.dH - P.lgE) by
      have := e.2; generalize n.chain.length / P.E = q at *; generalize 2 ^ (P.dH - P.lgE) = r at *; omega)
    rw [Par.E, ← Nat.pow_add, Nat.sub_add_cancel hP.d.1, ← Par.E, Nat.add_mul] at this; omega
  · have : P.x k ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
    omega
theorem tag_eq (a : Node (coreX X)) : tagEpoch _ a = P.x a.chain.length :=
  congrArg (· / P.E) (show a.chain.length - (P.lag + 1) = a.chain.length - 1 - P.lag by omega)
theorem age {law : Law o P Hs} {ok} (d : Decl law ok) {a : Node (coreX X)}
    (l : n.chain.length + (coreX X).early < (tagEpoch _ a + 2) * (coreX X).E) :
    n.chain.length ≤ Hs.exp (P.x a.chain.length) := by
  have l : n.chain.length + Hs.early < (P.x a.chain.length + 2) * P.E := tag_eq a ▸ l
  have := law.exp.2 (P.x a.chain.length); have := d.early; omega
variable (L : Lv X)
include L
theorem Lv.len (l : List X.Blk) : (X.chs l).length = l.length := by rw [L.like.chs, length_map]
theorem Lv.suf {a b : List X.Blk} (h : a <:+ b) : X.chs a <:+ X.chs b := by rw [L.like.chs, L.like.chs]; exact h.map _
theorem Lv.cons (b l) : X.chs (b :: l) = X.blk b :: X.chs l := by rw [L.like.chs, L.like.chs]; rfl
theorem Lv.acc (k d l bx y) : ((coreX X).accept k d l bx y).1 = accept o P Hs (arch o P Hs (X.chs l)) (k y.1) y.2 := by rw [← L.ar]; rfl
theorem Lv.part (k d l q co) : (coreX X).part k d l q co = (core o P Hs X.low).part k d (X.chs l) q co := by
  show (coreAt o P Hs X.low X.ar).part k d _ q co = _; rw [L.ar]
theorem at_of (c : Cx o P D) {ls i} (h : Wch E w ls i n) (k1 : chainC N.sc (ch n) ⊆ D)
    (k2 : (wits w).flatMap (X.wit N.sc) ⊆ D) : NodeAt N D n := by
  obtain ⟨Z, pl, H, e, cn⟩ := Safe.X.wch_ok c L.like h k1
    (Safe.X.wch_wd (Hon := fun _ => False) (Pr := fun _ _ => False) L.like c ⟨nofun, nofun⟩ (fun _ _ => nofun) k2 h)
  obtain ⟨_, a2, a3⟩ := cn.arch
  have s : ∀ m, spentAt n m ↔ ∃ z ∈ Z, m ∈ (z.mv o P).ins := fun m => by
    simp only [spentAt, e, mem_map]
    exact ⟨fun ⟨_, ⟨z, a, r⟩, b⟩ => ⟨z, a, by subst r; exact b⟩, fun ⟨z, a, b⟩ => ⟨_, ⟨z, a, rfl⟩, b⟩⟩
  have u : ∀ v, usedAt n v ↔ ∃ z ∈ Z, z.b.coin = v := fun v => by
    simp only [usedAt, e, mem_map]
    exact ⟨fun ⟨_, ⟨z, a, r⟩, b⟩ => ⟨z, a, by subst r; exact b⟩, fun ⟨z, a, b⟩ => ⟨_, ⟨z, a, rfl⟩, b⟩⟩
  refine ⟨cn, cn.len.trans (L.len _), ?_, fun _ m => k1 (by simp only [chainC, mem_append]; exact .inl (.inl (.inl m))), e ▸ Safe.X.led c H, fun y m => ?_,
    fun {z a} b ma sp lv => ?_, fun {z a} b an ma => ?_⟩
  · rw [a2, a3, funext fun m => propext (s m), funext fun m => propext (u m)]; exact guard_of c H
  · obtain ⟨_, mx, m⟩ := mem_flatMap.1 (e ▸ m)
    obtain ⟨z, mz, rfl⟩ := mem_map.1 mx
    rw [(Safe.X.ex_reads c (H.body z mz).1).2] at m
    obtain ⟨k, mk, rfl⟩ := mem_map.1 m
    have l := getElem?_eq_getElem (H.high z mz)
    exact ⟨_, by rw [a3]; exact mem_of_getElem? l, (H.leaf _ _ l _).2 ⟨z, mz, rfl, ((H.body z mz).1.made c mk).2.2.2.1⟩⟩
  · obtain ⟨y, my, m⟩ := (s _).1 sp
    obtain ⟨a', ma', q⟩ := mem_map.1 m
    obtain ⟨m1, s1⟩ := mem_filter.1 ma; obtain ⟨m2, s2⟩ := mem_filter.1 ma'
    have h' := (H.body y my).1
    obtain ⟨_, _, p⟩ := b.ap m1; obtain ⟨_, _, p'⟩ := h'.ap m2
    obtain ⟨e1, e2, e3, e4, _⟩ := c.scm p'.pos p.pos s2 s1 ((note_cm s2).symm.trans ((congrArg _ q).trans (note_cm s1)))
    have k : a'.mkk o P = a.mkk o P := by simp only [AP.mkk, Pos.mkk, e1, e2, e3, e4]
    exact (archOk c.ok N.toSound _).live.1 lv (y.b.x.toNat, a'.g)
      (by rw [a2, H.acts]; exact mem_flatMap.2 ⟨y, my, mem_map_of_mem (h'.aps_pairs c ▸ mem_map_of_mem m2)⟩) (k ▸ (p'.shows c s2).1)
  · rw [a2, a3] at an
    obtain ⟨y, my, _, k, mk, e1, _, e2, _⟩ := (H.weak fun _ _ => trivial).birth c b an ma
    refine mem_flatMap.2 ⟨_, e ▸ mem_map_of_mem my, ?_⟩
    rw [(Safe.X.ex_reads c (H.body y my).1).2, ← e1, ← e2]; exact mem_map_of_mem mk
theorem at_node (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) : NodeAt N D n :=
  let ⟨_, h⟩ := i.node t n hn
  at_of L c h (fun _ m => k (mem_append_left _ (mem_flatMap.2 ⟨n, h.mem, m⟩))) fun _ m => k (mem_append_right _ m)
theorem at_child (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {b tab tb st cs oks}
    (f : LedgerRules.Fits E w n b tab tb st cs oks) (g : ∀ y ∈ tab, y ∈ wits w) (k1 : chainC N.sc (X.blk b :: ch n) ⊆ D) :
    NodeAt N D (child w n (linkOn w n b tb) st) :=
  let ⟨_, h⟩ := i.node t n hn
  at_of L c (f.wch i h g) (L.cons b n.chain ▸ k1 :) fun _ m => k (mem_append_right _ m)
/-- a held note is its account's, filed under every anchor from the credit on, and unspent -/
theorem held_ok (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {y} (h : y ∈ held w n)
    (d : heldC N.sc (kOfA o E y.1) y.2.1 (P.x n.chain.length) ⊆ D) :
    y.1 ∈ E.accts ∧ y.2.1.pk = (kOfA o E y.1).pk o P ∧ ¬ spentAt n y.2.1 ∧
    ∀ j a, j ∈ n.path → y.2.2 ≤ j → w.nodes[j]? = some a → ∃ l ∈ (ar n).leaves.take a.chain.length, y.2.1.cm o ∈ l := by
  obtain ⟨cr, _, _, pa, af⟩ := held_read.1 h
  obtain ⟨ac, u, _, _, hu, _, ok, _⟩ := i.credit y cr
  obtain ⟨s, e, _⟩ := i.up hn pa hu
  have U := at_node L (N := N) c i k hu
  obtain ⟨pk, ⟨l, ml, g⟩, ns⟩ := ((archOk c.ok N.toSound _).accept_iff c.ok U.guard
    (fun _ q => d (heldC_mono (by rw [U.len]; exact P.x_mono s.length_le) q))).1 ((L.acc ..).symm.trans ok)
  refine ⟨ac, pk, fun ⟨x, mx, m⟩ => (mem_append.1 (e ▸ mx)).elim (fun q => ns ⟨x, q, m⟩) (af x · m), fun j a pj le ha => ⟨l, ?_, g⟩⟩
  exact ((at_node L (N := N) c i k hn).chain.pre c.ok N.toSound (L.suf s)).1 _
    (Nat.le_trans (Nat.le_of_eq (L.len _)) (i.up ha (i.below hn pa pj ha le) hu).1.length_le) ml
theorem blk_wd (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {s b r} {tb : Tab (coreX X)} (a : X.apply s b = some r)
    (cv : Covers tb r.2.1) (g : ∀ y ∈ tb, y ∈ wits w) :
    ∀ y ∈ (X.blk b).flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (fun _ => True) D (X.lk b (LedgerRules.look tb)) f := fun y m f mf =>
  (L.like.wd (Hon := fun _ => False) (Pr := fun _ _ => False) c ⟨nofun, nofun⟩ a (fun f q =>
    let ⟨x, l, mx⟩ := cv.look q; let ⟨s, r, _⟩ := i.good _ (g _ mx)
    ⟨x, l, s, r, fun _ _ => nofun, fun _ u => k (mem_append_right _ (mem_flatMap.2 ⟨_, g _ mx, u⟩))⟩) (fun _ _ => nofun) y m f mf).weak
    fun _ _ => trivial
omit L in
/-- the witnesses that block b with table tb gives to a body -/
def zIn (b : X.Blk) (tb : Tab (coreX X)) (t : Nat) (y : Body W) : WB W := wbOf o P (X.lk b (LedgerRules.look tb)) y (ancIn o (X.blk b) y) t 0
theorem zIn_ok (c : Cx o P D) (A : NodeAt N D n) {b tb}
    (wd : ∀ y ∈ (X.blk b).flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (fun _ => True) D (X.lk b (LedgerRules.look (c := coreX X) tb)) f)
    (hd : ∀ y ∈ (X.blk b).flatten, Safe.hdC o y.1.toHd ⊆ D) (nat : ∀ y ∈ (X.blk b).flatten, BodyOk o P Hs (ar n).ancs (ar n).views.length y)
    {y} (m : y ∈ (X.blk b).flatten) : let z := zIn b tb (ar n).views.length y.1
    BOk box N (fun _ => True) D z ∧ Anch o P Hs (ar n).leaves (ar n).views z ∧ X.moves b (LedgerRules.look (c := coreX X) tb) y.1 = z.mv o P := by
  obtain ⟨y', m', e1, e2⟩ := ancIn_mem (o := o) m
  have a := archOk c.ok N.toSound (ch n)
  have wd := wd y' m'
  obtain ⟨an, kn, _⟩ := (nat y' m').known
  have := wb_ok (id := 0) c a.spec.anc (a.spec.n ▸ a.spec.room) A.ancs a.root (nat y' m') (a.spec.anc.le kn) (hd y' m') wd
  rw [e1, e2] at this wd
  exact ⟨this.1, this.2, (L.like.moves ..).trans (moves_eq c.ok (this.1.cells c).1 wd fun _ q s => let ⟨_, _, p⟩ := this.1.ap q; p.real s)⟩
omit L in
theorem mem_link {b tb} {y : Ent W} (m : y ∈ (X.blk b).flatten) : ∃ x ∈ (linkOn w n b tb).exec,
    x.head = (coreX X).head y.1 ∧ x.mv = X.moves b (LedgerRules.look tb) y.1 :=
  ⟨_, mem_map_of_mem (mem_map_of_mem m), rfl, rfl⟩
theorem fits_wd (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {b tab tb st cs oks} (f : LedgerRules.Fits E w n b tab tb st cs oks)
    (g : ∀ y ∈ tab, y ∈ wits w) : apply o P Hs n.st (X.blk b) = .ok st ∧
    ∀ y ∈ (X.blk b).flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd box N (fun _ => True) D (X.lk b (LedgerRules.look tb)) f :=
  let ⟨_, _, a, re, _⟩ := f.app
  ⟨L.like.apply a, blk_wd L c i k a (restrict_cov re) fun y m => g y (restrict_sub re y m)⟩
/-- the entries of a block that fits are ready and apart -/
theorem fits_ready (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n)
    {b} (pl : ∀ y ∈ (X.blk b).flatten, Plain N D y.1) {tab tb st cs oks} (f : LedgerRules.Fits E w n b tab tb st cs oks) (g : ∀ y ∈ tab, y ∈ wits w)
    (k1 : chainC N.sc (X.blk b :: ch n) ⊆ D) : let z := zIn b tb (ar n).views.length
    (∀ y ∈ (X.blk b).flatten, Ready box (ar n) N D (spentAt n) (usedAt n) y (z y.1) ∧ X.moves b (LedgerRules.look tb) y.1 = (z y.1).mv o P) ∧
    ((X.blk b).flatten.Pairwise fun y y' => Apart o P (z y.1) (z y'.1)) ∧ (X.blk b).leaves.length ≤ P.room ∧ (!P.one || (X.blk b).all Pack.one) = true := by
  intro z
  have A := at_node L (N := N) c i k hn
  have s := (at_child L c i k hn f g k1).led.sN
  obtain ⟨ap, wd⟩ := fits_wd L c i k f g
  have ex := f.ext
  obtain ⟨⟨_, fit, one⟩, nat, _⟩ := ((archOk c.ok N.toSound (ch n)).spec.apply_iff c.ok N.toSound).1 (A.st ▸ ap)
  have ok := fun y m => zIn_ok L c A wd (hd_in k1) nat (y := y) m
  have hs := fun (y : Ent W) m => (extOk_head ex (x := (coreX X).head y.1) (mem_map_of_mem (mem_map_of_mem m))).2.2.1
  simp only [LedgerRules.spent, child, flatMap_append, map_append, nodup_append] at s
  refine ⟨fun y m => ⟨⟨rfl, rfl, pl y m _ rfl (ok y m).1, (ok y m).1, (ok y m).2.1, nat y m, fun u q ⟨x, mx, r⟩ => ?_,
    Decidable.or_iff_not_imp_left.2 fun q ⟨x, mx, r⟩ => (hs y m q).1 x mx r⟩, (ok y m).2.2⟩, ?_,
    by simpa using fit, one⟩
  · obtain ⟨x', mx', _, e⟩ := mem_link (w := w) (n := n) (tb := tb) m
    exact s.2.2 _ (mem_map_of_mem (mem_flatMap.2 ⟨x, mx, r⟩)) _
      (mem_map_of_mem (mem_flatMap.2 ⟨x', mx', by rw [e, (ok y m).2.2]; exact q⟩)) rfl
  · have p1 := pairwise_map.1 (pairwise_map.1 (pairwise_flatMap.1 (pairwise_map.1 s.2.1)).2)
    have p2 := pairwise_map.1 (pairwise_map.1 (pairwise_of_once (f := fun h : Head W => h.ext.coin)
      fun x hx z => Nat.le_of_eq ((extOk_head ex hx).2.2.1 z).2))
    refine (p1.and p2).imp_of_mem fun {y y'} m m' r => ⟨fun u q q' => ?_, Decidable.or_iff_not_imp_left.2 fun q e => ?_⟩
    · exact r.1 u (show u ∈ (X.moves b (LedgerRules.look tb) y.1).ins from (ok y m).2.2 ▸ q) u
        (show u ∈ (X.moves b (LedgerRules.look tb) y'.1).ins from (ok y' m').2.2 ▸ q') rfl
    · exact r.2 q e.symm
theorem funded_pk (hP : P.Ok) (i : Inv E w G) {n p} {q : Req (Note W) W} (h : Funded (c := coreX X) w n p q) :
    ∀ y ∈ q.ins, y.1 ∈ E.accts ∧ y.1.1 = p ∧ y.2.pk = (ksOf o E p y.1).pk o P := fun y m => by
  obtain ⟨rfl, j, _, c⟩ := h y m
  obtain ⟨a, n, dk, bx, _, _, k, _⟩ := i.credit _ c
  have k : accept o P Hs (ar n) (ksOf o E y.1.1 y.1) y.2 = true := (L.acc ..).symm.trans k
  simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at k
  exact ⟨a, rfl, k.1.1⟩
/-- every plan of the world is a built plan, under the coin key of its birth; rg = its inputs are in range -/
theorem plan_built (hP : P.Ok) (i : Inv E w G) {r x} (h : w.plan? r = some x) : ∃ b ∈ G.B, b.r = r ∧ ∃ n, w.nodes[x.tip]? = some n ∧
    Funded w n x.p x.req ∧ ∃ all f, Built o P box (ksOf o E x.p) (nkOf o E x.p) ((n.chain.length - 1) / P.E) x.req b.x.plan.dr.ck
      x.plan all f (∀ y ∈ x.req.ins, y.2.v ≤ P.MAX) := by
  obtain ⟨b, mb, e, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨s1, s2, s3, _⟩ := k.same
  rw [s1, s2, s3]
  refine ⟨b, mb, e, n, hn, fu, L.len n.chain ▸ part_built (low := X.low) hP (L.part .. ▸ pt :) (fun y m => (funded_pk L hP i fu y m).2.2) ?_⟩
  cases c : x.closed
  · exact .inl (by rw [k.opn c])
  · exact let ⟨_, _, _, j, _⟩ := k.join c; .inr ⟨_, _, j⟩
theorem plan_txid (i : Inv E w G) {r x} (h : w.plan? r = some x) (t : x.txid.isSome = true) : x.txid = some (x.plan.q.hd.m o P) := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  obtain ⟨id, e⟩ := Option.isSome_iff_exists.1 t
  obtain ⟨_, D, pr, rfl⟩ := k.press id e
  obtain ⟨_, s, _⟩ := device_some pr.sign
  obtain ⟨_, _, s, _⟩ := L.like.sign ((Safe.X.sign_put ..).symm.trans s)
  unfold sign at s; split at s <;> cases s
  exact e
end LedgerRules.ChainCircuits.Variants
