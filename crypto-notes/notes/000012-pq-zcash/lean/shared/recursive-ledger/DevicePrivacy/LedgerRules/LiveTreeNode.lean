import DevicePrivacy.LedgerRules.LivePath
import DevicePrivacy.LedgerRules.LivePack
import DevicePrivacy.LedgerRules.Upgrades
import DevicePrivacy.LedgerRules.SafeNodeLemmas
import LedgerRules.ParameterFloors
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! What the liveness games use of a node of the game tree. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreR o P Hs low)} {G : Ghost (coreR o P Hs low)} {n : Node (coreR o P Hs low)} {t : Nat}

abbrev ar (n : Node (coreR o P Hs low)) : Arch W (Hs.S W) := arch o P Hs n.chain
abbrev kOfA (o : Ops W) (E : Env W) (a : Acct) : PK W := pak o box (E.seed a.1) a.2
def spentAt (n : Node (coreR o P Hs low)) (m : Note W) : Prop := ∃ x ∈ n.exec, m ∈ x.mv.ins
def usedAt (n : Node (coreR o P Hs low)) (u : Nat) : Prop := ∃ x ∈ n.exec, x.head.ext.coin = u
variable (N D) in
structure NodeAt (n : Node (coreR o P Hs low)) : Prop where
  chain : Chain o P Hs n.chain n.st
  guard : Guard box N D (ar n).leaves (ar n).views (spentAt n) (usedAt n)
  ancs : ancsC o P (ar n).ancs ⊆ D
  led : Led n.exec
  made : ∀ s ∈ LedgerRules.made n.exec, ∃ l ∈ (ar n).leaves, s.1 ∈ l
  dead : ∀ {z a}, BOk box N (fun _ => True) D z → a ∈ z.sps o P → spentAt n (a.note o P) → (ar n).live o P Hs (a.mkk o P) ≠ true
  birth : ∀ {z a}, BOk box N (fun _ => True) D z → Anch o P Hs (ar n).leaves (ar n).views z → a ∈ z.sps o P →
    (a.cm o P, a.p.v.toNat) ∈ LedgerRules.made n.exec
theorem at_of (c : Cx o P D) {ls i} (h : Wch E w ls i n) (k1 : chainC N.sc n.chain ⊆ D)
    (k2 : (wits w).flatMap (witC N.sc) ⊆ D) : NodeAt N D n := by
  obtain ⟨Z, pl, H, e, ch⟩ := wch_ok c h k1 k2
  obtain ⟨_, a2, a3⟩ := ch.arch
  have s : ∀ m, spentAt n m ↔ ∃ z ∈ Z, m ∈ (z.mv o P).ins := fun m => by
    simp only [spentAt, e, mem_map]
    exact ⟨fun ⟨_, ⟨z, a, r⟩, b⟩ => ⟨z, a, by subst r; exact b⟩, fun ⟨z, a, b⟩ => ⟨_, ⟨z, a, rfl⟩, b⟩⟩
  have u : ∀ v, usedAt n v ↔ ∃ z ∈ Z, z.b.coin = v := fun v => by
    simp only [usedAt, e, mem_map]
    exact ⟨fun ⟨_, ⟨z, a, r⟩, b⟩ => ⟨z, a, by subst r; exact b⟩, fun ⟨z, a, b⟩ => ⟨_, ⟨z, a, rfl⟩, b⟩⟩
  refine ⟨ch, ?_, fun _ m => k1 (by simp only [chainC, mem_append]; exact .inl (.inl (.inl m))), e ▸ H.led c, fun y m => ?_,
    fun {z a} b ma sp lv => ?_, fun {z a} b an ma => ?_⟩
  · rw [a2, a3, funext fun m => propext (s m), funext fun m => propext (u m)]; exact guard_of c H
  · obtain ⟨_, mx, m⟩ := mem_flatMap.1 (e ▸ m)
    obtain ⟨z, mz, rfl⟩ := mem_map.1 mx
    rw [(ex_reads c (H.body z mz).1).2] at m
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
    rw [(ex_reads c (H.body y my).1).2, ← e1, ← e2]; exact mem_map_of_mem mk
/-- the calls of the chains and of all proofs held -/
def baseC (N : SC o P Hs) (w : World (coreR o P Hs low)) : List (Safe.Call W) :=
  w.nodes.flatMap (fun n => chainC N n.chain) ++ (wits w).flatMap (witC N)
theorem at_node (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) : NodeAt N D n :=
  let ⟨_, h⟩ := i.node t n hn
  at_of c h (fun _ m => k (mem_append_left _ (mem_flatMap.2 ⟨n, h.mem, m⟩))) fun _ m => k (mem_append_right _ m)
theorem at_child (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {b tab tb st cs oks}
    (f : LedgerRules.Fits E w n b tab tb st cs oks) (g : ∀ y ∈ tab, y ∈ wits w) (k1 : chainC N.sc (b :: n.chain) ⊆ D) :
    NodeAt N D (child w n (linkOn w n b tb) st) :=
  let ⟨_, h⟩ := i.node t n hn
  at_of c (f.wch i h g) k1 fun _ m => k (mem_append_right _ m)
theorem NodeAt.len (h : NodeAt N D n) : (ar n).views.length = n.chain.length := h.chain.len
theorem NodeAt.st (h : NodeAt N D n) : (ar n).st = n.st := h.chain.arch.1
theorem fits_iff {b tab tb st cs oks} : LedgerRules.Fits E w n b tab tb st cs oks ↔ apply o P Hs n.st b = .ok st ∧
    restrict tab (b.flatMap (Pack.facts o P)) = some tb ∧ extOk w n (heads b) = true ∧
    coinsOk oks ((coreR o P Hs low).txs b) = true := by
  refine ⟨fun ⟨⟨_, _, a, r, _⟩, x, y⟩ => ?_, fun ⟨a, r, x, y⟩ => ⟨⟨_, [], ?_, r, nofun⟩, x, y⟩⟩
  · obtain ⟨s, q, e⟩ := Option.map_eq_some_iff.1 a
    cases e; exact ⟨toOption_ok q, r, x, y⟩
  · exact (congrArg (fun r : Except Ck _ => r.toOption.map fun s => (s, b.flatMap (Pack.facts o P), ([] : List (W × W)))) a)

/-- the constants that the slot declares to the games are those of its law; capacity may ask ok of the tags read -/
structure Decl (law : Law o P Hs) (ok : W → Nat → Prop := fun _ _ => True) : Prop where
  early : Hs.early = law.cut
  kept : Hs.kept = law.back + 1
  cap : ∀ x ps, ps.length ≤ P.C → x ≤ Hs.cap → (∀ p ∈ ps, p.1 = true → ∀ w < x, ok p.2.1 w) → law.cap x ps
  wide : P.room ≤ law.wide
theorem Decl.any {law : Law o P Hs} (d : Decl law) (ok) : Decl law ok :=
  ⟨d.early, d.kept, fun x ps a b _ => d.cap x ps a b fun _ _ _ _ _ => trivial, d.wide⟩
variable (N D) in
/-- the tag of key mk at index w is among the listed calls -/
abbrev nfIn (mk : W) (w : Nat) : Prop := N.nfC mk (.ofNat w) ⊆ D
theorem fair_room [Flo P Hs] (hP : P.Ok) (f : fair mde w = true) (hn : w.nodes[t]? = some n) :
    n.chain.length + 2 < 2 ^ P.dH ∧ ∀ k ≤ n.chain.length + 1, P.x k ≤ Hs.cap := by
  have e : n.chain.length / P.E + 1 < min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2) := (fair_cap (by exact ⟨Flo.n Hs, (by decide : 64 ≤ 32768), Flo.v Hs, Flo.life (P := P) (Hs := Hs)⟩) f).2 n (mem_of_getElem? hn)
  have e := Nat.lt_min.1 e
  have p := P.E_pos
  have a := Nat.lt_div_mul_add (a := n.chain.length) p
  refine ⟨?_, fun k l => ?_⟩
  · have := Nat.mul_le_mul_right P.E (show n.chain.length / P.E + 3 ≤ 2 ^ (P.dH - P.lgE) by
      have := e.2; generalize n.chain.length / P.E = q at *; generalize 2 ^ (P.dH - P.lgE) = r at *; omega)
    rw [Par.E, ← Nat.pow_add, Nat.sub_add_cancel hP.d.1, ← Par.E, Nat.add_mul] at this; omega
  · have : P.x k ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
    omega
theorem tag_eq (a : Node (coreR o P Hs low)) : tagEpoch _ a = P.x a.chain.length :=
  congrArg (· / P.E) (show a.chain.length - (P.lag + 1) = a.chain.length - 1 - P.lag by omega)
theorem Decl.age {law : Law o P Hs} {ok} (d : Decl law ok) {a : Node (coreR o P Hs low)}
    (l : n.chain.length + (coreR o P Hs low).early < (tagEpoch _ a + 2) * (coreR o P Hs low).E) :
    n.chain.length ≤ Hs.exp (P.x a.chain.length) := by
  have l : n.chain.length + Hs.early < (P.x a.chain.length + 2) * P.E := tag_eq a ▸ l
  have := law.exp.2 (P.x a.chain.length); have := d.early; omega
theorem heldC_mono {S : SC o P Hs} {k m x x'} (h : x ≤ x') : heldC S k m x ⊆ heldC S k m x' := fun _ q =>
  (mem_append.1 q).elim (mem_append_left _) fun q => let ⟨j, a, b⟩ := mem_flatMap.1 q
    mem_append_right _ (mem_flatMap.2 ⟨j, mem_range.2 (by have := mem_range.1 a; omega), b⟩)
/-- a held note is its account's, filed under every anchor from the credit on, and unspent -/
theorem held_ok (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {y} (h : y ∈ held w n)
    (d : heldC N.sc (kOfA o E y.1) y.2.1 (P.x n.chain.length) ⊆ D) :
    y.1 ∈ E.accts ∧ y.2.1.pk = (kOfA o E y.1).pk o P ∧ ¬ spentAt n y.2.1 ∧
    ∀ j a, j ∈ n.path → y.2.2 ≤ j → w.nodes[j]? = some a → ∃ l ∈ (ar n).leaves.take a.chain.length, y.2.1.cm o ∈ l := by
  obtain ⟨cr, _, _, pa, af⟩ := held_read.1 h
  obtain ⟨ac, u, _, _, hu, _, ok, _⟩ := i.credit y cr
  obtain ⟨s, e, _⟩ := i.up hn pa hu
  have U := at_node (N := N) c i k hu
  obtain ⟨pk, ⟨l, ml, g⟩, ns⟩ := ((archOk c.ok N.toSound _).accept_iff c.ok U.guard
    (fun _ q => d (heldC_mono (by rw [U.len]; exact P.x_mono s.length_le) q))).1 ok
  refine ⟨ac, pk, fun ⟨x, mx, m⟩ => (mem_append.1 (e ▸ mx)).elim (fun q => ns ⟨x, q, m⟩) (af x · m), fun j a pj le ha => ⟨l, ?_, g⟩⟩
  exact ((at_node (N := N) c i k hn).chain.pre c.ok N.toSound s).1 _ (i.up ha (i.below hn pa pj ha le) hu).1.length_le ml
theorem wd_tab (i : Inv E w G) (k : baseC N.sc w ⊆ D) {lk : Look W} {f x} (l : lk f = some x) (m : (f, x) ∈ wits w) :
    Wd box N (fun _ => True) D lk f :=
  let ⟨s, r, _⟩ := i.good _ m
  ⟨x, l, Option.isSome_iff_exists.2 ⟨s, r⟩, fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)), fun _ _ _ _ => trivial⟩
theorem ancIn_mem {b : Blk W} {y} (m : y ∈ b.flatten) : ∃ y' ∈ b.flatten, y'.1 = y.1 ∧ y'.2.2 = ancIn o b y.1 := by
  unfold ancIn
  cases q : b.flatten.find? (·.1 == y.1) with
  | none => have := find?_eq_none.1 q y m; simp at this
  | some z => exact ⟨z, mem_of_find?_eq_some q, by simpa using find?_some q, rfl⟩
/-- the witnesses that block b with table tb gives to a body -/
def zIn (b : Blk W) (tb : Tab (coreR o P Hs low)) (t : Nat) (y : Body W) : WB W := wbOf o P (LedgerRules.look tb) y (ancIn o b y) t 0
theorem zIn_ok (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (A : NodeAt N D n) {b : Blk W} {tab tb}
    (re : restrict tab (b.flatMap (Pack.facts o P)) = some tb) (g : ∀ y ∈ tab, y ∈ wits w)
    (hd : ∀ y ∈ b.flatten, hdC o y.1.toHd ⊆ D) (nat : ∀ y ∈ b.flatten, BodyOk o P Hs (ar n).ancs (ar n).views.length y)
    {y} (m : y ∈ b.flatten) : let z := zIn b tb (ar n).views.length y.1
    BOk box N (fun _ => True) D z ∧ Anch o P Hs (ar n).leaves (ar n).views z ∧ moves o P b (LedgerRules.look tb) y.1 = z.mv o P := by
  obtain ⟨y', m', e1, e2⟩ := ancIn_mem (o := o) m
  have a := archOk c.ok N.toSound n.chain
  have wd : ∀ f ∈ y'.1.facts o P y'.2.2, Wd box N (fun _ => True) D (LedgerRules.look tb) f := fun f mf => by
    obtain ⟨p, mp, my⟩ := mem_flatten.1 m'
    obtain ⟨x, l, mx⟩ := (restrict_cov re).look (mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨y', my, mf⟩⟩)
    exact wd_tab i k l (g _ (restrict_sub re _ mx))
  obtain ⟨an, kn, _⟩ := (nat y' m').known
  have := wb_ok (id := 0) c a.spec.anc (a.spec.n ▸ a.spec.room) A.ancs a.root (nat y' m') (a.spec.anc.le kn) (hd y' m') wd
  rw [e1, e2] at this wd
  exact ⟨this.1, this.2, moves_eq c.ok (this.1.cells c).1 wd fun _ q s => let ⟨_, _, p⟩ := this.1.ap q; p.real s⟩
theorem hd_in {S : SC o P Hs} {b : Blk W} {ch} (k : chainC S (b :: ch) ⊆ D) : ∀ y ∈ b.flatten, hdC o y.1.toHd ⊆ D :=
  fun y m _ q => k (mem_append_right _ (mem_flatMap.2 ⟨b, .head _, mem_flatMap.2 ⟨y, m, q⟩⟩))
theorem mem_link {b : Blk W} {tb} {y : Ent W} (m : y ∈ b.flatten) : ∃ x ∈ (linkOn w n b tb).exec,
    x.head = (coreR o P Hs low).head y.1 ∧ x.mv = moves o P b (LedgerRules.look tb) y.1 :=
  ⟨_, mem_map_of_mem (mem_map_of_mem m), rfl, rfl⟩
variable (N D) in
/-- no witness of the body has a virtual action -/
def Plain (b : Body W) : Prop := ∀ z : WB W, z.b = b → BOk box N (fun _ => True) D z → Real o P z
/-- the entries of a block that fits are ready and apart -/
theorem fits_ready' (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n)
    {b : Blk W} (pl : ∀ y ∈ b.flatten, Plain N D y.1) {tab tb st cs oks} (f : LedgerRules.Fits E w n b tab tb st cs oks) (g : ∀ y ∈ tab, y ∈ wits w)
    (k1 : chainC N.sc (b :: n.chain) ⊆ D) : let z := zIn b tb (ar n).views.length
    (∀ y ∈ b.flatten, Ready box (ar n) N D (spentAt n) (usedAt n) y (z y.1) ∧ moves o P b (LedgerRules.look tb) y.1 = (z y.1).mv o P) ∧
    (b.flatten.Pairwise fun y y' => Apart o P (z y.1) (z y'.1)) ∧ b.leaves.length ≤ P.room ∧ (!P.one || b.all Pack.one) = true := by
  intro z
  have A := at_node (N := N) c i k hn
  have s := (at_child c i k hn f g k1).led.sN
  obtain ⟨ap, re, ex, _⟩ := fits_iff.1 f
  obtain ⟨⟨_, fit, one⟩, nat, _⟩ := ((archOk c.ok N.toSound n.chain).spec.apply_iff c.ok N.toSound).1 (A.st ▸ ap)
  have ok := fun y m => zIn_ok c i k A re g (hd_in k1) nat (y := y) m
  have hs := fun (y : Ent W) m => (extOk_head ex (x := (coreR o P Hs low).head y.1) (mem_map_of_mem (mem_map_of_mem m))).2.2.1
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
    · exact r.1 u (show u ∈ (moves o P b (LedgerRules.look tb) y.1).ins from (ok y m).2.2 ▸ q) u
        (show u ∈ (moves o P b (LedgerRules.look tb) y'.1).ins from (ok y' m').2.2 ▸ q') rfl
    · exact r.2 q e.symm
theorem fits_ready (nv : P.vt.on = false) (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n)
    {b : Blk W} {tab tb st cs oks} (f : LedgerRules.Fits E w n b tab tb st cs oks) (g : ∀ y ∈ tab, y ∈ wits w)
    (k1 : chainC N.sc (b :: n.chain) ⊆ D) : type_of% (fits_ready' c i k hn (fun _ _ _ _ _ => no_virt nv _) f g k1) :=
  fits_ready' c i k hn (fun _ _ _ _ _ => no_virt nv _) f g k1
end DevicePrivacy.LedgerRules.ChainCircuits
