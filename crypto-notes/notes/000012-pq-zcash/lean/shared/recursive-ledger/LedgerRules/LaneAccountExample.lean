import LedgerRules.QuorumAccountExample
import LedgerRules.BuiltLaneNode
/-! The account story on the built lane (laneBuilt; a signature is the pair key, message in clear): decidable premises give the premises and results of
    lane_safe (auth and screen clauses too), lane_break, whole_lane, node_built_lane. Any pool hash o, any lane hash H. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam LedgerRules.ChainCircuits.TransparentLane
variable (H : Nat → List W4 → W4) (o : Ops W4) {Hs : Hist} (F : Fam o P0 Hs)
def hN (t : Nat) (l : List Nat) : Nat := (hB H (fun _ => true) t l).getD 0
def sgK (k m : Nat) : Bytes := Codec.toLE 33 (k + 256 * m)
/-- subsidy 180 in the first block, then 2; coinbase outputs wait one block -/
def cf : Cf W4 Bytes :=
  { P := { h := hB H fun _ => true, num := id, vf := fun _ _ k m e => Codec.ofLE e == k + 256 * m, isLock := (· == 0), wait := 1, sub := fun y => if y = 1 then 180 else 2
           must := fun _ => [], D := 8192 }
    up := W4.toNat, dn := W4.ofNat, branch := fun _ => 1, word := wordB H, dec := wireC.parse }
def dg (x : Sec Bytes) : W4 := .ofNat ((x.dig (cf H)).getD 0)
def muK (x : Sec Bytes) (y : Nat) (m : W4) (v : Int) : Nat := (Lane.hMu (cf H).P (x.tx (cf H) y m v 0).eff).getD 0
/-- a policy: keys 21 and 22, or key 23 from height 50; its calls; its address takes 100 from the first coinbase, and funds the deposit -/
def pol : Lane.Tree (Lane.HLeaf Nat) := .node (.leaf { th := 2, keys := .node (.leaf (1, 21)) (.leaf (1, 22)), abs := 0 })
  (.leaf { th := 1, keys := .leaf (1, 23), abs := 50 })
def BX : List (Lane.Cl Nat) := [(4, [1, 23]), (2, [1, hN H 4 [1, 23], 50])]
def l1 : Nat := hN H 2 [2, hN H 5 [hN H 4 [1, 21], hN H 4 [1, 22]], 0]
def rho : Nat := (Lane.polRoot (cf H).P pol).getD 0
/-- the leaf of key 8 -/
def lM : Nat := hN H 2 [1, hN H 4 [1, 8], 0]
/-- the first coinbase: 100 to the policy, 80 to key 8 -/
def cbA : Lane.Eff Nat := ⟨0, [], [⟨0, 100, 0, hN H 1 [rho H, 3]⟩, ⟨0, 80, 0, hN H 1 [lM H, 0]⟩], 0, 0, 1, 0⟩
def muA : Nat := (Lane.hMu (cf H).P (cbA H)).getD 0
def eP : Lane.Ent Nat := ⟨hN H 10 [muA H, 0], 100, 0, hN H 1 [rho H, 3], 1, true⟩
def xS (m : W4) : Sec Bytes := let ky (k : Nat) := hN H 4 [1, k]
  let x (g : Nat) : Sec Bytes := ⟨100, 0, 0, [⟨(eP H).id, 3, ⟨2, hN H 5 [ky 21, ky 22], 0⟩, [(false, hN H 2 [1, ky 23, 50])],
    [⟨[(false, ky 22)], 1, 21, sgK 21 g⟩, ⟨[(true, ky 21)], 1, 22, sgK 22 g⟩]⟩], []⟩
  x (hN H 11 [muK H (x 0) 2 m (-100), l1 H])
/-- a section with no bundle: key 8 mints 40 -/
def xM : Sec Bytes :=
  let x (e : Bytes) : Sec Bytes := ⟨80, 0, 0, [⟨hN H 10 [muA H, 1], 0, ⟨1, hN H 4 [1, 8], 0⟩, [], [⟨[], 1, 8, e⟩]⟩], [⟨1, 40, 0, (kM o).toNat⟩, ⟨0, 39, 0, 77⟩]⟩
  x (sgK 8 (hN H 11 [muK H (x []) 2 (dg H (x [])) 0, lM H]))
def xE : Sec Bytes := ⟨0, 20, 0, [], [⟨0, 3, 0, 88⟩]⟩
def lbK : List (Blk W4 × List (Mt W4)) → List Bytes × Lane.St Nat
  | [] => ([], .empty)
  | b :: r => let c := cf H; let (l, u) := lbK r; let hs := b.1.heads o P0
    let b0 : TransparentLane.Wire Bytes := ⟨hs.map fun h => if r.length = 1 then xS H h.txid else xE,
      if b.2.isEmpty then [] else [xM H o], u.ht, 0, [], 0, 0⟩
    let z := ((Lane.ready c.P 9 u (txs c b0 hs)).map (·.2)).getD u
    let cb := if r.isEmpty then (cbA H).outs else [⟨0, 2 + z.fees, 0, 99⟩]; let t := (Lane.close c.P z cb 0).getD z
    (wireC.enc { b0 with cb, cnt := t.B, st := (stDig c t).getD 0 } :: l, t)
def accK : Option Acc := accG o F (eP H).id (dg H (xS H .z)) (dg H xE) ((reads (cf H)).mints (dg H (xM H o)) 0 (2, false, xM H o)) (lbK H o · |>.1)
variable (s : Acc)
abbrev LK := laneBuilt o (cf H)
abbrev xsK := xsQ o F (LK H o) s.cl
def m0 : W4 := ((bodies (s.ch.map (·.1))).head?.map (·.m o P0)).getD .z
abbrev ShK : List ((Nat × Bool × Sec Bytes) × W4 × Int) := [((7, false, xE), s.y.1.m o P0, toInt s.y.1.vbal), ((2, false, xS H (m0 o s)), m0 o s, -100)]
abbrev lvK := lblks o P0 ((xsK H o F s).map (·.2.1)) s.ch
abbrev BL := laneB o (cf H) (ShK H o s) (BX H) (lvK H o F s)
abbrev cL := (cf H).lim (BL H o F s)
abbrev mu0 := muK H (xS H (m0 o s)) 2 (m0 o s) (-100)
abbrev g0 := hN H 11 [mu0 H o s, l1 H]
def AuK (c : Cf W4 Bytes) (lv : List (LBlk W4)) (i : Nat) : Prop :=
  (∃ y ∈ lv, ∃ x ∈ (reads c).secs y, i ∈ (reads c).ids x.1) ∧
  (c.P.h 10 [muA H, 0] = some i ∧ Lane.hMu c.P (cbA H) = some (muA H)) ∧ Lane.polRoot c.P pol = some (rho H) ∧
  c.P.h 1 [rho H, 3] = some (eP H).w ∧ ((xS H (m0 o s)).ctx (cf H) 2 (m0 o s)).isSome = true ∧
  Lane.hMu (cf H).P ((xS H (m0 o s)).tx (cf H) 2 (m0 o s) (-100) 0).eff = some (mu0 H o s) ∧ c.P.h 11 [mu0 H o s, l1 H] = some (g0 H o s) ∧
  ∀ y ∈ lv, ∀ b ∈ c.dec y.1, ∀ f ∈ txs c b y.2.1, ∀ q ∈ f.ins, q.id = i → ∃ u ∈ q.tris, Codec.ofLE u.ev = u.key + 256 * g0 H o s
set_option synthInstance.maxSize 1000 in
instance (c lv i) : Decidable (AuK H o s c lv i) := by unfold AuK; infer_instance
abbrev DN := clear1 F s.ch ++ (hon o s).calls 2 F (JQ s) ++ (U0 s).flatMap (cl1 2 F)
abbrev DK := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ (hon o s).calls 2 F (JQ s)) ++ (UQ s).flatMap (cl1 2 F)
def PreK : Prop := (runQ o F s (LK H o) s.cl).isSome = true ∧ AuK H o s (cL H o F s) (lvK H o F s) (eP H).id ∧ built o F s s.ch = true ∧ zero o = .ofNat 0 ∧ s.Lg.length = 2 ∧ counter s.ch = 131 ∧
  s.y.1 ∈ bodies (s.ch.map (·.1)) ∧ (∃ g ∈ s.y.1.pairs, (xq o s).hit o P0 Hs (JQ s) g = true) ∧
  (∀ x ∈ s.X, (R o (F.at' x.1) (upH Hs (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).any (·.all (Ver s ·)) = true ∧ (match x.2.1 with | .d .. => false | _ => true) = true) ∧
  (∀ x ∈ xq o s :: left o s, x.2.pk = x.1.pk o P0 ∧ x.2.cm o ∈ leafs o s.ch) ∧
  ∀ x ∈ s.Lg, (sign o (F.at' 6) byWord (fun _ _ => true) (kq o 0).au x.1.q).isSome = true ∧ x.1.q.fee.isSome = true ∧ x.1.q.hd = s.y.1.toHd ∧
    (pressL o (F.at' x.1.t) 2 x.1.sd (reads (cf H)) (chkPayee o) x.1.c x.1.en none true x.1.q (some (7, false, xE))).any (·.2.isSome) = true
set_option synthInstance.maxSize 1000 in
instance : Decidable (PreK H o F s) := by unfold PreK; infer_instance
def okK (t u : BT W4) : Bool := clean o o.H t (DK o F s) && clean o o.H t (EQ o F s) && clean o H u ((BL H o F s).map toW)
structure ResK (st : St W4 (Hs.S W4) × (LK H o).S) : Prop where
  ok : LaneTies (cf H) H
  acc : AcceptedN o P0 Hs F.sch LQ (LK H o) (chkQ o s) (xsK H o F s) s.ch st
  pre : AllTrue F (Ver s) (UQ s) ∧ (hon o s).Ok 2 F ∧ Knows o F.at' LQ (chkQ o s) ((xsK H o F s).map (·.2.2)) s.ch (Ans o (UQ s) LQ)
  node : AllTrue F (Ver s) (U0 s) ∧ ∀ l r, l :: r <:+ s.ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Backed F (U0 s) r.length f
  nc : NC o.H (zero o) (DK o F s) ∧ NC o.H (zero o) (EQ o F s) ∧ NC H (zero o) ((BL H o F s).map toW)
  lane : LaneSafe o P0 (cf H) (cL H o F s) (ShK H o s) ((xsK H o F s).map (·.2.1)) s.ch st.2
  /-- the screen clause, by LaneSafe.pressL at the presses made -/
  screen : s.Lg ≠ [] → ∃ y ∈ lvK H o F s, ∃ h x', (h, x') ∈ y.2.1.zip ((reads (cL H o F s)).read y.1).1 ∧
    h.txid = s.y.1.m o P0 ∧ Same (some (7, false, xE)) x'
  /-- the auth clause: at the policy's entry and the deposit's screen -/
  auth : ∃ y ∈ lvK H o F s, ∃ x ∈ (reads (cL H o F s)).secs y, ∃ n mu f q, LeftBy (cf H) (cL H o F s) (lvK H o F s) (eP H).id x.2.1 n mu f q ∧
    (∃ e l, Lane.Via (cL H o F s).P pol n (g0 H o s) e q l) ∧ ∃ a ∈ ShK H o s, Gives (cf H) (cL H o F s) a (g0 H o s) ∧ a.2.1 = x.2.1 ∧ Scr.eff (cf H) a = f.eff
def AllK : Prop := ∃ s, accK H o F = some s ∧ PreK H o F s ∧ ∃ st, ResK H o F s st
variable {H o F s}
theorem resK {t u} (h : PreK H o F s) (n : okK H o F s t u = true) : ∃ st, ResK H o F s st := by
  obtain ⟨r, ⟨⟨y, a1, x, a2, a3⟩, a4, a5, a6, a7, a8, a9, a0⟩, bt, dx, _, _, my, _, tr, pk, lg⟩ := h
  simp only [okK, Bool.and_eq_true] at n
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r; have an : AcceptedN _ _ _ _ _ _ _ _ s.ch _ := runQ_ok r
  have g : LaneTies (cf H) H := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  have l := lane_safe (Sh := ShK H o s) g P0_ok.on an.split.2 (clean_nc n.2)
  have al : AllTrue F (Ver s) (UQ s) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact ((Option.any_eq_true ..).1 (tr x mx).1).imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (all_eq_true.1 v.2 y m)⟩
  refine ⟨st, g, an, ⟨al, ⟨forall_mem_map.2 fun x m => ⟨(pk x m).1, ?_⟩, forall_mem_map.2 fun x m =>
    let ⟨_, e⟩ := Option.isSome_iff_exists.1 (lg x m).1; ⟨byWord, _, _, _, e, rfl⟩⟩, fun ⟨i, _, _⟩ _ k y m => ?_⟩,
    ⟨fun i e m => al i e ((mem_append.1 m).elim (map_subset _ filter_sublist.subset ·) (by simp)), built_ok bt⟩,
    ⟨clean_nc n.1.1, clean_nc n.1.2, clean_nc n.2⟩, l, fun e => ?_, y, a1, x, a2, ?_⟩
  · rcases mem_cons.1 m with rfl | m; rfl; obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
  · obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    exact ⟨.inr x.2, mem_map_of_mem mx, rfl, q, fun _ _ e => by simpa [e] using (tr x mx).2⟩
  · obtain ⟨x, m⟩ := exists_mem_of_ne_nil _ e
    obtain ⟨_, f, hd, p⟩ := lg x m; obtain ⟨_, p, _⟩ := (Option.any_eq_true ..).1 p
    obtain ⟨_, y, a, x', b, c, _⟩ := (l.pressL g dx P0_ok.on p fun _ q => by cases q; exact hd ▸ .head _).2 (.inl (by simp [f])) _ my hd
    exact ⟨y, a, _, x', b, rfl, c⟩
  · obtain ⟨i, mu, f, q, lb, k, _, p⟩ := l.auth y a1 x a2 (eP H) ⟨_, 0, _, a4.1, a4.2, rfl⟩ a3
    obtain ⟨e, w, _, m, _, hm, v⟩ := p pol _ 3 a5 a6
    obtain ⟨u, c1, c2⟩ := let ⟨y', _, b, _, b1, _, b2, b3, b4, b5, _⟩ := lb; a0 y' (b1.subset (.head _)) b b2 f b3 q b4 b5
    have : m = g0 H o s := by have := beq_iff_eq.1 (v.keys u c1).2; omega
    subst this
    have gv : Gives (cf H) (cL H o F s) ((2, false, xS H (m0 o s)), m0 o s, -100) (g0 H o s) := ⟨rfl, a7, _, _, a8, a9⟩
    exact ⟨i, mu, f, q, lb, ⟨e, w, v⟩, _, .tail _ (.head _), gv, k _ _ hm _ (.tail _ (.head _)) gv⟩
theorem resK' {t u} (h : (accK H o F).any (PreK H o F ·) = true) (n : (accK H o F).any (okK H o F · t u) = true) : AllK H o F :=
  let ⟨s, e, h⟩ := (Option.any_eq_true ..).1 h; have h := of_decide_eq_true h; ⟨s, e, h, resK h (by simpa [e] using n)⟩
variable (H o F) in
def tabK : BT W4 × BT W4 := ((accK H o F).map fun s => (tabOf o.H (DK o F s ++ EQ o F s), tabOf H ((BL H o F s).map toW))).getD (.nil, .nil)
/-! The closed instance at C = 4, change as an output. -/
def P4 : Par := { P0 with C := 4, own := false }
def dialLane (t : Nat) : Dial := { dialQuorum t with p := P4, m := 4, R := 3 }
theorem dial_lane_ok : DialOk P0 dialLane := ⟨okQuad.base, fun _ => ⟨{ P0_ok with C := by show 0 < 4 ∧ 4 ≤ 60; decide }, by show 2 < _; decide⟩⟩
abbrev FTwoLanes := famQ 1 .z .z QuadByteHash.p12 2 dial_lane_ok
theorem bx : Sm (BX H) := Sm_pair (Sm_pair Sm_nil)
/-- lane_break, whole_lane and node_built_lane apply -/
theorem laneEnds_of (h : AllK (shaH 1) oQ FTwoLanes) : ∃ s, accK (shaH 1) oQ FTwoLanes = some s ∧ ∃ (st : _) (r : ResK (shaH 1) oQ FTwoLanes s st),
    type_of% (lane_break r.ok P0_ok.on (ShK (shaH 1) oQ s) (bx (H := shaH 1)) r.acc.split.2) ∧
    type_of% (whole_lane dial_lane_ok r.pre.1 Tg_nil r.pre.2.1 r.ok (ShK (shaH 1) oQ s) (bx (H := shaH 1)) r.acc fun _ => r.pre.2.2) ∧
    type_of% (node_built_lane dial_lane_ok r.node.1 Tg_nil r.pre.2.1 r.ok (ShK (shaH 1) oQ s) (bx (H := shaH 1)) r.acc.split.1.toNode r.acc.split.2 fun _ => r.node.2) :=
  let ⟨s, e, _, st, r⟩ := h; ⟨s, e, st, r, lane_break r.ok P0_ok.on _ bx r.acc.split.2, whole_lane dial_lane_ok r.pre.1 Tg_nil r.pre.2.1 r.ok _ bx r.acc fun _ => r.pre.2.2,
    node_built_lane dial_lane_ok r.node.1 Tg_nil r.pre.2.1 r.ok _ bx r.acc.split.1.toNode r.acc.split.2 fun _ => r.node.2⟩
-- The premises of resK' under opsQuad and SHA-256: an INTERPRETED run, not a kernel proof.
#guard let t := tabK (shaH 1) oQ FTwoLanes; (accK (shaH 1) oQ FTwoLanes).any fun s => PreK (shaH 1) oQ FTwoLanes s && okK (shaH 1) oQ FTwoLanes s t.1 t.2 &&
  clean oQ oQ.H (tabOf oQ.H (DN oQ FTwoLanes s)) (DN oQ FTwoLanes s) && s.y.1.n == 5 && s.y.1.As.length == 2
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.laneEnds_of
