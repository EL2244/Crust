import TraceKit
import LedgerRules.AuthorityQuorumRows
import LedgerRules.EitherOrderShift
import LedgerRules.DeviceAccounts
import LedgerRules.Press
/-! A trace ends in an illicit block or, for the device and the lane's state digest, in a request or state that must be refused; ok = it is taken (the attack wins). -/
open LedgerRules LedgerRules.ChainCircuits Tr
abbrev At := (P : Par) → Ch P → (Nat → Nt) → Except String Unit
def fin {P} (c : Ch P) (t : Tx) : Except String Unit := do let _ ← c.add [t]
def one {P} (c : Ch P) (n : Nt) (h := 3) (q : Opt := {}) (v : U := 10) (au := 500) := mk c h [⟨au, [.sp n, .out 500 v], 0, 9⟩] q
def wv (t : Tx) (k : Nat) (f : VW → VW) : Tx := { t with vs := t.vs.modify k fun x => (x.1, f x.2) }
def ws (t : Tx) (f : SWit Nat U Bool → SWit Nat U Bool) : Tx := { t with ss := t.ss.map f }
def wb (t : Tx) (f : Body Nat → Body Nat) : Tx := { t with b := f t.b }
def pos (i : Nat) (f : Ps → Ps) (w : VW) : VW := { w with pos := w.pos.modify i f }
def row (f : Row Nat U Bool → Row Nat U Bool) (w : VW) : VW := { w with hist := w.hist.modify 0 f }
/-- note 3 spent in block t1 on anchor h1, again in t2 on h2; f edits the second; clean = the chain without the spend -/
def twice (t1 h1 t2 h2 : Nat) (f : (P : Par) → Ch P → Ch P → (Nat → Nt) → Tx → Tx := fun _ _ _ _ t => t) : At := fun P c n => do
  let d ← c.to t2; let c ← c.to t1; let c ← c.add [one c (n 3) h1]; let c ← c.to t2; fin c (f P c d n (mk c h2 [⟨500, [.sp (n 3) 2], 0, 9⟩]))
def hist {P} (c : Ch P) (h : Nat) (x : Nt) := ((mk c h [⟨500, [.sp x 2], 0, 9⟩]).vs.head?.map (·.2.hist)).getD []
/-- rows for note 3 whose gaps are the neighbours (side 0 below, 1 above) of its tag -/
def beside (side : Nat) (P : Par) (c : Ch P) (h : Nat) (t : Tx) : Tx := wv t 0 fun w =>
  let mk_ := (w.pos.headD ⟨false, false, false, 0, 0, 0, 0, 0, 0, [], r0⟩).mkk A P; let x := P.x h; let fs := (List.range (x - P.own.toNat)).map (setOf P P.own ((c.blks.take h).map (Blk.view o P ·)))
  let rs := (reads P.own 0 x).map fun j => (gapRead o P P.own fs (fs.map (fileRoot o P)) 0 mk_ 0 j).getD (let l := fs.getD j []; let i := (sortW o l).idxOf (nfOf P A mk_ (.ofNat j)) + side; let g := (gaps o (sortW o l)).getD i (0, 0)
    ⟨[g.1, g.2, mk_], [], [g.1 == 0, g.2 == 0, P.own && j % 2 == 1, true, false], pathOf o DomainTagNumber.hn P.dF (gapLeaves o l) i ++ pathOf o DomainTagNumber.hn (P.dH - P.lgE) (fs.map (fileRoot o P)) j⟩)
  { w with hist := rs ++ w.hist.drop rs.length }
/-- an old rho again, three epochs later: twin of an output -/
def late (cs : (Nat → Nt) → List Ce) (ed : Nat → Nat → Nat → VW → VW) (q : Opt := {}) : At := fun P c n => do
  let t := one c (n 3); let c ← c.add [t]; let c ← c.to 13; let g := (n 3).cm P; let r := mk c 13 (cs n) { q with ed := ed (o.H DomainTagNumber.r [9, g]) g }
  if r.b.pairs.contains (t.b.pairs.getD 1 (0, 0)) then fin c r else throw "no twin"
def c1 (n : Nat → Nt) : List Ce := [⟨500, [.sp (n 4), .out 500 10], 0, 9⟩]
def c2 (n : Nat → Nt) : List Ce := [⟨500, [.sp (n 4), .out 500 0 5], 0, 9⟩, ⟨500, [.out 500 10], 0, 9⟩]
def c3 (n : Nat → Nt) : List Ce := [⟨500, [.out 500 10, .out 500 0 5], 0, 9⟩, ⟨500, [.sp (n 4)], 0, 9⟩]
def two {P} (c : Ch P) (n : Nat → Nt) (q : Opt := {}) := mk c 3 [⟨500, [.sp (n 3), .out 500 10], 0, 9⟩, ⟨500, [.sp (n 4)], 0, 9⟩] q
def vt {P} (c : Ch P) (n : Nat → Nt) (v : U := 90) (q : Opt := {}) := one c (n 0) 3 q v 100
/-- the victim signs the plan a, the thief files b -/
def swap (a b : (P : Par) → Ch P → (Nat → Nt) → Tx) : At := fun P c n => fin (c.sign 100 (a P c n)) (b P c n)
def noclr (w : VW) : VW := { w with pos := w.pos.map fun p => { p with r := false } }
def fake (n : Nat → Nt) : Nt := { n 3 with v := 500 }
def fork {P} (c : Ch P) : Except String (Ch P × Nt) := do
  let d := c.cut 2; let t := mk d 2 [⟨500, [.out 500 500 8], 0, 9⟩] { vbal := 0 - 502, coin := 8 }; pure (← d.add [t], ⟨500, 0, 501, 8, (t.b.pairs.headD (0, 0)).2, 500⟩)
/-- lift t to the anchor of length h along the path of anchor j -/
def lift {P} (c : Ch P) (h j : Nat) (t : Tx) : Tx := match (⟨genesis o P (Hs P), [], [], c.ar⟩ : Arch Nat _).lift o P j h with
  | some l => { t with h, anc := c.anc h, vs := t.vs.map fun x => ({ l with low := t.anc } :: x.1, x.2) } | none => t
def ov (n : Nat → Nt) : List Ce := [⟨100, [.sp (n 0), .out 100 0 11], 0, 2⟩, ⟨100, [.out 100 100 12, .out 100 0 13], 0, 2⟩, ⟨100, [.sp (n 1), .out 100 0 14], 1, 3⟩, ⟨500, [.out 500 90 15], 3, 4⟩]
def nt (P : Par) (x : Nt) : Note Nat := ⟨pkw P x.au, x.psi, x.rcm, x.v⟩
def acc {P} (c : Ch P) (x : Note Nat) : Except String Unit := if accept o P (Hs P) (arch o P (Hs P) c.blks.reverse) ⟨100, 0, 101, 0⟩ x then pure () else throw "refused"
/-- the victim presses cell 0 and is shown action i of cell j as a condition, k times; f edits what is shown -/
def cnd (cs : (Nat → Nt) → List Ce) (j i k : Nat) (f : (P : Par) → (Nat → Nt) → Ps → Nat → Note Nat) : At := fun P c n => do
  let t := mk c 3 (cs n)
  let some (_, w) := t.vs[j]? | throw "-"
  let some p := w.pos[i]? | throw "-"
  let pub := t.b.vpub o P 0 j
  let as := (pub.on.zip w.pos).map (fun q => if q.1 then q.2.a A P w.rho else 0) ++ [if pub.last then feeDesc A P w.kF w.w w.cap else 0]
  let q : SReq Nat := ⟨t.b.toHd, 0, [], .replicate k ⟨j, i, w.link A P pub, as, f P n p w.rho, 3⟩, none⟩
  if let some x := (q.cks o P au0 (fun _ _ => true) 100).find? fun x => !(P.off x.1 || x.2 || x.1 == .dSome) then throw (toString (repr x.1))
  fin c t
/-- t of [10, 20, 600] on 3 rows; the thief signs for keys >= 500 and for 0 only -/
def quo (t : U) (f : Quo Nat → List (Row Nat U Bool)) : At := fun P _ _ => let p : Quo Nat := ⟨t, [(10, 1), (20, 2), (600, 3)], 5⟩; let r := f p; let l := quorumMet A 1 2 (p.au o 2) r
  if !P.ok l then throw (why (P := P) l) else if (ports A 1 r).all fun x => x.1 ≥ 500 || x.1 == 0 then pure () else throw "sSig"
/-- either-order rows: the victim presses [lo, hi) (or not at all) and so signs the item of cell lo; hd names the cells proved as signed, au their key -/
def ordW (cs : (Nat → Nt) → List Ce) (pr : Option (Nat × Nat)) (hd : List Bool) (au : Option Nat := none) : At := fun P c n => do
  let t := mk c 3 (cs n) { chg := some 500 }
  if let some (lo, hi) := pr then let _ ← c.press (cs n) t t lo hi
  for (s, k) in t.ss.zipIdx do
    let x := t.b.spub o P k; let p := t.ss.getD ((k + t.ss.length - 1) % t.ss.length) s; let w : LW Nat U Bool := ⟨au.getD s.au, 0, s.rest, 0, p.rest, s.blinds, p.blinds, s.lo, s.hi, hd.getD k false⟩
    if !okL o P x w then throw (why (P := P) (Lcore A P x w))
    if w.hd && w.au < 500 && pr.map (·.1) != some k then throw "sSig"
  fin (c.as { P with off := fun y => y == .coverS || P.off y }) t
def KL (s : Nat) : Nat × Nat := (o.H 1000 [s], o.H 1001 [s])
/-- roster of these seeds under label 7; seed 1 is the victim's device -/
def ros (t : U) (sds : List Nat) : Roster Nat := let l := sds.foldr (insBy o fun a => (myLeaf o KL a 7).1) []
  let R : Roster Nat := ⟨7, 4, t, l.map (myLeaf o KL · 7), []⟩; { R with cs := l.map (myShare o · R) }
def R0 := ros 2 [1, 2, 3]
def mine (R : Roster Nat) := R.ks.idxOf (myLeaf o KL 1 7)
def enr (P : Par) (R : Roster Nat) := (enrol o P KL 2 2 1 R).isSome
def cd (R : Roster Nat) := R.card o KL 2 1
def en0 := (cd R0).tag o 2 1
def c1s (i : Nat) : Card Nat := ⟨true, i, 1, 1, 0, i, 0, i, 0⟩
def yes (b : Bool) : Except String Unit := if b then pure () else throw "refused"
def keptIn (P : Par) (c : Card Nat) (j : Nat) : Bool := let q : SReq Nat := ⟨⟨1, [0], 0 - 9, 1, 0, 5, 0, []⟩, 0, [⟨[⟨false, ⟨c.pk o P 2 1 j, 0, 0, 9⟩, 0, none⟩], [], 0, 0, 0, 0, false, none⟩], [], some 600⟩
  c.own o P (some 0) q
/-- block lane: section = (vin, ids, out, mints (k, v)); input 7 is the victim's, signed on txid 40 only; the pool holds 100, input 6 is spent -/
abbrev Sc := Nat × List Nat × Nat × List (Nat × U)
def dg (x : Sc) := o.H 55 (x.1 :: x.2.2.1 :: x.2.1.length :: x.2.1 ++ x.2.2.2.flatMap fun y => [y.1, y.2.toNat])
def ow (m : Nat) (x : Sc) : List (Nat × Nat × U) := x.2.2.2.zipIdx.map fun (y, j) => (o.H 55 [m, j], y)
def lb (hs : List (Nat × Nat × Nat × Int)) (a : List (Option Sc)) (b : List Sc) (ms : List (Nat × Nat × U)) : At := fun P _ _ =>
  (((lane1 o P ⟨Sc, dg, (·.2.1), (·.1), (·.2.2.1), fun m _ => ow m, fun _ => (a, b)⟩ (fun i m => i != 7 || m == 40) (fun i => if i == 0 then 0 else 50) (fun _ => 60) fun _ => 0).block ([6], [], 100) 3 []
    (hs.map fun h => { (Blk.heads o P [[(⟨⟨1, [], 0, 1, 0, 0, 0, []⟩, 0, [], 0, 0⟩, 0, 0)]]).head (by simp [Blk.heads]) with txid := h.1, dig := h.2.1, id := h.2.2.1, vbal := h.2.2.2 }) ms).mapError fun e => toString (repr e)).map fun _ => ()
def s7 : Sc := (50, [7], 0, [(11, 50)])
def sx : Sc := (0, [], 90, [])
/-- a press with the change on (lane digest, id, vbal), shown section x; cell words are not under test -/
def pn (ld id : Nat) (vb : U) (x : Option Sc) (c := c1s 0) (n : U := 1) (dg := dg) : At := fun P _ _ => let Q := { P with off := fun y => y == .dCell || P.off y }
  yes (pressL o Q 2 1 ⟨Sc, dg, (·.2.1), (·.1), (·.2.2.1), fun m _ => ow m, fun _ => ([], [])⟩ chkEmpty' c (c.tag o 2 1) none true
    ⟨⟨n, [0], vb, 1, 0, id, ld, []⟩, 0, [⟨[⟨true, ⟨5, 0, 0, 100⟩, 0, none⟩], [0, 0], 0, 0, 0, 0, false, some (5, 0, 10, 1)⟩], [], none⟩ x).isSome
where chkEmpty' := chkEmpty o P0
def M : U := 2^61
def tr (a b : String) (l : List Ck) (f : At) : String × String × List Ck × At := (a, b, l, f)
def traces : List (String × String × List Ck × At) := [
 tr "value" "more change" [.link] (fun _ c n => fin c (one c (n 3) 3 { w := some 200 })), tr "value" "sum not under A" [.i_L_s] (fun _ c n => fin c (one c (n 3) 3 { w := some 200 })),
 tr "value" "negative output" [.rng] (fun _ c n => fin c (one c (n 3) 3 {} (0 - 50))), tr "value" "w wraps" [.wmax] (fun _ c n => fin c (one c (n 3) 3 {} 900)),
 tr "value" "invented note" [.path] (fun _ c n => fin c (one c (fake n))), tr "value" "link opens higher" [.link] (fun _ c n => fin c (two c n { w := some 400, ed := fun k w => if k = 1 then { w with prev := { w.prev with s := 377 } } else w })),
 tr "value" "wrap by outputs" [.count] (fun _ c n => fin c (mk c 3 (⟨500, [.sp (n 3), .out 500 0 30], 0, 9⟩ :: (List.range 4).map fun i => ⟨500, [.out 500 M (2*i+10), .out 500 M (2*i+11)], 0, 9⟩))),
 tr "value" "vbal over range" [.vbal] (fun _ c n => do let c ← c.add ((List.range 4).map fun i => mk c 3 [⟨500, [.out 500 0 (70 + i)], 0, 9⟩] { coin := 20 + i, vbal := 0 - M }); fin c (mk c 3 [⟨500, [.sp (n 3), .out 500 M 10], 0, 9⟩, ⟨500, [.out 500 M 11, .out 500 M 12], 0, 9⟩, ⟨500, [.out 500 M 13], 0, 9⟩] { vbal := 2^63 - 10 })),
 tr "value" "cap over w" [.capw] (fun _ c n => fin c (one c (n 3) 3 { cap := 200, fee := 150 })), tr "value" "cmF larger" [.cmF] (fun P c n => fin c (wb (one c (n 3)) fun b => { b with cmF := cmOf A (kw P 500 99) (b.As.headD 0) 500 })),
 tr "value" "cm on the wire larger" [.g0] (fun P c n => fin c (wb (one c (n 3)) fun b => { b with pairs := b.pairs.modify 1 fun g => (cmOf A (kw P 500 0) g.2 500, g.2) })),
 tr "value" "unproved action" [.count] (fun P c n => fin c (wb (one c (n 3)) fun b => { b with pairs := b.pairs ++ [(cmOf A (kw P 500 0) 5 500, 5)] })), tr "value" "n = 0, free cmF" [.count] (fun P c n => fin c (wb (one c (n 3)) fun b => { b with n := 0, As := [], pairs := [], cmF := cmOf A (kw P 500 0) 5 500 })),
 tr "value" "anchor of a dead fork" [.known] (fun _ c _ => do let (d, x) ← fork c; fin c (one d x)), tr "value" "roots not the anchor's" [.anc] (fun _ c _ => do let (d, x) ← fork c; fin c { one d x with anc := c.anc 3 }),
 tr "value" "V uncovered" [.coverV] (fun _ c n => fin c { one c (fake n) with vs := [] }), tr "value" "S uncovered" [.coverS] (fun _ c n => fin c { vt c n with ss := [] }),
 tr "one spend" "lift from a fork" [.liftIn] (fun _ c _ => do let (d, x) ← fork c; let c ← c.to 4; fin c (lift c 4 3 (one d x))),
 tr "one spend" "lift under own sp" [.liftAn] (fun _ c _ => do let (d, x) ← fork c; let d ← d.to 4; let c ← c.to 4; fin c { lift d 4 3 (one d x) with anc := c.anc 4 }),
 tr "one spend" "lifted over three seams" [.age] (twice 3 3 14 3 fun _ c _ _ t => lift c 14 10 (lift c 10 6 (lift c 6 3 t))), tr "one spend" "lifted, index word raised" [.xe] (twice 3 3 14 3 fun _ c _ _ t => wb (lift c 14 10 (lift c 10 6 (lift c 6 3 t))) fun b => { b with x := 3 }),
 tr "one spend" "same index" [.p0, .p1] (twice 3 3 4 4), tr "one spend" "next index" [.p0] (twice 4 3 10 8), tr "one spend" "later index first" [.p1] (twice 5 5 6 4), tr "one spend" "expired" [.age, .known] (twice 3 3 13 3), tr "one spend" "two indices back" [.age, .known] (twice 9 9 10 4),
 tr "one spend" "false index word" [.idx, .xe] (twice 3 3 6 4 fun _ _ _ _ t => wb t fun b => { b with x := 1 }), tr "one spend" "no history" [.cover] (twice 3 3 13 13), tr "one spend" "rows of another note" [.gapMk] (twice 3 3 13 13 fun _ c _ n t => wv t 0 fun w => { w with hist := hist c 13 (n 4) }),
 tr "one spend" "rows of another chain" [.gapIn] (twice 3 3 13 13 fun _ _ d n t => wv t 0 fun w => { w with hist := hist d 13 (n 3) }), tr "one spend" "gap below the tag" [.gapHi] (twice 3 3 13 13 fun P c _ _ => beside 0 P c 13), tr "one spend" "gap above the tag" [.gapLo] (twice 3 3 13 13 fun P c _ _ => beside 1 P c 13),
 tr "one spend" "end bit on a middle gap" [.gapHi] (twice 3 3 13 13 fun P c _ _ t => wv (beside 0 P c 13 t) 0 (row fun r => { r with bs := r.bs.set 1 true })),
 tr "one spend" "first read dropped" [.gapAt] (twice 3 3 21 21 fun P c _ _ t => wv (beside 0 P c 21 t) 0 (row fun r => { r with bs := [false, false, false, false, false] })),
 tr "one spend" "free tags" [.g0, .g1] (twice 3 3 4 4 fun _ _ _ _ t => wb t fun b => { b with pairs := [(1, 2)] }), tr "one spend" "pair swapped" [.g0, .g1] (twice 3 3 4 4 fun _ _ _ _ t => wb t fun b => { b with pairs := b.pairs.map Prod.swap }),
 tr "one spend" "tags of another index" [.i_an_e, .xe] (fun P c n => do let c ← c.to 9; let c ← c.add [one c (n 3) 9]; fin c (mk c 10 [⟨500, [.sp (n 3) 2], 0, 9⟩] { ed := fun _ w => { w with e := 0, hist := ((Hs P).build o [] []).getD [] } })),
 tr "one spend" "both seats" [.nodup, .p0, .p1] (fun _ c n => fin c (mk c 3 [⟨500, [.sp (n 3), .sp (n 3) 2], 0, 9⟩])), tr "one spend" "two bundles in a block" [.p0, .p1] (fun _ c n => do let _ ← c.add [one c (n 3), one c (n 3) 3 {} 11 |>.b |> fun _ => mk c 3 [⟨500, [.sp (n 3) 2], 0, 9⟩]]),
 tr "one spend" "one pad, two values" [.nodup, .p1] (fun _ c n => fin c (mk c 3 [⟨500, [.sp (n 3), .out 100 10], 0, 9⟩, ⟨500, [.out 100 1], 0, 9⟩])),
 tr "one spend" "rho not of gr" [.rho] (late c1 fun r _ _ w => { w with rho := r }), tr "one spend" "gr not the spend" [.clr] (late c1 fun r g _ w => { w with rho := r, gr := g }), tr "one spend" "left owed" [.newOk] (late c1 fun r _ _ w => noclr { w with rho := r }),
 tr "one spend" "first cell brings none" [.new1] (late c1 fun r _ _ w => noclr { w with rho := r, nw := false }), tr "one spend" "carried rho changed" [.keep] (late c2 fun r _ k w => if k = 1 then { w with rho := r } else w),
 tr "one spend" "owed rho dropped" [.newOk] (late c3 fun r _ k w => if k = 0 then { w with rho := r } else { w with nw := true }), tr "one spend" "owed not under A" [.i_L_owed] (late c3 fun r _ k w => if k = 0 then { w with rho := r } else { w with nw := true, prev := { w.prev with owed := false } }),
 tr "one spend" "rho not under A" [.i_L_rho] (late c3 fun r _ k w => if k = 0 then { w with rho := r } else { w with prev := { w.prev with rho := w.rho } }), tr "one spend" "gr not u" [.clrU] (late (fun _ => [⟨500, [.out 500 10], 0, 9⟩]) (fun r g _ w => { w with rho := r, gr := g }) { coin := 9, vbal := 0 - 20 }),
 tr "one spend" "pad without rho" [.i_pad_rho] (fun _ c n => do let c ← c.to 13; let t := mk c 13 [⟨500, [.sp (n 3), .out 100 100 0], 0, 9⟩] { cap := 0, fee := 0 }; if (t.b.pairs.getD 1 (0, 0)).2 == (n 0).psi then fin c t else throw "no twin"), tr "one spend" "input-free bundle" [.hasU] (fun _ c _ => fin c (mk c 3 [⟨500, [.out 500 0], 0, 9⟩] { cap := 0, fee := 0 })),
 tr "one spend" "twin cmF" [.i_cmF_A] (fun _ c n => do let t := one c (n 3); let c ← c.add [t]; let r := one c (n 4); if r.b.cmF == t.b.cmF then fin c r else throw "no twin"),
 tr "one spend" "block over the width" [.room, .count] (fun _ c n => fin c (mk c 3 (⟨500, [.sp (n 3), .out 500 0 30], 0, 9⟩ :: (List.range 7).map fun i => ⟨500, [.out 500 0 (2*i+10), .out 500 0 (2*i+11)], 0, 9⟩))),
 tr "authority" "no signature" [.sSig] (fun _ c n => fin c (vt c n)), tr "authority" "thief au in S" [.sOpen] (fun _ c n => fin c (ws (vt c n) fun s => { s with au := 500 })), tr "authority" "handles not under rk" [.i_rk_o] (fun _ c n => fin c (one c (n 0))),
 tr "authority" "handle not in pk" [.i_pk_o] (fun _ c n => fin c (one c (n 0) 3 { ed := fun _ => pos 0 fun p => { p with o := owOf A 500 0 } })), tr "authority" "victim beside thief" [.sOpen] (fun _ c n => fin c (mk c 3 [⟨500, [.sp (n 3), .sp (n 0)], 0, 9⟩])),
 tr "authority" "above the range" [.sHi] (fun _ c n => do let cs : List Ce := [⟨100, [.sp (n 0), .out 100 100 11], 0, 1⟩, ⟨100, [.sp (n 1)], 0, 1⟩]; let t := mk c 3 cs { chg := some 500 }; fin (← c.press cs t t 0 1).1 t),
 tr "authority" "below the range" [.sLo] (fun _ c n => do let cs : List Ce := [⟨100, [.sp (n 0), .out 500 100 11], 1, 2⟩, ⟨100, [.sp (n 1)], 1, 2⟩]; let t := mk c 3 cs; fin (← c.press cs t t 1 2).1 t),
 tr "authority" "range not signed" [.i_msg_rng] (fun _ c n => do let cs : List Ce := [⟨100, [.sp (n 0), .out 100 100 11], 0, 1⟩, ⟨100, [.sp (n 1)], 1, 2⟩]; let t := mk c 3 cs { chg := some 500 }; fin (← c.press cs t t 0 1).1 t),
 tr "authority" "overlapping ranges" [.i_al_rng] (fun P c n => do let c := c.as { P with maxN := 7 }; let t := mk c 3 (ov n); let (c, _) ← c.press (ov n) t t 0 2; fin (← c.press (ov n) t t 1 3).1 t),
 tr "device" "shown plan is not the wire" [.dCell] (fun _ c n => do let f (v : U) : List Ce := [⟨100, [.sp (n 0), .out 500 v], 0, 1⟩]; let t := mk c 3 (f 90); fin (← c.press (f 1) (mk c 3 (f 1)) t 0 1).1 t),
 tr "authority" "other outputs under A" [.cell] (fun P c n => let t := vt c n 1; let r := vt c n; fin (c.sign 100 t) { wv r 0 (fun w => { w with prev := (t.vs.head?.map (·.2.prev)).getD w.prev }) with ss := t.ss, b := { r.b with As := t.b.As, cmF := cmOf A (kw P 100 99) (t.b.As.headD 0) 9 } }),
 tr "authority" "payee not in a" [.i_a] (swap (fun _ c n => mk c 3 [⟨100, [.sp (n 0), .out 100 90], 0, 9⟩]) fun _ c n => vt c n), tr "authority" "change key not signed" [.i_f_k] (swap (fun _ c n => vt c n 1) fun _ c n => vt c n 1 { chg := some 500 }),
 tr "authority" "cap not signed" [.i_f_cap] (swap (fun _ c n => vt c n 1) fun _ c n => vt c n 1 { cap := 99, fee := 99 }), tr "authority" "fee over cap" [.fee] (swap (fun _ c n => vt c n 1) fun _ c n => vt c n 1 { fee := 99 }),
 tr "authority" "memo" [.i_m_memo] (swap (fun _ c n => vt c n) fun _ c n => vt c n 90 { memo := 1 }), tr "authority" "expiry" [.i_m_ctx] (swap (fun _ c n => vt c n 90 { till := 2 }) fun _ c n => vt c n), tr "authority" "vbal for change" [.i_m_vbal, .i_f_w] (swap (fun _ c n => vt c n 1) fun _ c n => vt c n 1 { vbal := 90 }),
 tr "authority" "other branch" [.branch] (fun _ c n => fin c (one c (n 3) 3 { branch := 2 })), tr "liveness" "past expiry" [.expiry] (fun _ c n => fin c (one c (n 3) 3 { till := 2 })),
 tr "liveness" "past the window" [.x1] (fun _ c n => do let c ← c.to 5; fin c (one c (n 3) 5 { ed := fun _ w => { w with x1 := 0 } })),
 tr "liveness" "window not signed" [.i_L_x] (swap (fun _ c n => vt c n 90 { ed := fun _ w => { w with x1 := 0 } }) fun _ c n => vt c n),
 tr "authority" "foreign g0 on an output" [.g0] (fun _ c n => fin c (wb (one c (n 3)) fun b => { b with pairs := b.pairs.modify 1 fun g => (((vt c n).b.pairs.headD g).1, g.2) })), tr "authority" "foreign g1 on an output" [.g1] (fun _ c n => fin c (wb (one c (n 3)) fun b => { b with pairs := b.pairs.modify 1 fun g => (g.1, ((vt c n).b.pairs.getD 1 g).2) })),
 tr "device" "condition not in the cell (idle)" [.dFor, .slot 5] (cnd c1 0 1 1 fun P _ p r => ⟨pkw P 500, p.psi A P r, 0, 99⟩), tr "device" "condition twice (idle)" [.dDup, .slot 5] (cnd c1 0 1 2 fun P _ p r => ⟨pkw P 500, p.psi A P r, 0, 10⟩),
 tr "device" "any condition" [.slot 5] (cnd c1 0 1 1 fun P _ p r => ⟨pkw P 500, p.psi A P r, 0, 10⟩),
 tr "device" "own spend shown as an output" [.i_a_kind] (fun _ c n => do let f (a : Ac) : List Ce := [⟨100, [a, .out 100 0 11], 0, 1⟩, ⟨500, [.out 500 90 13], 1, 2⟩]; let t := mk c 3 (f (.sp (n 0) 3)); fin (← c.press (f (.out 100 100 (n 0).rcm)) t t 0 1).1 t),
 tr "liveness" "credit of a foreign note" [.wPk] (fun P c n => acc c (nt P (n 3))), tr "liveness" "credit of no leaf" [.wLeaf] (fun P c n => acc c { nt P (n 0) with v := 5 }), tr "liveness" "credit of a spent note" [.wSpent] (fun P c n => do let t := vt c n; acc (← (c.sign 100 t).add [t]) (nt P (n 0))),
 tr "one spend" "two notes, one mk" [.i_mk_psi] (fun P c n => do let t := mk c 3 [⟨500, [.sp (n 3), .out 100 1 0], 0, 9⟩]; let c ← c.add [t]; if (vt c n).b.pairs.head? == (mk c 4 [⟨100, [.sp { n 0 with psi := u A P .i_psi (t.b.pairs.getD 1 (0, 0)).2, v := 1 }], 0, 9⟩]).b.pairs.head? then pure () else throw "no twin"),
 tr "one spend" "psi not the pad" [.i_psi] (fun P c n => do let c ← c.to 13; let t := mk c 13 [⟨500, [.sp (n 3), .out 100 100 0], 0, 9⟩] { cap := 0, fee := 0 }; if (t.b.pairs.getD 1 (0, 0)).1 == (n 0).cm P then fin c t else throw "no twin"),
 tr "authority" "member twice" [.slot 59] (quo 2 (·.rows o 3 2 [2])), tr "authority" "t read as 1" [.slot 57] (quo 2 fun p => { p with t := 1 }.rows o 3 2 [2]), tr "authority" "outside key" [.slot 58] (quo 2 fun p => (p.rows o 3 2 [1, 2]).modify 1 fun r => { r with ws := [700, 3] }),
 tr "authority" "t above the rows" [.slot 60] (quo 2 (·.rows o 1 2 [2])),
 tr "value" "fee paid by an unfunded deposit" [.lnFund] (fun _ c n => fin c (one c (n 3) 3 { vbal := 0 - 50, cap := 50, fee := 50 })), tr "value" "over the pool counter" [.lnPool, .path] (fun _ c n => fin c (one c { n 3 with v := 900 } 3 { vbal := 800 })),
 tr "one spend" "old index on a new anchor" [.i_an_e, .age] (fun P c n => do let c ← c.to 13; let c ← c.add [one c (n 3) 13]; fin c (wb (mk c 14 [⟨500, [.sp (n 3) 2], 0, 9⟩] { ed := fun _ w => { w with e := 0, hist := ((Hs P).build o [] []).getD [] } }) fun b => { b with x := 0 })),
 tr "device" "two flagged presses, one condition, hidden sink" [.dNet] (fun _ c n => do
   let cs : List Ce := [⟨100, [.sp (n 0), .out 100 0 11], 0, 1⟩, ⟨100, [.sp (n 1), .out 100 0 12], 1, 2⟩, ⟨500, [.out 300 100 13], 2, 3⟩]; let t := mk c 3 cs; let (c, _) ← c.press cs t t 0 1; fin (← c.press cs t t 1 2).1 t),
 tr "device" "coin leaves to unopened cells" [.dNet] (fun _ c _ => do let cs : List Ce := [⟨600, [.out 100 0 11, .out 100 0 12], 0, 1⟩, ⟨500, [.out 500 90 13], 1, 2⟩]; let t := mk c 3 cs { coin := 9, vbal := 0 - 100 }; fin (← c.press cs t t 0 1 100 (some 600)).1 t),
 tr "device" "foreign spend in a lane press" [.dTmp] (fun _ c n => do let cs : List Ce := [⟨500, [.sp (n 3), .out 500 150 12], 0, 1⟩]; let t := mk c 3 cs { coin := 9, vbal := 0 - 100, chg := some 100 }; fin (← c.press cs t t 0 1 100 (some 500)).1 t),
 tr "device" "virtual action unchecked" [.dVirt] (fun _ c n => do let cs : List Ce := [⟨100, [.sp (n 0), .lk 4 0], 0, 1⟩]; let t := mk c 3 cs; fin (← c.press cs t t 0 1).1 t),
 tr "value" "virtual action with value" [.vzero, .rng] (fun _ c n => fin c (mk c 3 [⟨500, [.sp (n 3), .lk 4 0], 0, 9⟩] { bal := true, ed := fun _ => pos 1 fun p => { p with v := 0 - 50 } })),
 tr "authority" "virtual action eats signed value" [.vzero, .i_f_w] (swap (fun _ c n => mk c 3 [⟨100, [.sp (n 0), .lk 4 0], 0, 9⟩]) fun _ c n => mk c 3 [⟨100, [.sp (n 0), .lk 4 0], 0, 9⟩] { bal := true, ed := fun _ => pos 1 fun p => { p with v := 50 } }),
 tr "one spend" "virtual spend clears an old rho" [.kind] (fun P c n => do
   let z := mk c 3 [⟨500, [.sp (n 3), .out 500 0 7], 0, 9⟩]; let c ← c.add [z]; let y : Nt := ⟨500, 0, 501, 7, (z.b.pairs.getD 1 (0, 0)).2, 0⟩; let f (c : Ch P) (k : U) := mk c c.n [⟨500, [.sp y, .out 500 0 8], 0, 9⟩] { cap := 0, fee := 0, ed := fun _ w => pos 0 (fun p => { p with vt := true, row := r0 (y.cm P) k }) { w with hist := ((Hs P).build o [] []).getD [] } }
   let c ← c.add [f c 0]; let c ← c.to 13; fin c (f c 3)),
 tr "one spend" "lock twice, old" [.cover] (fun _ c n => do let c ← c.add [mk c 3 [⟨500, [.sp (n 3), .lk 4 0], 0, 9⟩]]; let c ← c.to 13; fin c (mk c 13 [⟨500, [.sp (n 4), .lk 4 0], 0, 9⟩])),
 tr "one spend" "lock born in the future" [.slot 9] (fun _ c n => do let c ← c.add [mk c 3 [⟨500, [.sp (n 3), .lk 4 5], 0, 9⟩]]; let c ← c.to 13; fin c (mk c 13 [⟨500, [.sp (n 4), .lk 4 5], 0, 9⟩])),
 tr "one spend" "twin mint" [.lnOnce] (fun _ c _ => do let _ ← c.add [] [(5, 1, 9), (5, 1, 9)]), tr "value" "mint over range" [.mint] (fun _ c _ => do let _ ← c.add [] [(5, 1, M + 1)]),
 tr "one spend" "nine deposits over the room" [.room] (fun _ c _ => do let _ ← c.add ((List.range 9).map fun i => mk c 3 [⟨500, [.out 500 0 (70 + i)], 0, 9⟩] { coin := 20 + i, vbal := 0 - 9 })),
 tr "value" "value vanishes in a virtual action" [.vzero] (fun _ c n => fin c (mk c 3 [⟨500, [.sp (n 3), .lk 4 0], 0, 9⟩] { bal := true, ed := fun _ => pos 1 fun p => { p with v := 50 } })),
 tr "device" "lane signer shown a smaller deposit" [.i_m_vbal] (fun P c _ => do let cs : List Ce := [⟨600, [.out 100 10 11, .out 100 0 12], 0, 1⟩, ⟨500, [.out 500 80 13], 1, 2⟩]; let t := mk c 3 cs { coin := 9, vbal := 0 - 100 }; let s := wb t fun b => { b with vbal := 0 - 10 }; let _ ← c.press cs t s 0 1 100 (some 600); if s.b.m o P == t.b.m o P then fin c t else throw "other m"),
 tr "device" "shown change larger" [.i_f_w] (fun _ c n => do let cs : List Ce := [⟨500, [.out 500 90 11, .out 500 0 12], 0, 1⟩, ⟨100, [.sp (n 0)], 1, 2⟩]; let t := mk c 3 cs; fin (← c.press cs (wv t 1 fun w => { w with w := 100, prev := { w.prev with s := w.prev.s + 90 } }) t 1 2).1 t),
 tr "device" "unopened actions hidden (display only)" [.i_m_n] (fun _ c n => do let cs : List Ce := [⟨500, [.out 500 0 11, .out 500 0 12], 0, 1⟩, ⟨100, [.sp (n 0)], 1, 2⟩]; let t := mk c 3 cs; fin (← c.press cs t (wb t fun b => { b with n := 1 }) 1 2).1 t),
 tr "authority" "withdrawal redirected" [.i_m_lane] (swap (fun _ c n => vt c n 1 { vbal := 90, lane := 1 }) fun _ c n => vt c n 1 { vbal := 90, lane := 2 }),
 tr "one spend" "two = false only: one pad twice" [.nodup] (fun P c n => let c := c.as { P with own := false }; fin c (mk c 3 [⟨500, [.sp (n 3), .out 100 10 31], 0, 9⟩, ⟨500, [.out 100 1 31], 0, 9⟩])),
 -- The next attack applies only when two = true. For two = false it is skipped: its n/a (check on) and WINS (check off) are placeholders, which main counts as expected.
 tr "one spend" "two = true only: index below the birth" [.i_an_e] (fun P c n => if !P.own then (if P.off .i_an_e then pure () else throw "n/a") else do
   let c ← c.to 8; let z := one c (n 3) 8; let c ← c.add [z]; let y : Nt := ⟨500, 0, 501, 0, (z.b.pairs.getD 1 (0, 0)).2, 10⟩
   let c ← c.add [wb (mk c 9 [⟨500, [.sp y], 0, 9⟩] { ed := fun _ w => { w with e := 1 } }) fun b => { b with x := 1 }]; let c ← c.to 21; fin c (mk c 21 [⟨500, [.sp y 2], 0, 9⟩])),
 tr "authority" "every cell inherits round the ring" [.sLo] (ordW (fun n => [⟨100, [.sp (n 0)], 0, 1⟩]) none [false]), tr "authority" "either order: inherits past hi" [.sHi] (ordW (fun n => [⟨100, [.sp (n 0), .out 100 100 11], 0, 1⟩, ⟨100, [.sp (n 1)], 0, 1⟩]) (some (0, 1)) [true, false]),
 tr "authority" "either order: inherits from the thief" [.slot 40] (ordW (fun n => [⟨500, [.sp (n 3), .out 500 0 11], 0, 2⟩, ⟨100, [.sp (n 1)], 0, 2⟩]) none [true, false]), tr "authority" "either order: thief's key" [.sOpen] (ordW (fun n => [⟨100, [.sp (n 0)], 0, 1⟩]) none [true] (some 500)),
 tr "device" "either order: empty request signs cell lo" [.dSome] (ordW (fun n => [⟨100, [.sp (n 0)], 0, 1⟩]) (some (0, 0)) [true]), tr "authority" "either order: range not in al" [.i_al_rng] (ordW (fun n => [⟨100, [.sp (n 0), .out 100 100 11], 0, 1⟩, ⟨100, [.sp (n 1)], 0, 2⟩]) (some (0, 1)) [true, false]),
 tr "device" "t above the rows enrolled (funds stuck)" [.slot 65] (fun P _ _ => yes (enr P (ros 3 [1, 2, 3]))), tr "device" "thief's key twice" [.slot 66] (fun P _ _ => yes (let R := ros 2 [1, 9, 9]; enr P { R with cs := R.cs.set ((mine R + 1) % 3) 66 })),
 tr "device" "own token key swapped" [.slot 68] (fun P _ _ => yes (enr P { R0 with ks := R0.ks.modify (mine R0) fun k => (k.1, 66) })), tr "device" "own share swapped" [.slot 68] (fun P _ _ => yes (enr P { R0 with cs := R0.cs.set (mine R0) 66 })),
 tr "device" "address under a forged share" [.slot 69] (fun P _ _ => yes (showAddr o P 2 1 (cd { R0 with cs := R0.cs.set ((mine R0 + 1) % 3) 66 }) en0 0).isSome), tr "device" "address of a host-made 1 of 2" [.slot 69] (fun P _ _ => yes (showAddr o P 2 1 (cd (ros 1 [1, 9])) en0 0).isSome),
 tr "device" "lane value kept in a shared account" [.slot 70] (fun P _ _ => yes (keptIn P { cd R0 with label := 0 } 0)), tr "device" "lane value kept in a far account" [.slot 70] (fun P _ _ => yes (keptIn P (c1s 99) 0)),
 tr "device" "account past any gap limit" [.slot 67] (fun P _ _ => yes (enrol1 o P KL 2 1 (2^40)).isSome), tr "device" "banner edited (kind, label, t, n, vr)" [.slot 69] (fun P _ _ => let c := cd R0; yes ([{ c with single := true }, { c with label := 8 }, { c with t := 1 }, { c with n := 2 }, { c with vr := 1 }, { c with lz := 1 }].any (·.ok o P 2 1 en0))),
 tr "device" "lane text swapped" [.slot 68] (fun P _ _ => yes (enr P { R0 with lz := 5 })),
 tr "one spend" "lane: mint key swapped" [.slot 3] (lb [(40, dg s7, 7, 0)] [s7] [] ((ow 40 s7).map fun m => (m.1, 500, m.2.2))), tr "one spend" "lane: mint left out" [.slot 3] (lb [(40, dg s7, 7, 0)] [s7] [] []), tr "one spend" "lane: mint named by no section" [.slot 3] (lb [] [] [] [(5, 500, 9)]),
 tr "authority" "lane: another section under the digest" [.slot 2] (let x : Sc := (50, [7], 50, []); lb [(40, dg s7, 7, 0)] [x] [] []), tr "one spend" "lane: id is no input" [.slot 2] (lb [(41, 0, 6, 0)] [none] [] []), tr "device" "lane: id 0 over a lane input" [.slot 2] (lb [(40, dg s7, 0, 0)] [s7] [] (ow 40 s7)),
 tr "authority" "lane: section moved to another txid" [.slot 6] (lb [(41, dg s7, 7, 0)] [s7] [] (ow 41 s7)), tr "authority" "lane: section cut loose" [.slot 6] (lb [] [] [s7] (ow (dg s7) s7)), tr "one spend" "lane: input again" [.lnOnce] (let x : Sc := (50, [6], 50, []); lb [] [] [x] []),
 tr "value" "lane: deposit and mint on one coin" [.lnFund] (lb [(40, dg s7, 7, -50)] [s7] [] (ow 40 s7)), tr "value" "lane: deposit with no section" [.slot 2] (lb [(41, 0, 0, -50)] [none] [] []), tr "value" "lane: over the counter" [.lnPool] (let x : Sc := (0, [], 101, []); lb [(41, dg x, 0, 101)] [x] [] []),
 tr "device" "one flagged press on the last cell, net to unopened cells" [.dNet] (fun _ c n => do let cs : List Ce := [⟨500, [.out 500 90 11, .out 500 0 12], 0, 1⟩, ⟨100, [.sp (n 0)], 1, 2⟩]; let t := mk c 3 cs; fin (← c.press cs t t 1 2).1 t),
 tr "device" "a paid output has no screen line" [.slot 71] (fun P _ _ => let c := c1s 0; let Q := { P with off := fun y => y == .dCell || P.off y }; yes (press o Q 2 1 (fun _ _ _ => some []) c (c.tag o 2 1) none ⟨⟨1, [0], 0, 1, 0, 0, 0, []⟩, 0, [⟨[⟨false, ⟨5, 0, 0, 9⟩, 0, none⟩], [0, 0], 0, 0, 0, 0, false, none⟩], [], none⟩).isSome),
 tr "device" "roster of one" [.slot 65] (fun P _ _ => yes (enr P (ros 1 [1]))),
 tr "value" "lane: coinbase over the issuance" [.slot 7] (let x : Sc := (900, [], 0, [(500, 900)]); lb [] [] [x] (ow (dg x) x)),
 tr "device" "lane: input 0 first gives id 0 over a real input" [.slot 2] (let x : Sc := (50, [0, 7], 0, []); lb [(40, dg x, 0, -50)] [x] [] []),
 tr "authority" "lane: vbal > 0 with no section goes to the miner, past the cap" [.slot 2] (lb [(41, 0, 0, 90)] [none] [] []),
 tr "value" "lane: vin overstated" [.slot 7] (let x : Sc := (55, [8], 55, []); lb [] [] [x] []),
 tr "device" "withdrawal shown to another payee" [.slot 73] (pn (dg (0, [], 89, [])) 0 90 sx), tr "device" "withdrawal with no section shown" [.slot 73] (pn (dg sx) 0 90 none), tr "device" "id not the section's" [.slot 73] (pn (dg sx) 7 90 sx),
 tr "one spend" "lane: false state digest for joiners" [.slot 4] (fun P _ _ => yes (((lane1 o P ⟨Sc, dg, (·.2.1), (·.1), (·.2.2.1), fun m _ => ow m, fun _ => ([], [])⟩ (fun _ _ => true) id id fun _ => 0).sealed P (·, 5) fun s => s.2.2.toNat).block ([], [], 100) 3 [] [] []).toBool),
 tr "device" "shared account presses part of a bundle" [.slot 75] (pn (dg sx) 0 90 sx (cd R0) 3), tr "device" "lane text the device cannot open" [.slot 74] (fun P _ _ => yes (enrolN o P 2 1 KL 2 (fun _ _ => false) R0).isSome),
 tr "device" "section shown on a bundle that has none (digest 0)" [.slot 76] (pn 0 0 90 sx (c1s 0) 1 fun _ => 0),
 tr "one spend" "coin twice" [.lnOnce] (fun _ c _ => fin c (mk c 3 [⟨500, [.out 500 10 40], 0, 9⟩] { vbal := 0 - 20, coin := 7 })), tr "value" "deposit with no coin" [.lnFund] (fun _ c n => fin c (one c (n 3) 3 { vbal := 0 - 50 }))]
def fails (x : Except String Unit) : Except String Unit := if x.toBool then throw "passes" else pure ()
/-- attacks that win by design -/
def named : List (String × String × List Ck × At) := [
 tr "liveness" "past prover revives a press 5 epochs later (no window, expiry 0)" [] (fun _ c n => do let c := c.sign 100 (vt c n); let c ← c.to 24; fin c (one c (n 0) 24 {} 90 100)),
 tr "liveness" "retry on other inputs, both mined" [] (fun _ c n => do let a := vt c n; let b := one c (n 1) 3 {} 90 100; let c := (c.sign 100 a).sign 100 b; fin (← c.add [b]) a),
 tr "authority" "prover takes the cap" [] (swap (fun _ c n => vt c n 1 { cap := 50 }) fun _ c n => vt c n 1 { cap := 50, fee := 50 }),
 tr "authority" "holder of a lock key voids a pending bundle" [] (fun _ c n => do let t := mk c 3 [⟨100, [.sp (n 0), .lk 4 0], 0, 9⟩]; let c ← (c.sign 100 t).add [mk c 3 [⟨500, [.sp (n 3), .lk 4 0], 0, 9⟩]]; fails (fin c t)),
 tr "device" "a dropped roster's tag never dies (banner differs in avk only)" [] (fun P _ _ => yes ((enr P (ros 2 [1, 2, 4])) && (showAddr o P 2 1 (cd R0) en0 0).isSome)),
 tr "authority" "one press on two forks" [] (fun _ c n => do let c := c.sign 100 (vt c n); let (d, _) ← fork c; fin c (vt c n); fin d (vt d n)),
 tr "liveness" "two notes past the pooled capacity (K = 8)" [] (fun _ c n => do let c ← c.to 50; fails (fin c (mk c 50 [⟨500, [.sp (n 3), .sp (n 4)], 0, 9⟩]))),
 tr "liveness" "reorg to another fee voids the child's press" [] (fun _ c n => do
   let a := one c (n 3); let y : Nt := ⟨500, 0, 501, 99, a.b.As.headD 0, 89⟩; let d ← c.add [a]; fin d (one d y 4); let e ← c.add [one c (n 3) 3 { fee := 2 }]; fails (fin e (one e y 4))),
 tr "liveness" "anchor at the tip dies in a one-block reorg" [] (fun _ c n => do let (d, _) ← fork c; fails (fin d (one c (n 3)))),
 tr "liveness" "fee-0 fill by zero outputs" [] (fun _ c n => fin c (one c (n 3) 3 { fee := 0 } 0)),
 tr "device" "device signs change to a foreign key (shown, not refused)" [] (fun _ c n => do let cs : List Ce := [⟨100, [.sp (n 0), .out 500 1], 0, 1⟩]; let t := mk c 3 cs { chg := some 500 }; fin (← c.press cs t t 0 1 500).1 t)]
def go (two : Bool) (off : List Ck) (f : At) : String := let P := par two off
  match (do let (c, n) ← world P; f P c (n.getD · default) : Except String Unit) with | .ok _ => "WINS" | .error e => (e.replace "LedgerRules.ChainCircuits.Ck." "").replace "some " ""
def eqS (a b : St Nat (Win Nat)) : Bool := a.n == b.n && a.fr == b.fr && a.spf == b.spf && a.ancs == b.ancs && a.hs.s0 == b.hs.s0 && a.hs.s1 == b.hs.s1 && a.hs.s2 == b.hs.s2 && a.hs.shut == b.hs.shut && a.hs.cur == b.hs.cur
/-- a busy chain at every L: deposits on every live anchor; undo of every suffix; every note spendable at every live anchor; lifts -/
def busy (two : Bool) (L : Nat) : Except String String := do
  let P := if two then { par two [] with L } else { par two [] with lag := min L 2 }; let (c0, n) ← world P; let mut c := c0; let mut u := 0; let mut k := 0; let mut dead := 0
  for t in [3:30] do
    let live := (List.range (t + 1)).filter fun h => 2 ≤ h ∧ t ≤ P.exp two (P.x h)
    for h in live do
      k := k + 1; let x := one c (n.getD 3 default) h; if !(fin c x).toBool then dead := dead + 1
      if h < t then if (lift c t h x).h != t || !(fin c (lift c t h x)).toBool then dead := dead + 1
    c ← c.add ([live.headD t, t].eraseDups.map fun h => mk c h [⟨500, [.out 500 5 (100 * t + h)], 0, 9⟩] { vbal := 0 - 9, coin := 100 * t + h })
  let mut s := c.sts.headD (genesis o P (Hs P))
  for p in c.sts.tail do
    s := undo (Hs P) s (mark P (Hs P) p); if !eqS s p then u := u + 1
  pure s!"two {two} L {L}: versions {k}, refused {dead}, undo mismatches {u}"
/-- every setting of the rho machine, c <= 3 -/
def rhos (two : Bool) : Except String String := do
  let P := { par two [] with maxN := 6, MAX := 1000 }; let (c, n) ← world P; let n := (n.getD · default); let c ← c.add [one c (n 3)]
  let gs := [(n 3).cm P, (n 4).cm P, o.H DomainTagNumber.u [9], 0]; let mut k := 0; let mut ok := 0; let mut w := 0
  for m in [1:4] do for ks in [0:m+1] do for coin in [0, 9] do for e in [0:32^m] do
    let d (j : Nat) := e / 32^j % 32; k := k + 1
    let t := mk c 4 ((List.range m).map fun j => ⟨500, [if j = ks then .sp (n 4) else .out 500 0 (50 + j), .out 500 0 (60 + j)], 0, 9⟩) { cap := 0, fee := 0, coin, ed := fun j x => pos 0 (fun p => { p with r := p.sp && d j / 4 % 2 == 1 }) { x with rho := o.H DomainTagNumber.r [9, gs.getD (d j % 4) 0], gr := gs.getD (d j % 4) 0, nw := d j / 8 % 2 == 1, cu := d j / 16 == 1 } }
    if (List.range m).all fun j => (t.vs[j]?).any fun y => P.ok (V A P (Hs P) (t.b.vpub o P t.anc j) y.2) then
      ok := ok + 1; if (List.range m).any fun j => d j % 4 == 0 || d j % 4 == 3 || (d j % 4 == 1 && ks == m) || (d j % 4 == 2 && coin == 0) then w := w + 1
  pure s!"rho settings {k}, accepted {ok}, unsourced {w}"
/-- a branch at height t turns P into f P. Spent note 3 (block 3, 8 or 9) must stay dead, note 4 must stay alive, at every later anchor. -/
def up (two : Bool) (nm : String) (f : Par → Par) : String := Id.run do
  let P := par two []; let Q := f P; let mut w := 0; let mut d := 0; let mut k := 0
  for t0 in [3, 8, 9] do for t in [10:15] do for h in [t:30] do
    let r : Except String (Bool × Bool) := do
      let (c, n) ← world P; let n := (n.getD · default); let c ← c.to t0; let c ← c.add [one c (n 3) t0]; let c ← c.to t
      let fs := (List.range 9).map (setOf P two (c.blks.map (Blk.view o P ·)))
      let e : Ch Q := ⟨c.sts, c.blks, c.sigs, c.ln, c.ar⟩; let e ← e.to h; let q : Opt := { branch := Q.branch }
      let x := Q.x h; let gs := (List.range 9).map fun j => fs.take j
      let tryAll (y : Nt) := (gs.map fun g => mk e h [⟨500, [.sp y 2], 0, 9⟩] { q with ed := fun _ v => { v with hist := (((reads Q.own 0 x).filterMap (gapRead o Q Q.own g (g.map (fileRoot o Q)) 0 ((v.pos.map (·.mkk A Q)).headD 0) 0)) ++ (((Hs Q).build o [] []).getD [])).take 8 } }).any fun t => (fin e t).toBool
      pure (tryAll (n 3), tryAll (n 4) || (fin e (mk e h [⟨500, [.sp (n 4)], 0, 9⟩] q)).toBool)
    let y := r.toOption.getD (false, false); k := k + 1; w := w + y.1.toNat; d := d + (!y.2).toNat
  s!"branch {nm}, two {two}: cases {k}, respends {w}, stuck {d}"
/-- a note born in block b (every b), spent twice on every pair of anchors, at a lag -/
def lagged (two : Bool) (lag : Nat) : String := Id.run do
  let P := { par two [] with lag }; let mut k := 0; let mut w := 0; let mut d := 0
  for b in [3:12] do for t1 in [b+1:b+8] do for h1 in [b+1:t1+1] do
    let r : Except String (Nat × Nat) := do
      let (c, n) ← world P; let c ← c.to b; let z := one c (n.getD 3 default) b; let c ← c.add [z]; let y : Nt := ⟨500, 0, 501, 0, (z.b.pairs.getD 1 (0, 0)).2, 10⟩
      let c ← c.to t1; let mut c ← c.add [mk c h1 [⟨500, [.sp y], 0, 9⟩]]; let mut k := 0; let mut w := 0
      for t2 in [t1+1:t1+16] do
        for h2 in [max (b+1) (t2-8):t2+1] do k := k + 1; if (fin c (mk c h2 [⟨500, [.sp y 2], 0, 9⟩])).toBool then w := w + 1
        c ← c.add []
      pure (k, w)
    match r with | .ok y => k := k + y.1; w := w + y.2 | _ => if t1 ≤ P.exp two (P.x h1) then d := d + 1
  s!"two {two} lag {lag}: schedules {k}, respends {w}, live versions refused {d}"
-- no argument: the traces; all: also respend schedules; busy, up, lag, rho: sweeps (the rows for fixed parameters and for two = true at lag 1 are controls)
def main (a : List String) : IO Unit := do
  if a == ["busy"] then
    for two in [true, false] do for L in [0:4] do IO.println (toString (busy two L))
    return
  if a == ["up"] then
    for two in [true, false] do for (n, f) in ([("id", fun P => { P with branch := 2 }), ("C 3", fun P => { P with branch := 2, C := 3 }), ("C 4", fun P => { P with branch := 2, C := 4 }), ("room, maxN", fun P => { P with room := 9, maxN := 3 }), ("Virt off", fun P => { P with vt := { lock with on := false } }), ("lag 0 to 2 at any height", fun P => if P.own then P else { P with lag := 2 }), ("fixed parameter: window rule", fun P => { P with own := !P.own }), ("fixed parameter: L 3", fun P => { P with L := 3 }), ("fixed parameter: L 0", fun P => { P with L := 0 })] : List (String × (Par → Par))) do IO.println (up two n f)
    return
  if a == ["lag"] then
    for (t, l) in [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1)] do IO.println (lagged t l)
    return
  if a == ["rho"] then IO.println (toString (rhos (a.length == 1))); return
  let mut bad := 0
  for (i, nm, off, f) in traces do
    let r := [go true [] f, go true off f, go false [] f, go false off f]; let u := r[0]! == "WINS" || r[2]! == "WINS" || r[1]! != "WINS" || r[3]! != "WINS"
    if u then bad := bad + 1
    IO.println s!"{i} | {nm} | two = true {r[0]!} | two = false {r[2]!} | off {(toString (repr off)).replace "LedgerRules.ChainCircuits.Ck." ""}: {r[1]!}, {r[3]!}{if u then " UNEXPECTED" else ""}"
  IO.println s!"{traces.length} traces, {bad} unexpected"
  for (i, nm, _, f) in named do IO.println s!"named {i} | {nm} | {go true [] f} | {go false [] f}"
  IO.println s!"control: own single {keptIn P0 (c1s 0) 0}, true section {go false [] (pn (dg sx) 0 90 sx)}"
  IO.println s!"two members, two lane texts, one avk: {let S := { R0 with lz := 5 }; let cs := R0.cs.set (mine R0) (myShare o 1 S); if enr P0 { S with cs } && (enrol o P0 KL 2 2 2 { R0 with cs }).any (·.1.avk o 2 2 == (cd { S with cs }).avk o 2 1) then "WINS LOOK" else "refused"}"
  if a == ["all"] then for two in [true, false] do
    let mut k := 0; let mut w := 0; let mut l := 0
    for t1 in [3:13] do for h1 in [2:t1+1] do
      let ok := go two [] (fun _ c n => do let c ← c.to t1; fin c (one c (n 3) h1)) == "WINS"
      if ok != decide (t1 ≤ (par two []).exp two ((h1 - 1) / 4)) then l := l + 1
      if ok then for t2 in [t1+1:24] do for h2 in [t2-9:t2+1] do
        k := k + 1; if go two [] (twice t1 h1 t2 h2) == "WINS" then w := w + 1
    IO.println s!"two {two}: schedules {k}, respends {w}, life mismatches {l}"
