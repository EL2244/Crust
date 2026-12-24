import LedgerRules.RelayHost
import ByteInstance.SectionFee
import HostLayer.BlockBodyReading
import ByteInstance.HistoryRows
import ByteInstance.MlKem1024Words
import LedgerRules.CoreGame
import LedgerRules.WireForms
import LedgerRules.CircuitMaps
import LedgerRules.GiftMemo
import LedgerRules.SinglePayoutLaw
import LedgerRules.WireOrder
import LedgerRules.SpreadHostsDevices
import LedgerRules.LanePort
import LedgerRules.LightHost
import LedgerRules.BranchRow
import LedgerRules.StampNode
import LedgerRules.EffectingWord
import LedgerRules.HostPolicy
import LedgerRules.AuthorityQuorumRows
import Standards.Fips202.Fast
/-! The games' core (Core) on bytes. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits
/-- paths in transport: zero siblings take one byte -/
instance : Cod (Bool × W) := ⟨fun x b => if x.2 = .z then b.push (2 + x.1.toUInt8) else putW x.2 (b.push x.1.toUInt8),
  do let t ← byte; if t > 3 then failure else if t > 1 then pure (t == 3, .z) else do let w ← getW; if w = .z then failure else pure (t == 1, w)⟩
instance : Cod (Row W U Bool) := ⟨fun r => put (r.ws.map (false, ·), r.ns, r.bs, r.path),
  do let (w, n, b, p) : List (Bool × W) × _ ← Cod.get; pure ⟨w.map (·.2), n, b, p⟩⟩
cod Link W U Bool
cod Pos W U Bool
cod VPub W U Bool
cod VWit W U Bool
cod SPub W U
cod SWit W U Bool
cod LWit W U Bool
cod Hd W
cod Body W
cod Fact W
cod Wit W
cod Note W
cod PK W
cod Act W
cod Cell W
cod Cond W
cod SReq W
cod Draft W
cod Plan W
def _root_.LedgerRules.ChainCircuits.LeafIn.strip {W N B} (i : LeafIn W N B) : LeafIn W N B := { i with w := { i.w with hist := [] }, auth := [] }
structure Dial where (P : Par) (H : HistN) (o : Ops W) (lim : Lim) (builtLane : Option FixedLane.S) (st : Option (Tab W)) (up : Option (Nat × (Par × HistN) × Par × HistN) := none) (eo : Bool := false) (he : Bool := false) (ccs : List U := []) (sp : Nat := 0)      -- ccs: branches whose bodies carry cc
def Dial.cc (d : Dial) (b : U) : Bool := d.ccs.contains b
/-- One row of the schedule (Par.re, Hist.re): free dials and the slot's evidence move, state and fixed dials stay. -/
@[reducible] def Dial.sel (d : Dial) (c : Bool) : Dial := let g := (d.up.map fun u => if c then u.2.2 else u.2.1).getD (d.P, d.H); let G := g.2.hs
  { d with P := { g.1 with lgE := d.P.lgE, L := d.P.L, lag := d.P.lag, dI := d.P.dI, dH := d.P.dH, MAX := d.P.MAX, pid := d.P.pid, off := d.P.off }
           H := { d.H with hs := { d.H.hs with shape := G.shape, chk := G.chk, build := G.build, cap := G.cap, start := G.start }
                           room := g.2.room, cut := g.2.cut, asm := g.2.asm } }
/-- the second row, told by height, by branch, by the shape of a witness -/
def Dial.hi (d : Dial) (n : Nat) : Bool := d.up.any (·.1 ≤ n)
def Dial.nb (d : Dial) (b : U) : Bool := d.up.any (·.2.2.1.branch == b)
def Dial.nk (d : Dial) (k : Pack W) : Bool := k.head?.any (d.nb ·.1.branch)
def Dial.nw (d : Dial) : Wit W → Bool
  | .v _ w => d.up.any (fun u => u.2.2.1.C == w.pos.length && u.2.2.2.hs.shape.length == w.hist.length)
  | .s w => d.up.any (·.2.2.1.C == w.blinds.length) | _ => false
/-- view root of a party -/
def vrM (o : Ops W) (sd : W) : W := key o sd 4 0
abbrev Dial.hs (d : Dial) := d.H.hsM d.P
abbrev A (d : Dial) := Arch W (d.hs.S W)
def unm (b : Blk W) : Blk W × List Mint := match b.getLast? with
  | some k => if k.any (·.1.n == 0) then (b.dropLast, k.map fun y => (y.1.coin / 2, y.2.2, 0 - y.1.vbal)) else (b, []) | none => (b, [])
def mintBody (o : Ops W) (j : Nat) (m : Mint) : Body W :=
  { n := 0, As := [], vbal := 0 - m.2.2, branch := 0, till := 0, coin := 2 * m.1, lane := .z, memo := [.ofNat j, m.2.1], x := 0, fee := 0, pairs := [], cmF := mintCm o m }
def addM (o : Ops W) (b : Blk W) (ms : List Mint) (lb : ByteArray) : Blk W := if ms.isEmpty then b else b ++ [(ms.zip (FixedLane.ds lb ++ ms.map fun _ => 0)).map fun (m, j) => (mintBody o j m, 0, m.2.1)]
def mintRow (b : Body W) : Nat × Nat × W × U := ((b.memo.headD .z).toNat, b.coin / 2, b.memo.getLastD .z, 0 - b.vbal)
def archM (d : Dial) (ch : List (Blk W)) : A d :=      -- the archive of a chain, as archS, on bytes
  ch.foldr (fun b a => a.push d.o (d.sel (d.hi a.st.n)).P d.hs (unm b).1 ((unm b).2.map (mintCm d.o))) (Arch.init d.o d.P d.hs)
/-- the lane section of a bundle: one coin in, or one payment out to a sink -/
def secOf (k : Nat × Int) : Option (U × List Nat × List (W × U) × List (W × U)) :=
  if k.1 != 0 then some (.ofNat (coinVal k.1), [k.1], [], []) else if k.2 == 0 then none else some (0, [], [(.z, ofInt k.2)], [])
def laneDig (d : Dial) (k : Nat × Int) : W := ((secOf k).map (readsGap d.o).dig).getD .z
def unF (q : SReq W) : FReq W := let f (i : Nat) := q.conds.filter (·.j == 2 ^ 40 + i)
  ⟨{ q with conds := q.conds.filter (·.j < 2 ^ 40) }, (f 0).map fun c => (c.th, c.as.map fun y => (y.a, y.b, y.c)),
   (f 1).head?.map fun c => (c.lk, c.as, c.nt.pk, c.nt.rcm, c.nt.v, .ofNat c.i), !(f 2).isEmpty⟩
def sprOf (k : W) : Option (List Nat) := Prims.sprOf k
def sfn (s : List Nat) (i : Nat) : Nat := s.getD i (s.getLastD 0)
def wideK (d : Dial) (k : W) (p : Plan W) : Plan W := match d.sp != 0 && p.q.tau.isNone, sprOf k with
  | true, some s => { p.spread d.o d.P d.sp (tight d.sp (sfn s)) with dr.hd.As := p.q.cells.map (·.z) } | _, _ => p
def bare (p : Plan W) : Plan W := { p with q.cells := (p.q.cells.zip p.dr.hd.As).map fun y => { y.1 with z := y.2 } }
def coreA0 (d : Dial) (ar : List (Blk W) → A d) : Core W := let c := coreS d.o d.P d.hs low ar
  { c with
    apply := fun s b => let u := unm b; (apply d.o d.P d.hs s u.1 (u.2.map (mintCm d.o))).toOption.map (·, u.1.flatMap (Pack.facts d.o d.P), [])
    moves := fun b l (t : Body W) => if t.n == 0 then ⟨[], [(t.cmF, (0 - t.vbal).toNat)], []⟩ else c.moves b l t      -- a mint is a funded output
    docBlk := fun b => let u := unm b; .cons (c.docBlk u.1) (.list (u.2.map fun m => .cons (.n m.2.2.toNat) (.ws [.ofNat m.1, m.2.1])))
    pak := fun sd => pakV d.o (box.au d.o sd) (vrM d.o sd), sign := fun sd q => signF d.o d.P box (fun _ q => d.P.vt.on || q.plain) sd (unF q)
    part := fun ks k ch q co => (c.part ks k ch { q with memo := [] } co).map fun x => (Plan.withMemo x.1 q.memo (if d.builtLane.isNone then laneDig d (q.ext.coin, q.pub) else ((FixedLane.get (FixedLane.planKey (co 0) q.chg q.ext.coin q.pub ch.length)).map (·.head FixedLane.cz |>.1)).getD .z), x.2)
    join := fun (p : Plan W) l ord => if l.isEmpty then ({ p.dr with hd.memo := p.q.hd.memo, hd.lane := p.q.hd.lane }.close d.o d.P box low ord).map (fun x => wideK d p.dr.chg (Plan.shut d.o x)) else none }
/-- blocks and new plans follow the height, signed objects their branch -/
def coreA (d : Dial) (ar : List (Blk W) → A d) : Core W := let a := coreA0 (d.sel false) ar; let b := coreA0 (d.sel true) ar
  { coreA0 d ar with
    maxEpoch := b.maxEpoch
    apply := fun s => cond (d.hi s.n) b.apply a.apply s
    R := fun f w => cond (d.nw w) b.R a.R f w
    moves := fun (k : Blk W) => cond (d.nk k.flatten) b.moves a.moves k
    sign := fun sd q => cond (d.nb q.hd.branch) b.sign a.sign sd q
    part := fun ks k ch => cond (d.hi ch.length) b.part a.part ks k ch
    join := fun p => cond (d.nb p.q.hd.branch) b.join a.join p
    prove := fun ks k ch p => cond (d.nb p.q.hd.branch) b.prove a.prove ks k ch p
    job := fun ks ch p => cond (d.nb p.q.hd.branch) b.job a.job ks ch p
    claims := fun k => cond (d.nk k) b.claims a.claims k
    agg := fun ch op (ks : List (Pack W)) => cond (d.nk ks.flatten) b.agg a.agg ch op ks }
def coreK (d : Dial) : Core W := coreA d (archM d)
def ckName (c : Ck) : String := ((toString (repr c)).splitOn ".").getLast!.replace " " ""
/-- circuit input: six words an index -/
def vecK (x : Vec W U Bool) : ByteArray := let w := x.ws.toArray; let n := x.ns.toArray; let b := x.bs.toArray
  (max w.size (max n.size b.size)).fold (fun i _ o => put64 (b.getD i false).toUInt64 (put64 (n.getD i 0) (putW (w.getD i .z) o))) .empty
/-- rows and signatures of cell k: a list a cell (wide), or the fixed rows, whose head takes idle words under sp -/
def rowsK (d : Dial) (b : ByteArray) (k : Nat) : List (Row W U Bool) × List ByteArray := match d.sp, (dec b : Option (List (Row W U Bool))) with
  | 0, l => (l.getD [], [])
  | _, some l => (l.modifyHead fun h => { h with ws := h.ws ++ .replicate (3 + d.P.C) .z, ns := h.ns ++ [0, 0] }, [])
  | _, none => (((dec b : Option (List (Row W U Bool) × List (List (Row W U Bool) × ByteArray))).bind (·.2[k]?)).map fun y => (y.1, [y.2])).getD ([], [])
def cellsK (rows : Nat → List (Row W U Bool)) : List (Fact W × Wit W) → List (VIn W U Bool × SIn W U Bool)
  | (.v x, .v [] w) :: (.s y, .s s) :: r => ((x, w), y, { s with auth := rows y.k.toNat }) :: cellsK rows r
  | _ => []
def leavesK (d : Dial) (t : List (Fact W × Wit W)) (rows : ByteArray) : List (List (W × List ByteArray)) :=
  let cs := cellsK (rowsK d rows · |>.1) t; let A := val d.o
  if d.lim.two then [cs.map fun c => (itemV A c.1.1, match d.H.cut with
      | none => [vecK (Tr.vin.flat c.1)]
      | some (k, dp) => let rs := (c.1.2.hist.drop k).filter (·.bs.headD false)
        [vecK (Tr.vin.flat (c.1.1, { c.1.2 with hist := c.1.2.hist.take k })), rs.foldl (fun b r => b ++ vecK (Tr.row.flat r)) .empty, enc (rs.length.toUInt64, dp.toUInt64)]), cs.map fun c => (itemS A c.2.1, vecK (Tr.sin.flat c.2) :: (rowsK d rows c.2.1.k.toNat).2)]
  else [cs.map fun ((x, w), y, s) => let i := LeafIn.ofWits x y.k y.m w s
    (item A x y.k y.m, [i.flat, i.strip.flat, Tr.row.list.flat w.hist, Tr.row.list.flat s.auth].map vecK)]
/-- the authority word is s = SHA3-256(tag 204 | chain id | c_0 | txid), c_0 the chaining value after tag 202, (A, 0), (j, A') -/
def stepE (c a b : W) : W := ByteBridge.cmp 0 (ByteBridge.lf 64 0) c a b
def c0E (d : Dial) (y : SPub W U) : W := let t := tagBlock 1 (d.P.chid 1) 0 202
  stepE (stepE (ByteBridge.cmp 0 (ByteBridge.lf 64 1) ByteBridge.IV (t.headD .z) (t.getD 1 .z)) y.A .z) ⟨y.k, 0, 0, 0⟩ y.Ap
open Standards in
/-- SHA3-256 of FIPS 202 on the bytes of words -/
def sha3W (l : List W) : W :=
  .ofNat (natOfBitsLsb (Fips202.SHA3_256 (bitsOfBytesLsb ((l.flatMap W4.bytes).map (·.toBitVec)))))
def sE (d : Dial) (y : SPub W U) : W := if d.he then itemS (val d.o) y else sha3W (tagBlock 1 (d.P.chid 1) 0 204 ++ [c0E d y, y.m])
def evB (l : List (Pack W × W)) : List (Pack W × Bytes) := l.map fun x => (x.1, (enc x.2).toList)
/-- lane bytes: digest of the new lane state (for joiners), then lane1's sections, which are fixed by the coins -/
def laneBy (ks : List (Nat × Int)) (s : List Nat × Int) : Bytes := (enc (b3 (enc s))).toList ++ lbC.enc (ks.map secOf, [])
def laneN (d : Dial) (sg : Nat → W → Bool) : LaneB W :=
  let B := (lane1 d.o d.P (readsGap d.o) sg coinVal (fun _ => 0) (laneW d.o)).sealed d.P
    (fun lb => (lb.drop 32, (dec ⟨(lb.take 32).toArray⟩).getD .z)) fun t => b3 (enc (t.1, t.2.2))
  { B with block := fun s h lb hs ms => do let t ← B.block s h lb hs ms; need d.P (.slot 8) (lb == laneBy (hs.map fun h => (h.id, h.vbal)) (t.1, t.2.2)); pure t }
def rejName : Rej → String | .parse => "parse" | .anchor => "anchor" | .size => "size" | .header => "header" | .sorted => "sorted" | .proof => "evidence" | .rule c => ckName c
def lnK (d : Dial) := FixedLane.lane d.o
def keyB (st : List W) (sd : List (W × W)) : List W := .ofNat (2 ^ 64 + st.length) :: st ++ sd.flatMap fun y => [y.1, y.2]
def keyTop (q : StmTop W) : List W := .ofNat q.cells.length :: q.list true ++ q.list false ++ q.table
def netK0 (d : Dial) : Net :=
  { c := coreK d
    cNote := inferInstanceAs (Cod (Note W)), cPK := inferInstanceAs (Cod (PK W))
    stOf := fun ch => (archM d ch).st
    printB := fun l ms => ⟨(printBlk d.P (evB l) ms).toArray⟩
    builtLane := d.builtLane, heads := fun b => (unm b).1.heads d.o d.P
    laneW := fun b => if d.builtLane.isSome then (lnK d).word b.toList else laneW d.o b.toList
    may := fun (p : Plan W) a x0 => d.P.win == 0 || mayProve p.dr.x1.toNat (d.P.x a) (x0.map d.P.x)
    lives := fun (p : Plan W) l => d.P.win == 0 || !replan d.hs l p.dr.x1.toNat ([] : List W) []
    checkB := fun ck l s x hd lb => let ck := fun it (ev : Bytes) => (dec ⟨ev.toArray⟩).any (ck (.ofNat d.P.branch.toNat :: it))
      let y := x.toList
      let f (h : W × W) := (if d.lim.two then checkTop d.o d.P d.hs d.lim lane_ (fun q => ck (keyTop q.1) q.2) else checkBlock d.P d.o d.hs d.lim lane_ ck) (s, ()) h y
      let r : Except (Option Rej) (St W (d.hs.S W) × Blk W) := match hd, l with
        | some h, some l => if d.builtLane.isSome then ((if d.cc d.P.branch then checkNodeB d.P d.o d.hs d.lim (lnK d) (fun st sd => ck (keyB st sd)) else nodeTop d.o d.P d.hs d.lim (lnK d) (fun q => ck (keyTop q.1) q.2)) (s, FixedLane.up l.k) (h, l.w) l.lb.toList y).map fun r => (r.1.1, addM d.o r.2.1 r.2.2 l.lb) else ((if d.lim.two then nodeTop d.o d.P d.hs d.lim (laneN d l.sg) (fun q => ck (keyTop q.1) q.2) else checkNode d.P d.o d.hs d.lim (laneN d l.sg) ck)
            (s, l.s.1, [], l.s.2) (h, l.w) l.lb.toList y).map fun r => (r.1.1, r.2.1)
        | _, _ => ((match hd with | some h => f h | none => LedgerRules.ChainCircuits.checkBytes d.P d.o (d.hs.dry d.P d.H.two d.H.win) d.lim lane_ ck (s, ()) y).mapError some).bind fun r =>
            if r.2.2.isEmpty || lb.size > 0 then pure (r.1.1, addM d.o r.2.1 r.2.2 lb) else throw (some (Rej.rule .mint))
      r.mapError fun e => (e.map rejName).getD "blob"
    leaves := leavesK d
    keyAt := fun ks j => if d.st.isSome then ks.head?.map fun (k : PK W × W) => pakV d.o k.1.au k.2 j else ks[j]?.map (·.1)
    scanS := d.st.map fun x (k : PK W × W) (b : Body W) => (if b.n == 0 then (x.m.minted d.o d.P k.1.au k.2 (mintRow b)).toList else ((DefaultFormat.all x).flatMap (·.scan d.o (d.sel (d.nb b.branch)).P k.1.au k.2 b)).eraseDups).map fun y => (y.j, y.nt)
    hit := hitK d.o d.P d.hs, scanB := scanK d.o d.P, ancOf := fun (k : Pack W) => (k.head?.map (·.2.2)).getD .z
    reads := fun (p : Plan W) => ((p.q.acts true).map (·.cm d.o), p.q.hd.m d.o d.P, p.q.hd.coin, p.q.hd.till.toNat)
    reader := (([d.P] ++ d.up.toList.map (·.2.2.1)).flatMap fun P => [P.C, P.lgE, P.lag, P.dI, P.dH, P.pid.toNat, P.branch.toNat, P.own.toNat]) ++
      [d.builtLane.isSome.toNat, d.H.two.toNat, (d.up.map (·.1)).getD 0] ++ d.st.toList.flatMap fun x => x.cap :: x.m.ver :: x.rows.flatMap fun r => r.1.toNat :: r.2.flatMap fun v => [v.1.s.ver, v.1.s.len, v.1.s.wide, v.2.toNat]
    setLane := fun w (p : Plan W) => p.withMemo p.q.hd.memo w
    share := fun ks ch (p : Plan W) fee an => let a := archM d ch
      (provePart d.o d.P d.hs a ⟨0, 0, an, 0⟩ (fun j => (ks (0, j)).nk) p [] fee an).bind fun x => a.ancs[an]?.map fun w => ([(x.1, an, w.word d.o d.P)], x.2)
    fitsH := fun bs l => let c := bs.map fun b => (reads d.H.two ((b - 1) / d.P.E) (d.P.x l + 1)).length
      if d.H.pooled then c.sum ≤ d.H.room else c.all (· ≤ d.H.room)
    ancV := fun (k : Pack W) => (k.map (·.2.2)).eraseDups
    wired := wired, shuffle := fun (p : Plan W) => p.dr.shuffle d.o
    ancAt := fun l => HostTiming.grid d.P (d.P.ancAt l)
    retry := fun l a b => match next d.P d.hs l a b with | .resend => none | .proveAt k => some k }
def netK (d : Dial) : Net := let a := netK0 (d.sel false); let b := netK0 (d.sel true); let f (l : List (Pack W × W)) := d.nk (l.flatMap (·.1))
  { netK0 d with
    printB := fun l ms => bif f l then b.printB l ms else a.printB l ms
    checkB := fun ck l s x hd lb => bif d.hi s.n then b.checkB ck l s x hd lb else a.checkB ck l s x hd lb
    leaves := fun t => cond (t.head?.any (d.nw ·.2)) b.leaves a.leaves t
    fitsH := fun bs l => cond (d.hi l) b.fitsH a.fitsH bs l
    hi := d.hi, cur := fun (p : Plan W) l => d.hi l == d.nb p.q.hd.branch }
end WalletNet
