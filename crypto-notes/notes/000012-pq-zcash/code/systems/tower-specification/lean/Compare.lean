import TowerChecks.PlainFromModel
import LedgerRules.ClosedConfiguration
import LedgerRules.SigBytesPairs
import LedgerRules.TwoLaneClaim
import LedgerRules.DeviceAccounts
import LedgerRules.QuadSlotBytes
import LedgerRules.LanePort
/-! compare DIR: recomputes with the Lean model, at the configuration c4, what the programs payments and vectors wrote. -/
open LedgerRules LedgerRules.ChainCircuits CompiledCircuits

def limb (b : ByteArray) (i : Nat) : UInt64 := (List.range 8).foldr (fun j x => x * 256 + (b.get! (8 * i + j)).toUInt64) 0
def word (b : ByteArray) (i : Nat) : W4 := ⟨limb b (4 * i), limb b (4 * i + 1), limb b (4 * i + 2), limb b (4 * i + 3)⟩
def words (b : ByteArray) : List W4 := (List.range (b.size / 32)).map (word b)
/-- record i of n indices, six limbs each -/
def varsAt (b : ByteArray) (n i : Nat) : Vars W4 UInt64 Bool := let at' (j k : Nat) := limb b (6 * (n * i + j) + k)
  ⟨fun j => ⟨at' j 0, at' j 1, at' j 2, at' j 3⟩, fun j => at' j 4, fun j => at' j 5 == 1⟩
/-- a string with its length in front, at byte p; and the place after it -/
def record (b : ByteArray) (p : Nat) : ByteArray × Nat := let n := (limb (b.extract p (p + 8)) 0).toNat; (b.extract (p + 8) (p + 8 + n), p + 8 + n)
def hexW (w : W4) : String := LedgerRules.ChainCircuits.hex w.bytes
def name (c : Ck) : String := match c with | .slot i => s!"({i})" | _ => ((toString (repr c)).splitOn ".").getLast!

def c := Kit.c4
def P := c.P
def o : Ops W4 := opsQuadK 1 c.chid c.chid QuadByteHash.p12
def report (s : String) (l : List Bool) : IO Unit := do
  IO.println s!"{s}: {l.count true} of {l.length} agree"; (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let file (s : String) := IO.FS.readBinFile (args.head! ++ "/" ++ s)
  let (v, s, sg, rows, index, items) := (← file "v.vars", ← file "s.vars", ← file "s.sig", ← file "reads.rows", ← file "reads.index", ← file "items")
  let all := List.range (items.size / 128)
  IO.println s!"chain id {hexW c.chid}"
  -- statements on the variables
  let holds (R : Rel Ck) (x : Vars W4 UInt64 Bool) (y : W4) := (R.cks (val o) x).all (·.2.ok) && R.out (val o) x == y
  report "V without the reads, and its item" (all.map fun i => holds c.cut.R (varsAt v 290 i) (word items (4 * i)))
  report "S without the signatures, and its item" (all.map fun i => holds (c.R .s) (varsAt s 24 i) (word items (4 * i + 1)))
  let reads (i : Nat) := (List.range' (limb index (2 * i)).toNat (limb index (2 * i + 1)).toNat).map fun k => Tr.row.ofVars (Row.blank (62, 3, 53, 0)) (varsAt rows 62 k)
  let vin (i : Nat) := let x := c.cut.inp (varsAt v 290 i); let r := reads i
    (x.1, fill x.2 (r ++ .replicate (c.K - r.length) (idleQuad o c.dQuad c.m)))
  report "V with all reads" (all.map fun i => (R o P c.Hs c.Au (.v (vin i).1) (.v [] (vin i).2)).isSome)
  let sig (i k : Nat) : Bool := let σ := ((List.range 8070).map fun j => (limb sg (8070 * (2 * i + k) + j)).toBitVec).toArray
    let q := ((c.R .s).port (val o) (varsAt s 24 i)).drop (2 * k); let ak := encW q[0]!; let m := encW q[1]!
    let g := ChainSigSet.sigOf c.Su realC (σ.getD · 0)
    ChainSigSet.verify realC c.Su ak m g && ChainSigSet.windowed c.Su realC ak m g && ChainSigSet.varsOf c.Su realC ak m g == σ.toList
  report "signatures read off the variables" (all.flatMap fun i => [sig i 0, sig i 1])
  -- the chain, block by block
  let ch ← file "chain"
  let mut st := (genesis o P c.Hs, (lane0 P : Lane W4).init); let mut ar := Arch.init o P c.Hs; let mut p := 0; let mut n := 0
  while p < ch.size do
    let hd := ch.extract p (p + 64); let (x, q) := record ch (p + 64)
    match checkBlock P o c.Hs {} (lane0 P) (fun _ _ => true) st (word hd 0, word hd 1) x.toList with
    | .ok r => st := r.1; ar := ar.push o P c.Hs r.2.1 (r.2.2.map (mintCm o)); n := n + 1
    | .error e => throw (IO.userError s!"block {n}: {repr e}")
    p := q
  IO.println s!"blocks taken with their headers: {n}"
  let blk := (← file "block").toList
  match checkBytes P o c.Hs {} (lane0 P) (fun _ _ => true) st blk with
  | .error e => throw (IO.userError s!"the block of payments: {repr e}")
  | .ok r =>
    let q := stmTop o P st.1 r.2.1.head!
    report "list and table of the block of payments" [q.list true == words (← file "list"), q.table == words (← file "table")]
    -- plan and prove
    let pl := (words (← file "plans")).toArray; let Q := { P with own := false, win := 2 }
    report "bodies and witnesses from plan and prove" (all.map fun i => let w (j : Nat) := pl[19 * i + j]!
      let note (j : Nat) : Acct × Note W4 := ((0, (w (j + 3)).b.toNat), ⟨w j, w (j + 1), w (j + 2), (w (j + 3)).a⟩)
      let ks (a : Acct) := pakV o (w 0) (w 1) a.2; let len := (w 4).c.toNat
      let rq : Req (Note W4) W4 := ⟨[note 5, note 9], [(w 13, (w 14).toNat, w 15), (w 16, (w 17).toNat, w 18)], 0, (w 4).a.toNat, w 3, [], {}⟩
      let si := Tr.sin.ofVars (.blank P c.Au) (varsAt s 24 i)
      ((build o Q c.Au (·.a) (fun _ => true) ks (P.x len) rq (w 2)).bind fun p => prove o Q c.Hs ar (fun j => (ks (0, j)).nk) p si.2.auth (w 4).b.toNat len).any fun y =>
        y.1.map (·.1) == (r.2.1.head![i]?.map (·.1)).toList && match y.2 with
          | [.own (.v x) (.v [] a), .own (.s z) (.s b)] => (x, a) == vin i && (z, b) == si | _ => false)
  let lf := words (← file "lifts")
  report "lifts" ((List.range (lf.length / 29)).map fun i => let l := lf.drop (29 * i)
    (ar.lift o P l.head!.toNat n).any fun y => y.path.flatMap (fun s => [o.num s.1.toNat, s.2]) == (l.drop 1).take 28)
  -- altered blocks
  let al ← file "altered"; let mut same := []; p := 0
  while p < al.size do
    let (x, q) := record al p; let (t, q) := record al q
    let mine := match checkBytes P o c.Hs {} lane_ (fun _ _ => true) (st.1, ()) x.toList with
      | .ok r => let h := header P o r.1.1 (r.2.1.zip (evs P x.toList)) r.2.2; s!"{hexW h.1} {hexW h.2}"
      | .error (.rule k) => name k | .error e => ((toString (repr e)).splitOn ".").getLast!
    same := (mine == String.fromUTF8! t) :: same; p := q
  report "verdicts on altered blocks" same
  -- devices and the signer
  let KL (sd : W4) : W4 × W4 := (decW (ChainSigSet.keyOf realC c.Su (encW (key o sd 5 1)) 0), o.H DomainTagNumber.kw [sd])
  let cd := (words (← file "cards")).toArray
  let card (i : Nat) (y : Option (Card W4 × W4)) := let w (j : Nat) := cd[7 * i + j]!
    y.any fun (k, t) => [k.key, k.root, k.lz, t, k.avk o c.d (w 0), k.view o (w 0)] == (List.range' 1 6).map w
  let seeds := [1, 2, 3].map fun i => cd[7 * i]!
  let R0 : Roster W4 := ⟨o.num 7, .z, 2, seeds.map (myLeaf o KL · (o.num 7)), []⟩; let R := { R0 with cs := seeds.map (myShare o · R0) }
  report "cards and tags" (card 0 (enrol1 o P KL c.d cd[0]! 0 fun _ => cd[3]!) :: [1, 2, 3].map fun i => card i (enrol o P KL c.r c.d cd[7 * i]! R))
  let g ← file "signature"
  let bytes (l : List (BitVec 64)) (k := 8) := l.flatMap fun x => (List.range k).map fun i => (x.toNat / 256 ^ i % 256).toUInt8
  report "key and signature from the seed" [ChainSigSet.keyOf realC c.Su (encW (word g 0)) 0 == encW (word g 2),
    (ChainSigSet.signOf realC c.Su (encW (word g 1)) (encW (word g 0)) 0 0).any fun y =>
      bytes (y.p.l ++ y.r.l ++ y.fors.flatMap fun u => ChainSigSet.flat (u.1 :: u.2)) ++
        y.lays.flatMap (fun u => bytes [u.ctr] 4 ++ bytes (ChainSigSet.flat u.vs ++ ChainSigSet.flat u.path)) == (g.extract 96 g.size).toList]
