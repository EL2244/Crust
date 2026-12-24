import LedgerRules.KeyLeaf
import LedgerRules.LaneDeviceAddresses
/-! Evaluated, not kernel-checked: one run of the built lane (SHA-256, a toy signer, coinbase outputs that wait one block) meets the premises of own, logged, lane_owned;
    2 of 3 and the late 1 of 3 are spent, one key and the early leaf are refused. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
namespace LedgerRules.Safe.BuiltLaneRun
def N : Prim := { id := 1, v0 := 3, wait := 1, keygen := fun a b => b ++ a, sign := fun _ _ pk cx m _ => pk ++ cx ++ m, verify := fun pk cx m s => s == pk ++ cx ++ m }
def P : Par := {}
def o := opsB 1 (P.chid 1)
def KL := leafK o (fun s => o.H 0 [s]) (fun s => (o.H 0 [s, o.num 0], o.H 0 [s, o.num 1])) 1
def tst (_ _ : W4) (_ : Nat × Nat × W4 × U) := false
abbrev Lg := List (Nat × Sec Bytes × W4 × Int × TransparentLane.Scr × List ((Nat × Nat) × Bytes))
def nc (D : List (Nat × List W4)) : Bool := let t := D.map fun a => ((N.H a.1 a.2).toNat, a)
  t.all fun a => a.1 != (zero o).toNat && t.all fun b => a.1 != b.1 || a.2 == b.2
def go : Option (List (String × Bool)) := do
  let sd := acctSeed N
  let (k1, e1) ← enrol1 o P KL 4 (sd 1) 0
  let z1 := single N 1 k1.label
  let v1 := view N o z1 (k1.view o (sd 1)); let c := cfNet N 900 []; let L := laneNet N o c
  let lb : W4 := .ofNat (2 ^ 200); let ms := [1, 2, 3].mergeSort fun a b => o.lt (myLeaf o KL (sd a) lb).1 (myLeaf o KL (sd b) lb).1
  let z : Text := ⟨1, 2, 1, 5, ms.map (laneKey N · .z lb [1, 2, 1, 5, 3])⟩
  let ro := let r : Roster W4 := ⟨lb, z.lz N, 2, ms.map fun a => myLeaf o KL (sd a) lb, []⟩; { r with cs := ms.map fun a => myShare o (sd a) r }
  let en (a : Nat) := enrolN o P 4 (sd a) KL 2 (lzRead N o c a KL z) ro
  let vr := ro.vr o; let v := view N o z vr
  let blk (s : L.S × List Bytes) fr : Option (L.S × List Bytes) := do
    let n := s.2.length; let (b, m) ← mine N o c s.1 n [] fr (if n = 0 then v1.addr N 0 else (⟨0, ·, 0, 77⟩)); guard m.isEmpty
    pure (← (L.block s.1 n b [] []).toOption, b :: s.2)
  let s1 ← blk (L.init, []) []
  let x := v1.draft N (v1.coins N s1.1.1) [v1.addr N 1 290, v.addr N 2 300, v.addr N 3 300] 41
  let p ← devFree N o P 4 c 1 tst k1 e1 none 2 x [0] []
  let s2 ← blk s1 [fill N x p.2]
  let pr (a : Nat) (x : Sec Bytes) y k := (en a).bind fun e => devFree N o P 4 c a tst e.1 e.2 z y x [k] []
  let cs := v.coins N s2.1.1
  let eA ← cs.find? (·.d == 2); let eB ← cs.find? (·.d == 3)
  let xa := v.draft N [eA] [v.addr N 9 250, v1.addr N 9 49] 41 [0, 2] 0
  let pa ← [0, 2].mapM fun i => pr (ms.getD i 0) xa 3 0
  let one := let w := v.draft N [eA] [v1.addr N 9 49] 41 [1] 0; (pr (ms.getD 1 0) w 3 0).bind fun q => blk s2 [fill N w q.2]
  let s3 ← blk s2 [fill N xa (pa.flatMap (·.2))]
  let xb := v.draft N [eB] [v1.addr N 8 299] 41 [1] 1
  let pb ← pr (ms.getD 1 0) xb 4 1
  let early := blk s3 [fill N xb pb.2]
  let s4 ← blk s3 []
  let s5 ← blk s4 [fill N xb pb.2]
  -- an unmined screen is in the log too
  let xc := v.draft N [eA] [v1.addr N 7 299] 41 [0, 1] 0
  let pc ← pr (ms.getD 1 0) xc 3 0
  let lg : Lg := (2, x, (x.head c).1, 0, p) :: (4, xb, (xb.head c).1, 0, pb) :: (3, xc, (xc.head c).1, 0, pc) :: pa.map fun q => (3, xa, (xa.head c).1, 0, q)
  let Sh : List (LedgerRules.Safe.Scr Bytes) := lg.map fun p => ((p.1, false, p.2.1), p.2.2.1, p.2.2.2.1)
  let mc : List (Lane.Cl Nat) := lg.flatMap fun p => p.2.2.2.2.2.flatMap fun e => (Lane.hMu c.P (p.2.1.tx c p.1 p.2.2.1 p.2.2.2.1 0).eff).toList.map fun mu => (Lane.tMsg, [mu, e.1.2])
  let ls := s5.2.map fun b => (cutG b).1
  let ch : List (Blk W4 × List (Mt W4)) := ls.map fun _ => ([], [])
  let lv := lblks o P ls ch
  let B := laneB o c Sh (viewC N o z vr 2 ++ viewC N o z vr 3 ++ viewC N o z1 (k1.view o (sd 1)) 1 ++ mc) lv
  let D := B.map toW; let c' := c.lim B
  let run := ls.reverse.zipIdx.foldlM (fun s (b, n) => ((laneBuilt o c).block s n b (Blk.heads o P []) []).toOption) (laneBuilt o c).init
  let mux ← Lane.hMu c'.P (x.tx c 2 (x.head c).1 0 0).eff
  let fil (e : Lane.Ent Nat) (j : Nat) := c'.P.h Lane.tId [mux, j] == some e.id && x.outs[j]? == some ⟨0, e.v, e.d, e.w⟩
  let spent (e : Lane.Ent Nat) := lv.any fun y => ((reads c').secs y).any fun s => ((reads c').ids s.1).contains e.id
  let e0 ← en (ms.headD 0)
  -- the screens whose message is the spend's
  let hit (e : Lane.Ent Nat) := lv.flatMap fun y => (c.dec y.1).toList.flatMap fun b => (txs c' b y.2.1).flatMap fun f => if f.ins.any (·.id == e.id) then
    lg.map fun p => p.2.2.2.2.2.any fun s => ((Lane.hMu c'.P f.eff).bind fun mu => c'.P.h Lane.tMsg [mu, s.1.2]) == laneMsg c p.1 p.2.1 p.2.2.1 p.2.2.2.1 s.1.2 else []
  pure [("run lane", run.isSome), ("off", c.off == 0),
    (s!"NC on {D.length} calls", nc D), ("Sm", B.all (·.1 < 40)), ("nodup", z.keys.Nodup), ("range", (z.less ++ z.keys ++ z1.keys).all (· < 2 ^ 256)),
    ("Fil", fil eA 1 && fil eB 2), ("spent", spent eA && spent eB), ("w", eA.w == (v.addr N 2 0).w && eB.w == (v.addr N 3 0).w),
    ("show", showL N o P 4 (ms.headD 0) e0.1 e0.2 z 2 == some ((1, 5), 0, 2, eA.w)), ("log 5, msgs 5", lg.length == 5 && mc.length == 5),
    ("one refused", one.isNone), ("early refused", early.isNone),
    (s!"hit A {hit eA}", hit eA == [false, false, false, true, true]), (s!"hit B {hit eB}", hit eB == [false, true, false, false, false]),
    ("single place", k1.single && k1.place == 0 && z1.less == [1, 1, 0, 0, 1])]
#guard (go.map (·.all (·.2))) == some true
end LedgerRules.Safe.BuiltLaneRun
