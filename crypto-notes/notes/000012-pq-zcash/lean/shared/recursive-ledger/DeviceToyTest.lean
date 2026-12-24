import LedgerRules.DeviceEnrolmentLemmas
import LedgerRules.RecursiveGames
import LedgerRules.BuiltLaneRun
import LedgerRules.SeedStory
/-! The device on a toy KEM and signer: enrol, show, move, deposit, mined on lane and pool with ideal signatures; premises of lane_end, join_end; a lie for each field. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.Safe List
open LedgerRules.Safe.BuiltLaneRun hiding P
def P := Par.stdFour
def toyVs : Vs W4 := .inl Demo.SeedStory.toyS
def TT : Table W4 := ⟨[{ par := P, au := .sc, r := 2, tmax := 2, cc := false, shares := false, memo := [(toyVs, true)], pin := .z }], Demo.SeedStory.toyS, 8⟩
def rn : Bytes := .replicate 16 0
def tale : Option (List (String × Bool)) := do
  let sd := acctSeed N; let c0 := cfNet N 50 []; let br := P.branch
  let rel c s act a := release N o TT (fun _ => KL) c (fun _ _ _ => true) s act br a; let dev c s a := device N o TT (fun _ => KL) c (fun _ _ _ => true) s br a
  let .card (k, e) ← rel c0 1 (.see 8 [o.num 0]) (.one 0) | none
  let .card (k', e') ← rel c0 1 (.see 8 [o.num 1]) (.one 1) | none
  let au := k.avk o 4 (sd 1)
  let .words [_, vr, _, _] ← rel c0 1 (.see 5 [au]) (.view k e) | none
  let z1 := single N 1 k.label; let v := view N o z1 vr; let c := cfNet N 900 []; let L := laneNet N o c
  let blk (s : L.S × List (Bytes × Blk W4)) (b : Option (Body W4 × Sec Bytes)) fr mm : Option (L.S × List (Bytes × Blk W4)) := do
    let n := s.2.length; let p : Blk W4 := b.toList.map fun b => [(b.1, 0, .z)]; let hs := p.heads o P
    let (lb, m) ← mine N o c s.1 n (hs.zip (b.toList.map (some ·.2))) fr (if n = 0 then v.addr N 0 else (⟨0, ·, 0, 77⟩)) 0 mm; guard m.isEmpty
    pure (← (L.block s.1 n lb hs []).toOption, (lb, p) :: s.2)
  let s1 ← blk (L.init, []) none [] []
  let her : Lane.Out Nat := ⟨0, 100, 3, 55⟩; let mm : Bytes := [7]
  let x := v.draft N (v.coins N s1.1.1) [v.addr N 1 500, v.addr N 2 290, her] 41 [0] 0 (memoW N.H mm); let l : Lq := ⟨2, x, mm, none, [0], rn⟩
  let m1 : LMeans := ⟨900, 41, [her], 10, mm, [(1, 0)]⟩; let a1 := Ask.lane k e l
  let .sigs _ g1 ← rel c 1 (.move au m1 none) a1 | none
  let s2 ← blk s1 none [fill N x g1] [mm]
  let x2 := v.draft N ((v.coins N s2.1.1).filter (·.d == 1)) [v.addr N 4 95] 41; let l2 : Lq := ⟨3, x2, [], none, [0], rn⟩
  let bld r os := DefaultFormat.build o P box toyVs (fun w => .ofNat w.toNat) (fun _ => true) au vr 0 r os
  let p2 ← bld ⟨[], [], -400, 5, 395, ⟨(x2.head c).2, 60⟩, (x2.head c).1, o.num 77⟩ []
  let M2 : Means W4 := { src := au, pay := [], keys := [0, -1], cap := 5, out := -400, tip := 5, till := 60, last := -1, lane := .z }
  let m2 : LMeans := ⟨500, 41, [], 5, [], [(1, 0)]⟩; let a2 := Ask.press k e p2.2 p2.1.q (some l2)
  let .sigs q2 g2 ← rel c 1 (.pay M2 m2 none) a2 | none
  let Hs := hGap P false 8
  let k2 ← ChainCircuits.prove o P Hs (arch o P Hs []) (fun _ => zero o) p2.1 (box.sign o p2.1.tmp p2.1.tmp) 3 0; let b2 := (← k2.1.head?).1
  let s3 ← blk s2 (some (b2, fill N x2 g2)) [] []
  let ins := (DefaultFormat.found o P TT.tab [[[(b2, 0, .z)]]] [] au vr).map fun g => ((0, g.j), g.nt)
  let x3 := v.draft N [] [her] 41; let l3 : Lq := ⟨4, x3, [], none, [], rn⟩
  let ex (z : Nat) := bld ⟨ins, [], 100, 5, 292, ⟨0, 60⟩, (x3.head c).1, o.num z⟩ []
  let p3 ← ex 78; let p4 ← ex 79
  let M3 := { M2 with keys := [], out := 100, tip := 0 }; let m3 : LMeans := ⟨0, 41, [her], 0, [], []⟩; let a3 := Ask.press k e p3.2 p3.1.q (some l3)
  let .sigs q3 g3 ← rel c 1 (.pay M3 m3 none) a3 | none
  let k3 ← ChainCircuits.prove o P Hs (arch o P Hs [[k2.1], [], []]) (fun j => (pakV o au vr j).nk) p3.1 [] 2 3; let pc := [[k3.1], [k2.1], [], []]; let ar := arch o P Hs pc
  let s4 ← blk s3 (some ((← k3.1.head?).1, x3)) [] []
  let X := (k2.2 ++ k3.2).filterMap fun | .own f w => some (f, w) | _ => none; let sc := hGapsc o P false 8
  let DP := chainC sc pc ++ X.flatMap (witC sc) ++ cardC o 4 (sd 1) k ++ [p2, p3].flatMap fun p => devC sc au p.1.q ++ inC o p.1.q.hd.coin (p.1.q.acts true)
  let pl := ar.st.n == 4 && X.all (fun y => (ChainCircuits.R o P Hs box y.1 y.2).any (·.all fun g => g.1 != au || q3.any (·.2 == g.2))) && (let t := (DP.map fun a => ((o.H a.1 a.2).toNat, a)).mergeSort (·.1 ≤ ·.1); (t.zip t.tail).all fun y => y.1.1 != 0 && (y.1.1 != y.2.1 || y.1.2 == y.2.2)) &&
    ((TT.credit o Hs P pc [] ar au vr).map (·.v.toNat)).sum == 295
  let p5 ← bld ⟨ins.filter (·.2.v > 9), [], 100, 5, 290, ⟨0, 60⟩, (x3.head c).1, o.num 80⟩ []; let a5 := Ask.press k e p5.2 p5.1.q l3
  let cut (n : Nat) := Ask.lane k e { l with x := { x with outs := her :: v.addr N 1 (790 - 9 * n) :: (range n).map fun i => v.addr N (i + 5) 9 } }
  let gv w act a := (give N o TT (fun _ => KL) c (fun _ _ _ => true) 1 w act br a).isSome
  let lg : List OutRelease := [⟨1, .move au m1 none, br, a1, [], g1⟩, ⟨1, .pay M2 m2 none, br, a2, q2, g2⟩, ⟨1, .pay M3 m3 none, br, a3, q3, g3⟩]
  let Sh := lg.filterMap (·.a.scr o P c); let lv := lblks o P (s4.2.map fun b => (cutG b.1).1) (s4.2.map fun b => (b.2, []))
  let B := laneB o c Sh (lg.flatMap (·.calls o P c)) lv; let c' := c.lim B
  let hit := lv.flatMap fun y => (c.dec y.1).toList.flatMap fun b => (txs c' b y.2.1).map fun f => lg.map fun r => r.ls.any fun u => (r.a.scr o P c).any fun s =>
    ((Lane.hMu c'.P f.eff).bind fun mu => c'.P.h Lane.tMsg [mu, u.1.2]) == laneMsg c s.1.1 s.1.2.2 s.2.1 s.2.2 u.1.2
  let nm a := ((dev c 1 a).bind (·.1.head.head?)).getD .z; let no act a := (rel c 1 act a).isNone
  let lb : W4 := .ofNat (2 ^ 200 + 1); let ls := [1, 2, 0, 0, 2]
  let lf ← [1, 2].mapM fun s => match rel c s (.see 6 (lb :: ls.map .ofNat)) (.leaf lb ls) with | some (.words [a, b, u]) => some (s, a, b, u) | _ => none
  let lf := lf.mergeSort fun a b => o.lt a.2.1 b.2.1; let z : Text := ⟨1, 2, 0, 0, lf.map (·.2.2.2.toNat)⟩
  let r0 : Roster W4 := ⟨lb, z.lz N, 2, lf.map fun y => (y.2.1, y.2.2.1), []⟩; let hd := lb :: r0.lz :: (val o).n 2 :: (r0.quo o).lv o
  let ro := { r0 with cs := ← lf.mapM fun y => match rel c y.1 (.see 7 hd) (.share r0) with | some (.words [a]) => some a | _ => none }
  let av := (ro.card o KL 4 (sd 1)).avk o 4 (sd 1); let j := toyVs.s.idx (o.num 5)
  let .card (kz, ez) ← rel c 1 (.see 9 (av :: (val o).n 2 :: o.num 2 :: (ls ++ z.keys).map .ofNat)) (.join ro z) | none
  let az := Ask.lane kz ez { l with z, ks := [0] }; let mz := { m1 with named := x.outs, leaf := [(2, 0)] }
  let r1 := { r0 with lz := .z }; let r1 := { r1 with cs := lf.map fun y => myShare o (sd y.1) r1 }; let a1' := (r1.card o KL 4 (sd 1)).avk o 4 (sd 1)
  let .card (k0, e0) ← rel c 1 (.see 9 [a1', (val o).n 2, o.num 2]) (.join r1 none) | none
  pure [(s!"pool: applied, true under the release, NC {DP.length}, credit", pl), ("one input names", !no (.pay M3 m3 (nm a5)) a3 && !no (.pay M3 m3 (nm a5)) a5 && ins.length == 2),
    ("kept", !no (.move au m1 none) (cut 1) && no (.move au m1 none) (cut 2)), ("shared names", no (.move av mz none) az && !no (.move av mz (nm az)) az),
    ("no text", (dev c 1 (.lane k0 e0 { l with ks := [] })).any (·.1.lane.any (·.1.named == x.outs)) && (dev c 1 (.lane k0 e0 { l with ks := [0] })).isNone),
    ("class, coins, total, small", !no (.pay { M3 with total := some 397 } m3 none) a3 && no (.pay { M3 with total := some 396 } m3 none) a3 && no (.see 5 [au]) (.view { k with place := 2 ^ 256 } e) && no (.pay { M3 with last := 0 } m3 none) a3 && no (.move au m1 none) (.lane k e { l with rnd := [] }) && (dev c 1 (.leaf lb [1, 1, 0, 0, 1])).isNone),
    ("who", gv (.idx 0) (.pay { M3 with src := .z } m3 none) a3 && !gv (.idx 1) (.pay M3 m3 none) a3 && !gv .new (.pay M3 m3 none) a3 && gv (.idx 1) (.see 5 []) (.view k' e') &&
      !gv (.idx 0) (.see 5 []) (.view kz ez) && gv (.avk av) (.see 5 []) (.view kz ez) && !gv (.avk av) (.see 5 []) (.view k e) && gv .new (.see 8 [o.num 0]) (.one 0)),
    (s!"NC {B.length}", nc (B.map toW) && B.all (·.1 < 40)), ("dig", Sh.length == 3 && Sh.all (·.1.2.2.dig c |>.isSome)), ("sigs", (g1.length, q2.length, g2.length, q3.length, g3.length) == (1, 0, 1, 1, 0)),
    (s!"hit {hit}", hit == [[false, false, false], [false, true, false], [true, false, false]]),
    ("move lies", [{ m1 with vin := 899 }, { m1 with exp := 40 }, { m1 with named := [] }, { m1 with tip := 9 }, { m1 with memo := [8] }, { m1 with leaf := [] }].all fun m => no (.move au m none) a1),
    ("other card, memo hidden, false tag", no (.move au m1 none) (.lane k' e' l) && no (.move au { m1 with memo := [] } none) (.lane k e { l with mm := [] }) && no (.move au m1 none) (.lane k .z l)),
    ("pay lies", no (.pay M3 none none) a3 && no (.pay M3 m3 none) (.press k e p3.2 p3.1.q none) && no (.pay M3 (some { m3 with named := [{ her with w := 56 }] }) none) a3 &&
      no (.pay { M2 with keys := [] } m2 none) a2 && no (.move au m2 none) a2 && no (.see 0 [nm a2]) a2 && no (.see 1 [nm a1]) a1),
    ("again", p4.1.q.hd.m o P != p3.1.q.hd.m o P && !no (.pay M3 m3 (nm a3)) (.press k e p4.2 p4.1.q l3) && no (.pay M3 m3 (nm a2)) a3 && no (.move au m1 (nm a2)) a1 && !no (.move au m1 (nm a1)) a1),
    ("show", [(2, Ask.shw k e j, Ask.shw k' e' j), (3, .shwM k e (5 + 2 ^ 96), .shwM k' e' (5 + 2 ^ 96)), (4, .shwL k e none 1, .shwL k' e' none 1), (5, .view k e, .view k' e')].all fun y =>
      !no (.see y.1 [au]) y.2.1 && no (.see y.1 [au]) y.2.2 && no (.see (y.1 + 1) [au]) y.2.1),
    ("join", let h a (l : List Nat) := Act.see 9 (a :: (val o).n 2 :: o.num 2 :: l.map .ofNat)
      !no (h av (ls ++ z.keys)) (.join ro z) && no (h av (ls ++ z.keys.map (· + 1))) (.join ro z) && no (h au (ls ++ z.keys)) (.join ro z) && no (h av []) (.join ro z) && no (h av [1, 2, 1, 1, 2]) (.join ro z) && no (h av []) (.join ro none) && no (.see 7 hd) (.share { r0 with t := 1 }) && no (.see 8 [o.num 8]) (.one 8))]
#guard (tale.map (·.all (·.2))) == some true
-- a card of another kind of leaf, t = 1, branch 2^32
#guard let c := cfNet N 50 []; let dv (T : Table W4) := device N o T (fun _ => KL) c (fun _ _ _ => true) 1 P.branch
  let T2 : Table W4 := { TT with rows := TT.rows.map ({ · with alg := 2 }) }
  (match dv T2 (.one 0) with | some (_, .card (k, e)) => (dv T2 (.view k e)).isSome && (dv TT (.view k e)).isNone | _ => false) &&
  (dv TT (.leaf (.ofNat (2 ^ 200 + 2)) [])).isNone && !Table.ok { TT with rows := TT.rows.map fun b => { b with par := { P with branch := 2 ^ 32 }, on := fun _ => rfl } }
#guard let T1 := { TT with m.ver := 0 }; T1.ok && T1.live && !TT.live && !Table.live { T1 with rows := TT.rows.map ({ · with tmax := 4096 }) }
-- a card from another key generation under the same alg
#guard let c := cfNet N 50 []; let dv G := device N o TT (fun _ => G) c (fun _ _ _ => true) 1 P.branch; let G s := ((KL s).2, (KL s).2)
  match dv G (.one 0) with | some (_, .card (k, e)) => (dv G (.view k e)).isSome && (dv KL (.view k e)).isNone | _ => false
#guard tale.any (·.all (·.2))
