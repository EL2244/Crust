import LedgerRules.LaneNetworkRun
import LedgerRules.StaticMemo
import LedgerRules.CoreGame
/-! One vector: coinbase and a spend to static-memo mint addresses, on checkNode with the built lane; found from the seed. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
def main : IO Unit := do
  let N : Prim := { id := 1, v0 := 3, wait := 1 }; let P : Par := { lgE := 2, L := 0, lag := 1 }; let o := opsB 1 (P.chid 1); let Hs := hGap P false 12
  let X := ps1 ⟨0, 0, 0, 0, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, W4.xr, W4.toNat, fun _ _ => true⟩
  let sd := o.H 97 [o.num 0]; let au := box.au o sd; let vr := key o sd 4 0; let a := pkOf N 5 0; let kt := (key o vr 7 0).toNat
  let ma (d : Nat) := let n := (X.mint o P au vr (d + 2 ^ 96, 0, sd, 0)).nt; mint (kOf (val o) n.rcm n.pk) d
  let c := cfNet N 140 [addr N a kt 0 90]; let L := laneNet N o c
  let go (s : St W4 (Hs.S W4) × L.S) (ks : List (Pack W4)) (xs : List (Option (Sec Bytes))) fr pay := do
    let hs := Blk.heads o P ks; let (lb, ms) ← mine N o c s.2 s.1.n (hs.zip xs) fr pay; let l := ks.map (·, [1])
    let s' ← (apply o P Hs s.1 ks (ms.map (mintCm o))).toOption
    pure ((← (checkNode P o Hs {} L (fun _ _ => true) s (header P o s' l ms, L.word lb) lb (printBlk P l ms)).toOption).1, ms, mintRows c lb hs)
  let some (s1, m1, r1) := go (genesis o P Hs, L.init) [] [] [] (ma 11) | IO.println "no block 0"
  let x := draft N a kt (coins N a kt s1.2.1) [ma 12 80, mint (o.H 97 []) 12 9] 0
  let some (s2, m2, r2) := go s1 [] [] [(signSec N c 5 0 kt 2 x (x.head c).1 0 []).2] (addr N a kt 1) | IO.println "no block 1"
  let ar := ((Arch.init o P Hs).push o P Hs [] (m1.map (mintCm o))).push o P Hs [] (m2.map (mintCm o))
  IO.println s!"address d = 12: {hex (W4.ofNat (ma 12 1).w).bytes}; rows {(r1 ++ r2).map fun m => (m.1 % 2 ^ 96, m.2.1 % 65536, m.2.2.2)}"
  IO.println s!"restore credits {(credit o P Hs [X] au vr ar [] (r1 ++ r2)).map (·.v)}, another view root {(credit o P Hs [X] au sd ar [] (r1 ++ r2)).length}"
  let some g := (found o P [X] au vr [] r2).head? | return
  let k := pakV o au vr g.j; let e := draft N a kt [] [addr N a kt 2 79] 9
  let some p := build o P box (·.a) (fun _ => true) (fun _ => k) 0 ⟨[((0, 0), g.nt)], [], 79, 1, sd, [], {}⟩ sd [] (e.head c).1 | IO.println "no plan"
  let some (k1, st) := prove o P Hs ar (fun _ => k.nk) p [] 1 2 | IO.println "no proof"
  let some (s3, _) := go s2 [k1] [e] [] (addr N a kt 3) | IO.println "no block 2"
  IO.println s!"withdrawal: V holds {st.any fun | .own f x => (R o P Hs box f x).isSome | _ => false}, device signs {(sign o P box (fun _ _ => true) sd p.q).isSome}; pool {(s3.2.1 : Lane.St Nat).B}, spendable on the lane {(coins N a kt s3.2.1).map (·.v)}"
