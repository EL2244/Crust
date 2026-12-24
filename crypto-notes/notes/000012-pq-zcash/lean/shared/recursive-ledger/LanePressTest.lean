import LedgerRules.KeyLeaf
import LedgerRules.LaneKeysPress
import LedgerRules.StaticMemo
/-! The lane press with real SLH-DSA. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
def main : IO Unit := do
  let N : Prim := { id := 1, v0 := 3, wait := 1 }; let P : Par := {}; let o := opsB 1 (P.chid 1); let KL := leafK o (fun s => o.H 0 [s]) (fun s => (o.H 0 [s, o.num 0], o.H 0 [s, o.num 1])) 1; let sd := acctSeed N
  let X := ps1 ⟨0, 0, 0, 0, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, W4.xr, W4.toNat, fun _ _ => true⟩; let test (au vr) (m : Nat × Nat × W4 × U) := m.1 / 2 ^ 96 == 1 && (X.minted o P au vr m).isSome
  let some (k1, e1) := enrol1 o P KL 4 (sd 1) 0 | return
  let v1 := view N o (single N 1 k1.label) (k1.view o (sd 1)); let c := cfNet N 900 []; let L := laneNet N o c
  let lb : W4 := .ofNat (2 ^ 200); let ms := [1, 2, 3].mergeSort fun a b => o.lt (myLeaf o KL (sd a) lb).1 (myLeaf o KL (sd b) lb).1
  let z : Text := ⟨1, 2, 1, 7, ms.map (laneKey N · .z lb [1, 2, 1, 7, 3])⟩
  let ro (z : Text) := let r : Roster W4 := ⟨lb, z.lz N, 2, ms.map fun a => myLeaf o KL (sd a) lb, []⟩; { r with cs := ms.map fun a => myShare o (sd a) r }
  let en (z : Text) (a : Nat) := enrolN o P 4 (sd a) KL 2 (lzRead N o c a KL z) (ro z); let bad := { z with keys := z.keys.take 1 ++ [7, 8] }
  IO.println s!"enrol: true text {ms.map (en z · |>.isSome)}, others' keys swapped {ms.map (en bad · |>.isSome)}, same avk {(ro z).vr o == (ro bad).vr o}"
  let v := view N o z ((ro z).vr o); let blk (s : L.S) n fr := do let (b, m) ← mine N o c s n [] fr (if n = 0 then v1.addr N 0 else mint .z n); (L.block s n b [] m).toOption
  let some s1 := blk L.init 0 [] | return
  let some n := X.shwM o P 4 (sd 1) k1 e1 (5 + 2 ^ 96) | IO.println "no show"
  let x := v1.draft N (v1.coins N s1.1) [v1.addr N 1 100, v.addr N 2 300, v.addr N 3 300, ⟨n.1, 90, n.2.1, n.2.2.toNat⟩, { v1 with kt := 9 }.addr N 4 100] 41
  let some p := devFree N o P 4 c 1 test k1 e1 none 2 x [0] [] | IO.println "refused"
  IO.println s!"move: vin {p.1.vin} kept {p.1.kept} named {p.1.named.map (·.v)} marked {p.1.marked.map (·.v)} rest {p.1.rest}; expiry 0 {(devFree N o P 4 c 1 test k1 e1 none 2 { x with exp := 0 } [0] []).isSome}; false tag {(devFree N o P 4 c 1 test k1 .z none 2 x [0] []).isSome}"
  let some s2 := blk s1 1 [fill N x p.2] | IO.println "no block"
  let some (b1, _) := mine N o c s1 1 [] [fill N x p.2] (mint .z 1) | return
  IO.println s!"the address shown by shwM (kind {n.1}, d {n.2.1}) is found from the rows: {(found o P [X] (k1.avk o 4 (sd 1)) (k1.view o (sd 1)) [] (mintRows c b1 [])).map (·.nt.v)}"
  let pr (a : Nat) (z' : Text) (x : Sec Bytes) y k := (en z a).bind fun e => devFree N o P 4 c a test e.1 e.2 z' y x [k] []
  let sp (s : L.S) y who k := let x := v.draft N ((v.coins N s.1).take 1) [v.addr N 9 250, v1.addr N 9 49] 41 who k
    (blk s y [fill N x ((who.filterMap fun i => pr (ms.getD i 0) z x (y + 1) k).flatMap (·.2))]).isSome
  let some s6 := [2, 3, 4, 5].foldlM (fun s i => blk s i []) s2 | return
  IO.println s!"2-of-3: two {sp s2 2 [0, 2] 0}, one {sp s2 2 [1] 0}, time-locked leaf early {sp s2 2 [1] 1}, at abs {sp s6 6 [1] 1}; another text {(pr (ms.headD 0) bad x 3 0).isSome}"
  let some e := en z (ms.headD 0) | return
  let ex (cells) := (devLane N o 4 c (ms.headD 0) test e.1 z 3 (v.draft N [] [v.addr N 7 40] 41) 40 none cells [] []).map fun r => (r.1.kept, r.1.marked.length)
  IO.println s!"withdrawal to the own address under a time-locked leaf (kept, marked): {ex true}; show {(showL N o P 4 (ms.headD 0) e.1 e.2 z 7) == some ((1, 7), 0, 7, (v.addr N 7 1).w)}"
  let w := v.draft N ((v.coins N s2.1).take 1) [v1.addr N 9 299] 41; let two (ks) := (devFree N o P 4 c (ms.headD 0) test e.1 e.2 z 3 w ks []).map (·.1.leaf)
  let mk (l : List Nat) : Text := ⟨l[0]!, 2, 1, l[1]!, ms.map (laneKey N · .z lb [l[0]!, 2, 1, l[1]!, 3])⟩; let ad (q) := let x := v1.draft N (v1.coins N s1.1) [q] 41
    ((devFree N o P 4 c 1 test k1 e1 none 2 x [0] []).bind fun p => admitF N c s1.1 none (fill N x p.2)).isSome
  IO.println s!"leaves shown {two [0]}, {two [1]}, both {two [0, 1]}; ver, abs 0, abs 2^40 {[[2, 7], [1, 0], [1, 2 ^ 40]].map fun l => (en (mk l) (ms.headD 0)).isSome}; pool: mint, dust, kind 2 {[ad ⟨1, 9, 0, 1⟩, ad ⟨1, 2, 0, 1⟩, ad ⟨2, 9, 0, 1⟩]}"
