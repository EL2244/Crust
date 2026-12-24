import LedgerRules.LaneEnrolReader
import LedgerRules.CoreGame
/-! The node with the built lane on bytes (SHA-256; signatures are an ideal tag): attack traces; each check deleted in turn. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
def hN (t : Nat) (l : List Nat) : Nat := (hB (shaH 1) (fun _ => true) t l).getD 0
def sg (k m : Nat) : Bytes := Codec.toLE 32 (hN 20 [k, m])
def cf (off : Nat) : Cf W4 Bytes :=
  { P := { h := hB (shaH 1) fun _ => true, num := id, vf := fun _ _ k m e => e == sg k m, isLock := (· == 0), wait := 1, sub := fun y => if y = 1 then 150 else 2,
           must := fun _ => [], D := 8192 }
    up := W4.toNat, dn := W4.ofNat, branch := fun _ => 1, word := wordB (shaH 1), dec := wireC.parse, off }
def lf (k : Nat) : Lane.Leaf Nat := ⟨1, hN 4 [1, k], 0⟩
def ad (k : Nat) := hN 1 [hN 2 [1, (lf k).kr, 0], 3]
def test (off : Nat) : List (String × String) := Option.getD (do
  let P : Par := { lgE := 2, L := 0, lag := 1 }; let o := opsB 1 (P.chid 1); let Hs := hGap P false 12; let c := cf off; let Lb := laneBuilt o c
  let w (i : Nat) := o.H 97 [o.num i]; let k := pak o box (w 0) 0; let pk := k.pk o P
  let dg (x : Sec Bytes) := W4.ofNat ((x.dig c).getD 0); let mu (x : Sec Bytes) y m v := (Lane.hMu c.P (x.tx c y m v 0).eff).getD 0
  let cb1 : List (Lane.Out Nat) := [⟨0, 70, 0, ad 7⟩, ⟨0, 80, 0, ad 8⟩]; let mu1 ← Lane.hMu c.P ⟨0, [], cb1, 0, 0, 1, 0⟩
  let inp (i : Nat) : Lane.In Nat Bytes := ⟨hN 10 [mu1, i - 7], 3, lf i, [], [⟨[], 1, i, []⟩]⟩
  let sign (x : Sec Bytes) y m v : Sec Bytes := { x with ins := x.ins.map fun i => { i with tris := i.tris.map fun q =>
    { q with ev := sg q.key (hN 11 [mu x y m v, hN 2 [1, (lf q.key).kr, 0]]) } } }
  let mk (a : Arch W4 _) n q z (d : W4) := do
    let p ← build o P box (·.a) (fun _ => true) (fun _ => k) 0 q z [] d
    let y := (← prove o P Hs a (fun _ => k.nk) p [] 1 n).1; pure (y, p.outs, ← (Pack.ids o P y).head?)
  let go (s : St W4 (Hs.S W4) × Lb.S) (ks : List (Pack W4)) (a : List (Option (Sec Bytes))) (b : List (Sec Bytes))
      (f : List Mint → List Mint := id) (g : Wire Bytes → Wire Bytes := id) :=
    let u : Lane.St Nat := s.2; let hs := Blk.heads o P ks
    let b0 : Wire Bytes := ⟨a, b, u.ht, 0, [], 0, 0⟩; let z := ((Lane.ready c.P 99 u (txs c b0 hs)).map (·.2)).getD u
    let cb := if u.ht = 1 then cb1 else [⟨0, 2 + z.fees, 0, ad 5⟩]; let t := (Lane.close c.P z cb 0).getD z
    let lb := wireC.enc (g { b0 with cb, cnt := t.B, st := (stDig c t).getD 0 }); let ms := f ((reads c).owed (lb, hs, []))
    let l := ks.map (·, [1]); let s' := (apply o P Hs s.1 ks (ms.map (mintCm o))).toOption.getD s.1
    checkNode P o Hs {} Lb (fun _ _ => true) s (header P o s' l ms, Lb.word lb) lb (printBlk P l ms)
  let v (r : Except (Option Rej) ((St W4 (Hs.S W4) × Lb.S) × Blk W4 × List Mint)) := match r with | .ok _ => "ok" | .error e => toString (repr e)
  let (s0, _) ← (go (genesis o P Hs, Lb.init) [] [] []).toOption; let a0 := (Arch.init o P Hs).push o P Hs [] []
  let x0 : Sec Bytes := ⟨70, 0, 0, [inp 7], [⟨1, 9, 0, 11⟩]⟩
  let (k0, ns, m0) ← mk a0 1 ⟨[], [(pk, 60, w 4)], -61, 1, w 5, [], ⟨(inp 7).id, 0⟩⟩ (w 6) (dg x0); let x0 := sign x0 2 m0 (-61)
  let (kt, _, mt) ← mk a0 1 ⟨[], [(pk, 60, w 4)], -61, 1, w 5, [], ⟨4242, 0⟩⟩ (w 6) (dg x0)
  let y : Sec Bytes := ⟨80, 0, 0, [inp 8], [⟨1, 5, 0, 12⟩, ⟨0, 74, 0, ad 2⟩]⟩; let fr (x : Sec Bytes) h := sign x h (dg x) 0
  let (s1, _, ms) ← (go s0 [k0] [x0] [fr y 2]).toOption
  let a1 := a0.push o P Hs [k0] (ms.map (mintCm o)); let x1 : Sec Bytes := ⟨0, 9, 0, [], [⟨0, 59, 0, ad 2⟩]⟩; let q : Req _ _ := ⟨[((0, 0), ← ns.head?)], [], 59, 1, w 5, [], {}⟩
  let (k1, _, m1) ← mk a1 2 q (w 7) (dg x1); let (k2, _) ← mk a1 2 q (w 7) .z; let x3 := { x1 with exp := 0 }; let (k3, _) ← mk a1 2 q (w 7) (dg x3)
  let sp (i v : Nat) : Sec Bytes := ⟨v, 0, 0, [⟨i, 3, lf 2, [], [⟨[], 1, 2, []⟩]⟩], [⟨0, v, 0, ad 2⟩]⟩
  let c1 := sp (hN 10 [mu x1 3 m1 59, 0]) 59; let c2 := sp (hN 10 [mu c1 3 (dg c1) 0, 0]) 59; let c3 := sp (hN 10 [mu c2 3 (dg c2) 0, 0]) 59
  let ch := ([c1, c2, c3].mergeSort fun a b => mu a 3 (dg a) 0 ≤ mu b 3 (dg b) 0).map (fr · 3)
  let h1 := (← k1.head?).1.toHd; let KL (x : W4) := (x, x); let LK (a b : W4) (l : List Nat) := hN 20 (a.toNat :: b.toNat :: l)
  let zt : Text := ⟨1, 2, 1, 9, [LK (w 20) (w 21) [1, 2, 1, 9, 2], 6]⟩
  let ro (z : Text) : Roster W4 := ⟨w 21, .ofNat (hN 19 (z.less ++ z.keys)), 2, [myLeaf o KL (w 20) (w 21), KL (w 22)], []⟩
  let D := (cBlock c s0.2 (wireC.enc ⟨[x0], [fr y 2], 2, 0, [⟨0, 4, 0, ad 5⟩], 0, 0⟩, Blk.heads o P [k0], [])).eraseDups
  pure [("deposit from a lane output, mints", v (go s0 [k0] [x0] [fr y 2])), ("withdrawal under till 0", v (go s1 [k1] [x1] [])), ("withdrawal, chain of 3 in mu order", v (go s1 [k1] [x1] ch)),
    ("coinbase alone", v (go s1 [] [] [])), ("outputs swapped", v (go s1 [k1] [some { x1 with outs := [⟨0, 59, 0, ad 9⟩] }] [])), ("section dropped", v (go s1 [k1] [none] [])),
    ("more out than vbal", v (go s1 [k1] [some { x1 with outs := [⟨0, 60, 0, ad 9⟩] }] [])), ("expiry changed", v (go s1 [k1] [some { x1 with exp := 10 }] [])),
    ("withdrawal with lane expiry 0", v (go s1 [k3] [x3] [])), ("withdrawal with no section", v (go s1 [k2] [none] [])), ("free id", v (go s0 [kt] [sign x0 2 mt (-61)] [])),
    ("signed for another txid", v (go s0 [k0] [sign x0 2 mt (-61)] [])), ("miner's key", v (go s0 [k0] [x0] [] (·.map fun m => (m.1, w 9, m.2.2)))),
    ("mint left out", v (go s0 [k0] [x0] [] fun _ => [])), ("mint from nothing", v (go s1 [] [] [] fun _ => [(3, w 9, 1)])), ("input twice", v (go s1 [] [] [fr y 3])),
    ("not signed", v (go s0 [] [] [y])), ("free vin", v (go s1 [] [] [⟨9, 9, 0, [], [⟨1, 9, 0, 1⟩]⟩])), ("empty section", v (go s1 [] [] [nil])), ("unsorted", v (go s1 [k1] [x1] ch.reverse)),
    ("false counter", v (go s1 [] [] [] id fun b => { b with cnt := 99 })),
    ("false digest", v (go s1 [] [] [] id fun b => { b with st := 1 })), ("false height", v (go s1 [] [] [] id fun b => { b with y := 9 })),
    ("coinbase too large", v (go s1 [] [] [] id fun b => { b with cb := [⟨0, 3, 0, ad 5⟩] })),
    ("device: surplus of the true section, of another, of none", toString ([some x1, some { x1 with outs := [] }, none].map fun x => (reads c).surplus o P h1 (x.map (3, false, ·)))),
    ("enrol: true text, own key swapped, th off", toString ([zt, { zt with keys := [5, 6] }, { zt with th := 1 }].map fun z => lzOk o c KL LK z (w 20) (ro z))),
    ("calls listed, distinct outputs", toString (D.length, (D.map fun a => c.P.h a.1 a.2).eraseDups.length))]) []
def main : IO Unit := do
  let b := test 0
  for x in b do IO.println s!"{x.1}: {x.2}"
  for i in [1, 2, 3, 4, 5, 6, 7] do IO.println s!"check {i} off: now accepted {((test i).filter fun y => y.2 == "ok" && !b.contains y).map (·.1)}"
