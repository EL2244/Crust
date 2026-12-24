import LedgerRules.LaneNetworkRun
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
def net0 : Prim := { id := 1, v0 := 3, wait := 1 }
def main : IO Unit := do
  let r (x : UInt8) := List.replicate 16 x; let pk := StatelessSigner.keygen (r 1) (r 3); let sg := StatelessSigner.sign (r 1) (r 2) pk [7] [9, 9] (r 4)
  IO.println s!"pk {hex pk} sig {hex (sha256 sg)}"
  IO.println s!"verify {StatelessSigner.verify pk [7] [9, 9] sg}, other {StatelessSigner.verify pk [7] [9] sg}"
  let o := opsB 1 .z; let a := pkOf net0 5 0; let c := cfNet net0 100 [addr net0 a 8 0 10]; let L := laneNet net0 o c
  let blk (s : L.S) n fr := do let (lb, ms) ← mine net0 o c s n [] fr (if n = 0 then addr net0 a 8 3 else mint (.ofNat 77) n); pure (← (L.block s n lb [] ms).toOption, lb, ms.length)
  let pay (s : L.S) (outs : List (Lane.Out Nat)) := let x := draft net0 a 8 (coins net0 a 8 s.1) outs 0; signSec net0 c 5 0 8 s.1.ht x (x.head c).1 0 (r 0)
  let some (s1, _) := blk L.init 0 [] | IO.println "no block 0"
  let p := pay s1 [addr net0 a 8 4 60, mint (.ofNat 78) 5 39]
  let some (s2, _, m) := blk s1 1 [p.2] | IO.println "no block 1"
  let q := pay s2 [addr net0 a 9 1 59]
  let some (s3, lb, _) := blk s2 2 [q.2] | IO.println "no block 2"
  IO.println s!"spend of two outputs: vin, kept {p.1.1}, {p.1.2.1}, mints {m}; payment: kept {q.1.2.1}, bytes {lb.length}; pool {(s3.1 : Lane.St Nat).B}; replay {(blk s3 3 [q.2]).isSome}"
  let u : Lane.St Nat := s3.1
  IO.println s!"join true {((join net0 o c lb u.U u.seen).bind (blk · 3 [])).map (·.2.1) == (blk s3 3 []).map (·.2.1)}, entry dropped {(join net0 o c lb u.U.tail u.seen).isSome}"
  let ed (f : Lane.In Nat Bytes → Lane.In Nat Bytes) := (blk s1 1 [{ p.2 with ins := p.2.ins.map f }]).isSome
  IO.println s!"input altered (leaf, path, t, alg): {[ed fun i => { i with leaf := leafOf net0 (a + 1) }, ed fun i => { i with path := [(true, 5)] }, ed fun i => { i with t := 1 }, ed fun i => { i with tris := i.tris.map fun q => { q with alg := 2 } }]}"
  let b := pkOf net0 6 0; let ka := hN net0 4 [1, a]; let kb := hN net0 4 [1, b]; let l2 : Lane.Leaf Nat := ⟨2, hN net0 5 [ka, kb], 0⟩; let lw := hN net0 2 [2, l2.kr, 0]
  let x := draft net0 a 8 (coins net0 a 8 s2.1) [⟨0, 59, 0, hN net0 1 [lw, 7]⟩] 0 (memoW net0.H [1, 2]); let x := (signSec net0 c 5 0 8 3 x (x.head c).1 0 (r 0)).2
  let mm (m : Bytes) := do let (lb, ms) ← mine net0 o c s2 2 [] [x] (mint (.ofNat 77) 2) 0 [[1, 2]]; let n := lb.length - 66; (L.block s2 2 (lb.take n ++ m ++ lb.drop (n + 2)) [] ms).toOption
  IO.println s!"memo true {(mm [1, 2]).isSome}, changed {(mm [1, 3]).isSome}"
  let some s4 := mm [1, 2] | return
  let some e := (s4.1 : Lane.St Nat).U.find? (·.v == 59) | return
  let z : Sec Bytes := ⟨59, 0, 0, [⟨e.id, 7, l2, [], []⟩], [addr net0 a 8 2 58]⟩; let g := Codec.toLE 32 ((laneMsg c 4 z (z.head c).1 0 lw).getD 0)
  let tri (sd k o : Nat) (bit : Bool) : Lane.Tri Nat Bytes := ⟨[(bit, o)], 1, k, StatelessSigner.sign (sec net0 sd 0 0) (sec net0 sd 0 1) (Codec.toLE 32 k) (lctx net0) g (r 0)⟩
  let ts := [tri 5 a kb false, tri 6 b ka true]; let go (ts) := (blk s4 3 [{ z with ins := z.ins.map fun i => { i with tris := ts } }]).isSome
  IO.println s!"2-of-2 rising {go ts}, permuted {go ts.reverse}"
  let cbk (f : Nat → Lane.Out Nat) := (do let (lb, ms) ← mine net0 o c s1 1 [] [] f; (L.block s1 1 lb [] ms).toOption).isSome
  IO.println s!"kind 77 in a section {(blk s1 1 [(pay s1 [⟨77, 9, 0, 1⟩]).2]).isSome}, in the coinbase {cbk (⟨77, ·, 0, 1⟩)}; dust mint {(blk s1 1 [(pay s1 [⟨1, 2, 0, 1⟩]).2]).isSome}; miner's dust mints {capB 3 ⟨[], [], 1, 0, [⟨1, 2, 0, 1⟩], 0, 0⟩ 0 99}, 513 mints {capB 3 ⟨[], [], 1, 0, .replicate 513 ⟨1, 3, 0, 1⟩, 0, 0⟩ 0 99}, within the fixed payees {capB 3 ⟨[], [], 1, 0, .replicate 513 ⟨1, 1, 0, 1⟩, 0, 0⟩ 513 99}"
