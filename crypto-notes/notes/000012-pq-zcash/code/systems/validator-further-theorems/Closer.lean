import ChainFile
import Witness
/-! closer CHAIN FILES BODIES: owed lists the statements of the chain's last block, and theB's block prover seals them from the bodies
(for each group: length 4, the unpacked body, length 4, the approval's wire). The block that results is compared with the one on the chain. -/
open ByteValidator hiding IO
open Native
partial def pieces (b : ByteArray) (o : Nat) : List Str := if b.size ≤ o then [] else let n := natAt b o 4; slice b (o + 4) n :: pieces b (o + 4 + n)
def pairs : List Str → List (Str × Str)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []
def main (a : List String) : IO UInt32 := do
  let f ← readChain a[0]!; let g ← getOracle; let z := f.brs.map fun b => Br.mk b.t0 b.bd (b.rules.getD 6 0) (b.rules.getD 8 0); let r := fun i => (f.brs.head?.map (·.rules.getD i 0)).getD 0
  let c : Cfg := ⟨f.pid, r 0, r 1, r 2, r 3, z.headD ⟨0, [], 0, 0⟩, z.tail⟩; let fl ← f.brs.flatMapM fun b => branchFiles a[1]! b.bd
  let bs := f.blocks.toList.map (unpack ·.1); let last := bs.getLast!; let lists := listsZ bs
  let blank := wrapZ bs (lists.map fun _ => [])      -- the block without its block proofs
  let some (ty, xs) := theB.owed true c fl (coins (← freshSeed)) g blank | IO.println "not ready"; return 1
  let o : Bundle := (blank, ty, xs.zip (pairs (pieces (← rd a[2]!) 0)))
  let pass := o.2.2.all fun (x, y, w) => (runP g (theB.check fl x y)).getD false &&
    (x.R ≤ x.g || (runP g (theB.chap fl ty x.m x.g ((y.drop 1728).take 112) (x.as, w))).getD false)
  let (s, ms) ← timed fun _ => (runP g (theB.close c fl o)).getD []
  let same := (theB.wrap blank s).getLast? == some last
  IO.println s!"lists {lists.map List.length}: ready, bodies pass {pass}, block proofs of {s.map List.length} bytes, the block is the prototype's {same}"
  IO.eprintln s!"{ms} ms"; return if pass && same then 0 else 1
