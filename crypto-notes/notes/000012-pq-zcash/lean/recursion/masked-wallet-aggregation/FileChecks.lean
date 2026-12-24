import TowerBytes.NoExtraLeafRow
import FormatTable
/-! Reads circuit files from standard input. Prints their digest, the tests plcB and form, and whether their formats are those of FormatTable.lean. -/
open TowerProofs ByteImages FTwoLanes ReferenceVerifier MaskedSeal

def row (x : VO.Lu × LvC) (last : Bool) : List Nat := let L := x.1; let c := x.2
  [L.R, L.nv, L.np, L.k, L.t, L.N + 1, L.gq, L.gf, L.r, c.a0] ++ if last then [] else [c.d, c.D, c.N, c.th.headD 0]
def MaskedSeal.Level.row (l : Level) (last : Bool) : List Nat :=
  [l.R, l.nv, l.np, l.k, l.t, l.N, l.gq, l.gf, l.r, l.a] ++ if last then [] else [l.j, l.D, l.L, l.u]

def main : IO UInt32 := do
  let h ← IO.getStdin; let mut m := ByteArray.empty
  repeat
    let b ← h.read 16777216
    if b.isEmpty then break
    m := m ++ b
  let I := opn m
  let same := I.nf = formats.length ∧ I.z.get.2.2 = positions ∧ formats.zipIdx.all fun (F, i) => let s := I.vX i; let c := I.cX I.crt i s
    I.su i 3 = F.n ∧ s.hb = F.hb ∧ s.PB = 15 ∧ s.k.f.X = 4 ∧ row c.1 false = F.top.row false ∧ row c.2.1 false = F.next.row false ∧
    c.2.2.2.map (row · false) = F.mid.map (·.row false) ∧ row c.2.2.1 true = F.last.row true
  IO.println s!"digest {String.join (I.fd.l.flatMap fun x => (List.range 8).map fun i => (x.extractLsb' (8 * i) 8).toHex)}"
  let r := [("plcB", I.plcB), ("form", I.form), ("formats", decide same)]
  for (s, b) in r do IO.println s!"{s}: {b}"
  return if r.all (·.2) then 0 else 1
