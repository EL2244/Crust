import MlDsaRounding
/-! A test, not a proof: a checksum of the rounding definitions on all residues, to compare with the reference code. -/
open RoundingExtraction

def main : IO Unit := do
  let mut s : Int := 0
  for n in [0:8380417] do
    let v : Int := n
    for x in [hi v, lo v, useHint true v, p2hi v, p2lo v] do
      s := (s * 1000003 + x) % 2147483647
  IO.println s!"checksum over all residues {s}"
