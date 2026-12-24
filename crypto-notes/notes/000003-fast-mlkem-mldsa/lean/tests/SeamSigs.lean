import Proof.Kem.Targets
import Proof.Dsa.Targets
/-! Prints the signatures that the theorems give the routines, one per line, for `Seam.lean`. -/
open PQ Spec.Dsa

def spans (l : List Span) : String := ",".intercalate (l.map fun s => s!"{s.1}-{s.2}")

def line (name : String) (g : Sig) : String :=
  s!"{name} {g.status.toNat} " ++ " ".intercalate (g.params.map fun
    | .word _ => "w"
    | .const v => s!"c:{v}"
    | .buffer n a i o j _ => s!"b:{n}:{a}:{spans i}:{spans o}:{spans j}"
    | .pointers n a i _ first k s => s!"p:{n}:{a}:{spans i}:{first}:{k}:{spans [s]}")

def main : IO Unit := do
  for B in [Kem.avx2Build, Kem.avx512yBuild, Kem.avx512Build, Kem.zenBuild, Kem.neonBuild, Kem.sha3Build, Kem.v2Build, Kem.appleBuild] do
    for e in B.calls do IO.println (line e.1 (e.2.1.meaning B.L.T 0).sig)
  for B in [Dsa.avx2, Dsa.avx512y, Dsa.avx512, Dsa.zen, Dsa.neonB, Dsa.sha3, Dsa.v2, Dsa.apple] do
    for e in B.commons do IO.println (line e.1 (e.2.1.meaning 0).sig)
    let T := B.shape.target
    for (N, P) in [(44, mldsa44), (65, mldsa65), (87, mldsa87)] do
      for (f, tag, n) in B.names N do
        let values := if n == 0 then [[]] else ([1, 2, 3, 4, 5, 6, 136, 272] ++ (List.range 15).flatMap fun j => [832 * j, 1600 * j]).map ([·])
        if f.startsWith "fastpq_dsa" then for c in values do IO.println (line f (Dsa.table T P B.common (tag :: c)).sig)
      for (f, μ) in [("aim", Dsa.aim T 0 P), ("hint_c", Dsa.hintC T 0 P), ("verify_c", Dsa.verifyC T 0)] do
        IO.println (line s!"fastpq_dsa_{f}{N}_{if f == "verify_c" then B.ring else B.terms}" μ.sig)
