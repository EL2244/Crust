import Proof.Top.Find
import TCB.Standins
import Proof.Dsa.Targets
import Proof.Dsa.Settled
import NistP.Edge.ReadC
import NistP.Edge.System
import NistP.Edge.Switches
open NistP.Edge PQ PQ.Top PQ.Dsa Spec.Dsa

/-- dsatop TARGET [FUNCTION..]: runs the checks of the top-level functions of ML-DSA as compiled code. -/
unsafe def main (a : List String) : IO Unit := do
  for B in [avx2, avx512y, avx512, zen, neonB, sha3, v2, apple] do
    unless a.isEmpty || a.contains B.name do continue
    let text ← IO.FS.readFile s!"Gen/Text/{B.name}.c"
    let .ok r := C.reading (C.switches "narrow:domain") (("t.c", text) :: C.system) | IO.println "not read"
    let Q := linked r.prog
    let T := B.shape.target
    for (n, P) in [(44, mldsa44), (65, mldsa65), (87, mldsa87)] do
      for f in Fn.all do
        let name := s!"fastpq_mldsa{n}_{f.name}_{B.name}"
        unless a.length < 2 || a.contains f.name do continue
        let g := f.sig T P
        let E : Env := { globs := globsOf Q.data 0, nArg := g.params.length, pick := B.pick n, sig := fun t => (table T P B.common t).sig,
                         strict, most := 512, trips := 700, hint := fun _ _ _ => none }
        let (_, t) ← findHints policy E ((reached Q E name).filter fun e => (B.pick n e.1 []).isNone) g (Q.funcs.lookup name).get!
        IO.println s!"{name}: {f.check T P B.common t && f.judge T P B.common t}"
