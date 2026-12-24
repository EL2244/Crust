import Proof.Top.Find
import TCB.Standins
import Proof.Kem.Targets
import Proof.Kem.Expect
import Proof.Kem.Goals
import NistP.Edge.ReadC
import NistP.Edge.System
import NistP.Edge.Switches
open NistP.Edge PQ PQ.Top PQ.Kem Spec.Kem

/-- kemtop TARGET..: runs the check of each top-level function of ML-KEM as compiled code. -/
unsafe def main (a : List String) : IO Unit := do
  for B in [avx2Build, avx512yBuild, avx512Build, zenBuild, neonBuild, sha3Build, v2Build, appleBuild] do
    unless a.isEmpty || a.contains B.name do continue
    let text ← IO.FS.readFile s!"Gen/Text/{B.name}.c"
    let .ok r := C.reading (C.switches "narrow:domain") (("t.c", text) :: C.system) | IO.println (match C.reading (C.switches "narrow:domain") (("t.c", text) :: C.system) with | .error e => e | _ => "")
    let P := linked r.prog
    for (n, p) in [(512, p512), (768, p768), (1024, p1024)] do
      for (f, μ, g) in [("keygen", keygen p, keygenGoal p), ("encaps", encaps p, encapsGoal p), ("decaps", decaps p, decapsGoal p),
          ("prepare_ek", prepareEk p (keys B.L), prepareEkGoal p), ("prepare_dk", prepareDk p (keys B.L), prepareDkGoal p B.L),
          ("keygen_prepared", keygenPrepared p (keys B.L), keygenPreparedGoal p B.L), ("encaps_prepared", encapsPrepared p (keys B.L), encapsPreparedGoal p),
          ("decaps_prepared", decapsPrepared p (keys B.L), decapsPreparedGoal p B.L)] do
        let name := s!"fastpq_mlkem{n}_{f}_{B.name}"
        let E : Env := { globs := globsOf P.data 0, nArg := μ.sig.params.length, pick := B.pick, sig := fun t => (B.meaning t).sig,
                         strict := fun _ => false, most := 512, trips := 1000, hint := fun _ _ _ => none }
        let (_, t) ← findHints ⟨["kem_entry"], ["fastpq_kem_sample"], [], ["select", "fastpq_kem_select"]⟩ E (reached P E name) μ.sig (P.funcs.lookup name).get!
        let table := fun t => (B.table t).map (·.1)
        let ok := verdict B.L.T table (fun t => (B.meaning t).sig) t g
        IO.println s!"{name}: {ok}"
