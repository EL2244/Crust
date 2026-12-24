import Sylvanite.Spec.Cost.Layer
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.TCB.Traces.SeqReduce
/-! The wrapper `cache` of Spec/Final/RedCache: code/reduce/src/cache.rs as a layer. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Scheme Leak Seeding

/-- `cache::step` with its constants `cx`. No step is routed. -/
noncomputable def cacheProgram (cx : params_ctx.Ctx) : Program where
  σ := cache.CachePhase
  init := .Fresh
  step O := @cache.step (Hasher.oracle O) cx
  stepTr O := @Of.sylvanite_reduce.cache.step.tr (Hasher.oracle O) oracleTr cx
  route := cache.shared
  routeTr := Of.sylvanite_reduce.cache.shared.tr
  seq := Seq.of.sylvanite_reduce.cache.step cx

/-- An output from its `digestBytes` bytes. -/
def readDigest (b : Bytes) : Digest := if b.length = num(digestBytes) then fun i => Hash.wordAt b i else 0

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The calls of the game on byte strings. -/
def woqBelow : Below (WOQ (C.suite N)) WOR where
  dec
    | [[2], info, req] => some (.eval info req)
    | [[3], info, input, out] => some (.check info input (readDigest out))
    | _ => none
  enc
    | .eval .., r => r.toList
    | .check .., b => if b then [[]] else []

/-- From a forger that is given the answer to `key` to one that is given the public key. -/
noncomputable def cacheLayer (cx : params_ctx.Ctx) : Layer One (fun q => q.srv.Ans ℕ) (WOQ (C.suite N)) WOR
    (List ℕ × Option (Bytes × Bytes)) Bytes (Bytes × List (Bytes × Bytes)) (WForgery (C.suite N)) where
  P := cacheProgram cx
  routes _ := by simp [cacheProgram, cache.shared, Option.ofResult]
  C := oneCodec
  D := woqBelow
  start pk := clip [pk]
  give m := (Reply.dec m).to (.key none)
  out f := (8#u8, [f.1]) :: f.2.map fun io => (8#u8, [io.1, io.2])
  result r := ((r.headD []).headD [], r.tail.map fun m => (m.getD 0 [], readDigest (m.getD 1 [])))

end Sylvanite.Cost
