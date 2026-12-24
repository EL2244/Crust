import Lean
import Solution
/-! Prints the counts behind the running time of the reductions, from the constants of the parameter set that is built.
Run: LEAN_PATH=WORK/SET:$(lake env printenv LEAN_PATH) lean tools/Counts.lean -/
open Lean Meta Elab MlDsa

/-- The arguments of type Nat of the first application of f in the definition c, evaluated. -/
def args (c f : Name) : MetaM (List Nat) := do
  let some e := (← getConstInfo c).value!.find? fun e => e.isApp && e.isAppOf f
    | throwError "no {f} in {c}"
  let xs ← (e.getAppArgs.filter (!·.hasLooseBVars)).filterM fun x => do pure ((← inferType x).isConstOf ``Nat)
  xs.toList.mapM fun x => do
    let some n ← pure (← ofExceptKernelException (Kernel.whnf (← getEnv) {} x)).rawNatLit? | throwError "{x}"
    pure n
def bits (n : Nat) : String := let x := (Float.ofNat n).log2; s!"2^{(x * 100).round.toUInt64.toNat / 100}.{(100 + (x * 100).round.toUInt64.toNat % 100).repr.drop 1}"
def row (what : String) (n : Nat) : IO Unit := IO.println s!"{what}: {if n < 2 ^ 40 then s!"{n} = " else ""}{bits n}"
/-- The queries of a program along the path on which every answer is zero. -/
def asks {α : Type} : Orc α → Nat
  | .ret _ => 0
  | .ask _ k => 1 + asks (k fun _ => 0)
  | .coin .. => 0

run_meta do
  IO.println "# queries"
  row "queries for each key or call (Signer.all)" (Signer.all 0 0 0)
  row "all queries at 2^64 queries, 2^10 keys, 2^64 calls" (Signer.all (2 ^ 64) (2 ^ 10) (2 ^ 64))
  let [attempts, _] ← args `MlDsa.Signer.Spec.signMu `MlDsa.Signer.Spec.upTo | throwError "upTo"
  row "attempts of a call, and programmed points, at most" attempts
  IO.println "# the tables"
  let [_, coefs] ← args `Problems.matLaw `Problems.draws | throwError "matLaw"
  let [streams] ← args `MlDsa.Orc.padLaw `Skel.iid | throwError "padLaw"
  let [bytes] ← args `MlDsa.Orc.padLaw `MlDsa.Orc.octets | throwError "padLaw"
  row "coefficients of an entry of ExpandA" coefs
  row "bytes of the streams around them" (streams * bytes)
  row "products modulo q for a block of ExpandA (Orc.hats)" (256 * 256)
  row "products modulo q for A y, with coefficients kept" (coefs * 256)
  row "the same with A from its transform, if nothing is kept (Fips.matrix as written), at most" (coefs * 256 * 256 * 512)
  IO.println "# the step to one oracle"
  let [depth, rounds, w] ← args `MlDsa.Target.small `MlDsa.Target.drawn | throwError "drawn"
  let [lo, n, p] ← args `MlDsa.Target.small `MlDsa.Target.fromTable | throwError "fromTable"
  let [_, mean, h, _, q] ← args `MlDsa.Target.table `MlDsa.Target.thresholds | throwError "thresholds"
  row "rounds of the shuffle" rounds
  row "applications of the shuffle, at most" (w + 1)
  IO.println s!"chance that the walk stops after an application: {(mean : Rat) / depth}, at least {(lo : Rat) / depth}"
  row "round bits for a classical evaluation, mean" (rounds * depth / mean)
  row "round bits for a quantum evaluation, all applications, twice" (2 * rounds * (w + 1))
  row "thresholds in the list" n
  row "bits of a threshold" p
  row "bytes of the list" (n * p / 8)
  row "gates to scan the list in a quantum evaluation, one for each bit" (2 * (w + 1) * n * p)
  row "comparisons for a size by bisection" (n.log2 + 1)
  row "steps to compute the list once, in order" (2 * h + 1)
  row "bits of the numbers in such a step, at most" (q + Target.trials.log2 + mean.log2 + 2)
  IO.println "# the simulator of the sponge"
  let (l, k, r) := (Sponge.depth 0, asks (Sponge.block (.shake256, [], 0)), Sponge.rate .shake256)
  row "blocks of a path for short strings (Sponge.depth 0)" l
  row "queries for a call of the permutation" k
  row "bytes of these queries" (k * r * l)
  row "the same for strings of 2^31 bytes" (k * r * Sponge.depth (2 ^ 31))
  row "bytes of a path as the simulator stores it" ((Sponge.diff (fun _ => 0) fun _ => 0).length * l)
  row "with lists: factor of q^2, each query compared with all earlier ones" (k * k * r * l / 2)
  row "long strings: factor of q^2 for the bytes" (k * r / 2)
  row "long strings, with lists: factor of q^3" ((k * k * r + 3) / 6)
  let events (n : Nat) := (Lang.hashLeaksOn .shake256 [64, n * r] 64).length
  row "events of the sponge code for a block, in the run on zeros" (events 2 - events 1)
  row "with lists: steps to append the events for a string of 2^31 bytes" (((events 2 - events 1) * (2 ^ 31 / r)) ^ 2 / 2)
  row "calls of the permutation for an entry (Params.permCalls)" Params.permCalls
