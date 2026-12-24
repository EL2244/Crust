import Rep3.Spec.RealGame
/-!
# The reductions of `thm:e2e`

`distinguisher` is `D'`. `forger` is the adversary together with the simulators, as an adversary in the game of `StaticGame.lean`, whose
box is ideal. A reader need only check that they are efficient if the protocol and the simulators are, as functions of `pk` too. Each
runs the adversary once. An implementation would keep dictionaries in the place of functions, read streams lazily, write the numbers
in a `sid` in binary, and keep the state of an instance where these recompute it from its history.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open List (range)
open Group (Sid Coins)

/-- For each instance, a bound on the length of its streams, and a simulator. -/
structure Simulation (C : Ctx) where
  length : Job → Nat
  simulator : Job → PK C.P → Setting → Stream → Simulator

structure Instance (C : Ctx) where
  history : List Action := []
  fresh : Party → Seed × Seed := fun _ => (0, 0)
  pk : Party → PK C.P := fun _ => ⟨0, 0⟩
  /-- the hidden stream or the simulator's coins, drawn when the last honest party joins -/
  stream : Option Stream := none

namespace Scenario
variable (D : Scenario) (M : Simulation D.C) {S : Sig}

def record (draw : (n : Nat) → Prog S (BitVec n)) (m : Move D.C) (I : Instance D.C) : Prog S (Instance D.C) :=
  let J := { I with history := I.history ++ [m.action] }
  match m.action with
  | .join i _ _ =>
    if D.corrupt = some i ∨ (joined I.history i).isSome then pure J else do
    let fresh := (← bits 256, ← bits 256)
    let J := { J with fresh := fun j => if j = i then fresh else I.fresh j, pk := fun j => if j = i then m.pk else I.pk j }
    if allJoined D.corrupt J.history then do pure { J with stream := some (← draw (M.length m.job)).getLsbD } else pure J
  | _ => pure J

def setting (I : Instance D.C) : Setting := ⟨D.corrupt, I.fresh, fun _ => ctrStream D.counter⟩

/-- Until all honest parties have joined, nobody gets past the set-up. -/
def setUpView (I : Instance D.C) : View Result := (D.setting I).real (fun _ _ _ _ _ => .stop) (fun _ => false) I.history

/-! ## Against counter mode -/

def givenStreams (m : Move D.C) (s : Job → Instance D.C) : Prog Streams (View Result × (Job → Instance D.C)) := do
  let I ← D.record M (ask (S := Streams)) m (s m.job)
  pure (I.stream.elim (D.setUpView I) fun σ => (D.setting I).real (fun i => D.protocol m.job (I.pk i) i) σ I.history, update s m.job I)

def distinguisher (strong : Bool) (A : Adversary D.C) : Prog Streams Bool :=
  ((D.experiment strong A).simulate (D.givenStreams M) fun _ => {}).bind (.pure ·.1)

/-! ## Against the protocol with an ideal box -/

def setup : Static.Setup (trio D.C) :=
  ⟨D.corrupt.toList, D.seedLabel, D.pairLabel, fun sid => if sid.name.headD false then .sketch _ else .table _⟩

abbrev Ideal := Static.Api (trio D.C)

/-- What party `i` inputs for session `j`, if `x` is its whole input. -/
def sessionInput (b : Batch) (i : Party) (x : Nat → D.C.K) (j : Nat) : Coins (trio D.C) :=
  let y (c : Nat) := x (b.inputAt D.C i j + c)
  { δ := Vector.ofFn fun c => y c
    β := y 9
    s := Vector.ofFn fun c => y (10 + (ticketEntries b).idxOf c.val)
    pad := Vector.ofFn fun c => y (10 + (7 + 3 * b.signers.length + c)) }

def maskedShares (b : Batch) (blob : (trio D.C).Blob) : List D.C.K :=
  let of (i : Party) : List D.C.K :=
    ticketPart b (blob.s.getD (b.signers.idxOf i) default) ++ treePart b (blob.k.getD (b.signers.idxOf i) default)
  if b.normal then b.signers.tail.flatMap fun i =>
    List.zipWith (fun x y => x + y * ((trio D.C).point b.first[0]).inverse * (trio D.C).point i) (of i) (of b.first[0])
  else b.signers.flatMap of

/-- The bits that presigning opens if the corrupt party inputs `x`. This is key check number `n`. -/
def runBatch (pk : PK D.C.P) (n : Nat) (b : Batch) (nonce x : Bits) : Prog D.Ideal Bits := do
  let c := D.corrupt.getD 0
  let x := element D.C (ofBits ((presignProgram D.C D.H pk b).inputs c) x)
  let v : Option D.C.K ← ask (S := D.Ideal) (.check b.first (.replicate _ (Vector.ofFn fun c => x c)))
  let rs ← mapList (β := Static.Opened (trio D.C)) (fun j =>
    ask (S := D.Ideal) (.presign n (Session.sid ⟨b, nonce, j⟩ D.C) (.replicate _ (D.sessionInput b c x j)))) (range b.size)
  let each (f : (trio D.C).Blob → Vector D.C.K 7 → Bits) : Bits := rs.flatMap fun | .ok blob aPlusP => f blob aPlusP | _ => []
  pure ((rs.flatMap fun | .ok blob _ => toBits blob.pub.ivpre | .aborted ivpre => toBits ivpre | .refused => []) ++
    (toBits (v.getD 0).val ++ (each (fun blob _ => commitmentBits blob.pub) ++ (each (fun blob _ => voleHashBits blob.pub) ++
    ((if b.early then each fun _ aPlusP => bitsK aPlusP.toList else []) ++ each fun blob _ => bitsK (D.maskedShares b blob))))))

/-- What key generation outputs, if it accepts one of `n` candidates with this `pk` and these shares. -/
def generated (pk : PK D.C.P) (share : Party → Vector D.C.K 3) : Nat → Prog S Output
  | 0 => pure ⟨[], fun _ => []⟩
  | n + 1 => .unif 3 fun t =>
    if t = 3 then (generated pk share n).bind fun o => pure ⟨true :: o.opened, o.given⟩
    else pure ⟨false :: (toBits pk.x ++ toBits pk.y), fun i => bitsK (share i).toList⟩

structure Simulated (C : Ctx) where
  instances : Job → Instance C := fun _ => {}
  /-- what the box has told the simulator -/
  leak : Job → Option Result := fun _ => none
  checks : Nat := 0
  /-- with no private outputs, votes or signatures -/
  memory : Memory C := {}

def simulatorOf (job : Job) (I : Instance D.C) : Option Simulator :=
  I.stream.map (M.simulator job (I.pk (D.setting I).hidden) (D.setting I))

/-- The simulator's view, with `out` as the outputs that it may release. -/
def released (v : View Unit) (out : Party → Option Result) : View Result :=
  ⟨v.messages, fun i => match v.status i, out i with
    | .output _, some r => .output r
    | .stopped, _ => .stopped
    | _, _ => .waiting⟩

variable (pk : PK D.C.P) (keyLeak : Result)

def simulatedMove (m : Move D.C) (s : Simulated D.C) : Prog D.Ideal (View Bits × Simulated D.C) := do
  let I ← D.record M bits m (s.instances m.job)
  let sim := D.simulatorOf M m.job I
  let r : Option Result × Nat ← match s.leak m.job, sim.bind (·.supply I.history), m.job with
    | none, some _, .keyGen => pure (some keyLeak, s.checks)
    | none, some x, .presign b nonce => do pure (some (← D.runBatch pk s.checks b nonce x, []), s.checks + 1)
    | leak, _, _ => pure (leak, s.checks)
  let v := sim.elim (D.setUpView I) fun sim => released (sim.view I.history r.1) fun _ => r.1.map fun l => (l.1, [])
  pure (shown v, ⟨update s.instances m.job I, update s.leak m.job r.1, r.2,
    { s.memory with output := update s.memory.output m.job (outputs v) }⟩)

/-- An owner with no secrets, for the tests of `holding` and `ready`. -/
def dummyOwner : Option (Owner D.C) := if D.dealt then some ⟨0, pk, fun _ => default⟩ else none

def simulatedParties : (q : Call D.C) → Simulated D.C → Prog D.Ideal ((Api D.C).R q × Simulated D.C)
  | .join .keyGen i ident, s =>
    if D.corrupt = some i ∨ D.dealt then pure (none, s) else do
    let r ← D.simulatedMove M pk keyLeak { job := .keyGen, action := .join i ident [] } s
    pure (some r.1, r.2)
  | .join (.presign b nonce) i ident, s =>
    match D.holding (D.dummyOwner pk) s.memory i, D.starting s.memory.started b nonce i with
    | some _, some started => do
      let r ← D.simulatedMove M pk keyLeak ⟨.presign b nonce, .join i ident [], pk⟩ { s with memory.started := started }
      pure (some r.1, r.2)
    | _, _ => pure (none, s)
  | .send job j m, s => D.simulatedMove M pk keyLeak { job, action := .send j m } s
  | .deliver job i j, s => D.simulatedMove M pk keyLeak { job, action := .deliver i j } s
  | .round1 ses i Q msg key, s =>
    if (D.ready (D.dummyOwner pk) s.memory ses i).isNone then pure (none, s) else
    let known := (D.corrupt.filter (Q[·])).elim (.replicate _ 0) fun c =>
      D.prf.mask key (withHash D.H (D.C.label pk), ⟨ses.sid D.C, Q, withHash D.H (D.C.digest pk msg)⟩, (trio D.C).pair i c)
    .query (.round1 (ses.sid D.C) i Q msg known) fun y => pure (Option.map (wordPart ses.batch) y, s)
  | .round2 ses i msg a m, s =>
    if (D.ready (D.dummyOwner pk) s.memory ses i).isNone then pure (.refused, s)
    else .query (.round2 (ses.sid D.C) i msg a m) fun r => pure (r, s)
  | .sign msg rho, s => if D.dealt then .query (.sign msg rho) fun σ => pure (σ, s) else pure (none, s)

def forger (A : Adversary D.C) : Static.Forger (trio D.C) := fun pk shares => do
  let o ← D.generated pk (fun i => (shares i).getD default) (D.retries + 1)
  let r ← (A (if D.dealt then some (pk, D.corrupt.bind shares) else none)).simulate
    (D.simulatedParties M pk ((withhold D.helper o).leak D.corrupt)) {}
  pure r.1

end Scenario
end Faest.Rep3.E2E
