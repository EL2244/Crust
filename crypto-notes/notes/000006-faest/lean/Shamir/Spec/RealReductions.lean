import Shamir.Spec.RealGame
/-!
# The reductions of cor:e2e-shamir

distinguisher is D', forger is the adversary together with the simulators, and finder looks for a collision in the hash of the
comparisons. Each runs the adversary once. They follow Rep3/Spec/RealReductions.lean.
-/
namespace Faest.Shamir.E2E
open Rep3 (K Output withHash element commitmentBits voleHashBits)
open Prog hiding pure bind
open List (range finRange)
open Group (Sid Coins)

abbrev Simulation (G : Group) := Job G → PK G.C.P → Setting G.n → Streams G.n → Simulator G.n

structure Instance (G : Group) where
  history : List (Action G.n) := []
  fresh : G.Party → StreamId G.n → Seed := fun _ _ => (0, 0)
  pk : G.Party → PK G.C.P := fun _ => ⟨0, 0⟩
  /-- the hidden streams or the simulator's coins, drawn when the last honest member joins -/
  streams : Option (Streams G.n) := none

namespace Scenario
variable (D : Scenario) (M : Simulation D.G) {S : Sig}

def record (draw : Job D.G → Prog S (Streams D.G.n)) (m : Move D.G) (I : Instance D.G) : Prog S (Instance D.G) :=
  let J := { I with history := I.history ++ [m.action] }
  match m.action with
  | .join i _ _ =>
    if i ∈ D.corrupt ∨ (joined I.history i).isSome then pure J else do
    let fresh ← drawStrings D.ids
    let J := { J with fresh := fun j => if j = i then fresh else I.fresh j, pk := fun j => if j = i then m.pk else I.pk j }
    if allJoined D.corrupted J.history then do pure { J with streams := some (← draw m.job) } else pure J
  | _ => pure J

def setting (_job : Job D.G) (I : Instance D.G) : Setting D.G.n := ⟨D.corrupted, I.fresh, fun _ => ctrStream D.counter⟩

/-- Until all honest members have joined, nobody gets past the set-up. -/
def setUpView (job : Job D.G) (I : Instance D.G) : View D.G.n Output :=
  (D.setting job I).real (fun _ _ _ _ => .stop) D.ids (fun _ _ => false) I.history

/-! ## Against counter mode -/

/-- One query for each stream that no corrupt member holds. -/
def askStreams (job : Job D.G) : Prog Rep3.E2E.Streams (Streams D.G.n) := do
  let secret := D.ids.filter (hidden D.corrupted)
  let l ← mapList (fun _ => ask (S := Rep3.E2E.Streams) (D.length job)) secret
  pure fun s => (l.getD (secret.idxOf s) (0 : BitVec (D.length job))).getLsbD

def givenStreams (m : Move D.G) (s : Job D.G → Instance D.G) : Prog Rep3.E2E.Streams (View D.G.n Output × (Job D.G → Instance D.G)) := do
  let I ← D.record D.askStreams m (s m.job)
  pure (I.streams.elim (D.setUpView m.job I) fun σ => (D.setting m.job I).real (fun i => D.protocol m.job (I.pk i) i) D.ids σ I.history,
    update s m.job I)

def distinguisher (strong : Bool) (A : Adversary D.G) : Prog Rep3.E2E.Streams Bool :=
  ((D.experiment strong A).simulate D.givenStreams fun _ => {}).bind (.pure ·.1)

/-! ## The simulators -/

def simulatorCoins (job : Job D.G) : Prog S (Streams D.G.n) := (bits _).bind fun σ => .pure (cut D.ids (D.length job) σ)

/-- The first honest member. -/
def lead : D.G.Party := ((finRange D.G.n).find? (· ∉ D.corrupt)).getD D.someone

def simulatorOf (job : Job D.G) (I : Instance D.G) : Option (Simulator D.G.n) := I.streams.map (M job (I.pk D.lead) (D.setting job I))

/-- The simulator's view, with out as the outputs that it may release. -/
def released {n : Nat} (v : View n Unit) (out : Fin n → Option Output) : View n Output :=
  ⟨v.messages, fun i => match v.status i, out i with
    | .output _, some r => .output r
    | .stopped, _ => .stopped
    | _, _ => .waiting⟩

/-! ## Against the hash of the comparisons -/

abbrev Boxed (G : Group) := Job G → Instance G × Option Output

def runProgram (job : Job D.G) (pk : PK D.C.P) (input : D.G.Party → Input) : Prog Sig.empty Output :=
  (bits _).bind fun coins => .pure ((D.program job pk).run ((D.roles job).inputs _ input) coins)

/-- Every instance is the box, which calls run, with its simulator. -/
def idealBoxes (run : Job D.G → PK D.C.P → (D.G.Party → Input) → Prog Sig.empty Output) (m : Move D.G) (s : Boxed D.G) :
    Prog Sig.empty (View D.G.n Output × Boxed D.G) :=
  (D.record D.simulatorCoins m (s m.job).1).bind fun I =>
  (match (s m.job).2, (D.simulatorOf M m.job I).bind (·.supply (I.history.map Action.hide)) with
    | none, some x => (run m.job (I.pk D.lead) fun i => if i ∈ D.corrupt then x else inputOf I.history i).bind fun o => .pure (some o)
    | out, _ => .pure out : Prog Sig.empty (Option Output)).bind fun out =>
  .pure ((D.simulatorOf M m.job I).elim (D.setUpView m.job I) fun sim =>
    released (sim.view (I.history.map Action.hide) (out.map ((D.roles m.job).only D.corrupted))) fun i => out.map ((D.roles m.job).only (· = i)),
    update s m.job (I, out))

def pairOf (s : Boxed D.G) (job : Job D.G) : Option (Msg × Msg) :=
  (D.simulatorOf M job (s job).1).map (·.pair ((s job).1.history.map Action.hide) ((s job).2.map ((D.roles job).only D.corrupted)))

/-- Run the experiment with ideal boxes, and look through the pairs of the simulators of all instances. -/
def finder (strong : Bool) (A : Adversary D.G) : Prog Sig.empty (Msg × Msg) := do
  let r ← (D.experiment strong A).simulate (S := Boxes D.G) (σ := Boxed D.G × List (Job D.G))
    (fun (m : Move D.G) s => (D.idealBoxes M D.runProgram m s.1).bind fun x => .pure (x.1, x.2, m.job :: s.2)) (fun _ => ({}, none), [])
  pure (((r.2.2.filterMap (D.pairOf M r.2.1)).find? (D.frame .keyGen).collides).getD ([], []))

def advHash (strong : Bool) (A : Adversary D.G) : Rat := ((D.finder M strong A).bind fun x => .pure ((D.frame .keyGen).collides x)).prob

/-! ## Against the protocol with an ideal box -/

def setup : Static.Setup D.G :=
  ⟨D.corrupt, D.seedLabel, D.pairLabel, fun sid => if sid.name.headD false then .sketch _ else .table _⟩

abbrev Ideal := Static.Api D.G

/-- What a signer inputs for session j, if x is its block. -/
def sessionInput (b : Batch D.G) (x : Nat → D.C.K) (j : Nat) : Coins D.G :=
  let y (c : Nat) := x (b.inputAt j + c)
  { δ := Vector.ofFn fun c => y c
    β := y 9
    s := Vector.ofFn fun c => y (10 + (ticketEntries b).idxOf c.val)
    pad := Vector.ofFn fun c => y (10 + (7 + 3 * b.signers.length + c)) }

def maskedShares (b : Batch D.G) (blob : D.G.Blob) : List D.C.K :=
  let of (i : D.G.Party) (c : Nat) : D.C.K :=
    (ticketPart b (blob.s.getD (b.signers.idxOf i) default) ++ treePart b (blob.k.getD (b.signers.idxOf i) default)).getD c 0
  b.receivers.flatMap fun i => (range b.width).map fun c => if b.normal then of i c + b.spread (of · c) i else of i c

/-- The bits that presigning opens if the corrupt members input x. This is key check number n. -/
def runBatch (pk : PK D.C.P) (n : Nat) (b : Batch D.G) (nonce : Bits) (x : Input) : Prog D.Ideal Bits := do
  let x (i : D.G.Party) (c : Nat) := element D.C (ofBits ((presignProgram D.H pk b).inputs 0) (x 0)) (b.blockAt i + c)
  let v : Option D.C.K ← ask (S := D.Ideal) (.check b.first (b.first.map fun i => Vector.ofFn fun c => x i c))
  let rs ← mapList (β := Static.Opened D.G) (fun j =>
    ask (S := D.Ideal) (.presign n (Session.sid ⟨b, nonce, j⟩) (Vector.ofFn fun i => D.sessionInput b (x i) j))) (range b.size)
  let each (f : D.G.Blob → Vector D.C.K 7 → Bits) : Bits := rs.flatMap fun | .ok blob aPlusP => f blob aPlusP | _ => []
  pure ((rs.flatMap fun | .ok blob _ => toBits blob.pub.ivpre | .aborted ivpre => toBits ivpre | .refused => []) ++
    (toBits (v.getD 0).val ++ (each (fun blob _ => commitmentBits blob.pub) ++ (each (fun blob _ => voleHashBits blob.pub) ++
    ((if b.early then each fun _ aPlusP => bitsK aPlusP.toList else []) ++ each fun blob _ => bitsK (D.maskedShares b blob))))))

/-- What key generation outputs, if it accepts one of n candidates with this pk and these shares. -/
def generated (pk : PK D.C.P) (share : D.G.Party → D.G.Triple) : Nat → Prog S Output
  | 0 => pure ⟨[], fun _ => []⟩
  | n + 1 => .unif 3 fun t =>
    if t = 3 then (generated pk share n).bind fun o => pure ⟨true :: o.opened, o.given⟩
    else pure ⟨false :: (toBits pk.x ++ toBits pk.y), allShares share⟩

structure Simulated (G : Group) where
  instances : Job G → Instance G := fun _ => {}
  /-- what the box has told the simulator -/
  leak : Job G → Option Output := fun _ => none
  checks : Nat := 0
  /-- with no private outputs, votes or signatures -/
  memory : Memory G := {}

variable (pk : PK D.C.P) (keyLeak : Output)

def simulatedMove (m : Move D.G) (s : Simulated D.G) : Prog D.Ideal (View D.G.n Bits × Simulated D.G) := do
  let I ← D.record D.simulatorCoins m (s.instances m.job)
  let sim := D.simulatorOf M m.job I
  let r : Option Output × Nat ← match s.leak m.job, sim.bind (·.supply I.history), m.job with
    | none, some _, .keyGen => pure (some keyLeak, s.checks)
    | none, some x, .presign b nonce => do pure (some ⟨← D.runBatch pk s.checks b nonce x, fun _ => []⟩, s.checks + 1)
    | leak, _, _ => pure (leak, s.checks)
  let v := sim.elim (D.setUpView m.job I) fun sim => released (sim.view I.history r.1) fun _ => r.1.map fun l => ⟨l.opened, fun _ => []⟩
  pure (shown v, ⟨update s.instances m.job I, update s.leak m.job r.1, r.2,
    { s.memory with output := update s.memory.output m.job (outputs v) }⟩)

/-- An owner with no secrets, for the tests of holding and ready. -/
def dummyOwner : Option (Owner D.G) := if D.dealt then some ⟨0, pk, fun _ => default⟩ else none

def simulatedParties : (q : Call D.G) → Simulated D.G → Prog D.Ideal ((Api D.G).R q × Simulated D.G)
  | .join .keyGen i ident, s =>
    if i ∈ D.corrupt ∨ D.dealt then pure (none, s) else do
    let r ← D.simulatedMove M pk keyLeak { job := .keyGen, action := .join i ident fun _ => [] } s
    pure (some r.1, r.2)
  | .join (.presign b nonce) i ident, s =>
    match D.holding (D.dummyOwner pk) s.memory i, D.starting s.memory.started b nonce i with
    | some _, some started => do
      let r ← D.simulatedMove M pk keyLeak ⟨.presign b nonce, .join i ident fun _ => [], pk⟩ { s with memory.started := started }
      pure (some r.1, r.2)
    | _, _ => pure (none, s)
  | .send job c j m, s => D.simulatedMove M pk keyLeak { job, action := .send c j m } s
  | .deliver job i j, s => D.simulatedMove M pk keyLeak { job, action := .deliver i j } s
  | .round1 ses i Q msg key, s =>
    if (D.ready (D.dummyOwner pk) s.memory ses i).isNone then pure (none, s) else
    let known := (((D.G.members Q).filter (· ∈ D.corrupt)).map fun c =>
      D.prf.mask (key c) (withHash D.H (D.C.label pk), ⟨ses.sid, Q, withHash D.H (D.C.digest pk msg)⟩, D.G.pair i c)).foldr
        D.G.plus (.replicate _ 0)
    .query (.round1 ses.sid i Q msg known) fun y => pure (Option.map (wordPart ses.batch) y, s)
  | .round2 ses i msg a m, s =>
    if (D.ready (D.dummyOwner pk) s.memory ses i).isNone then pure (.refused, s)
    else .query (.round2 ses.sid i msg a m) fun r => pure (r, s)
  | .sign msg rho, s => if D.dealt then .query (.sign msg rho) fun σ => pure (σ, s) else pure (none, s)

def forger (A : Adversary D.G) : Static.Forger D.G := fun pk shares => do
  let o ← D.generated pk (fun i => (shares i).getD default) (D.retries + 1)
  let r ← (A (if D.dealt then some (pk, shares) else none)).simulate
    (D.simulatedParties M pk ((D.roles .keyGen).only D.corrupted o)) {}
  pure r.1

end Scenario
end Faest.Shamir.E2E
