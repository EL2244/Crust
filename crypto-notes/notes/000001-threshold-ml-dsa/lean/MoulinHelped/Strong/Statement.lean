import MoulinHelped.Statement
import MoulinMajority.Strong.Ideal.Statement
/-! # Helped Moulin: strong unforgeability

The game is that of `Model/Game`: ideal channels, and static corruption of at most f parties in each committee, with f < T and 2f < N.
The adversary now names a message with a list of signatures, and wins if they are distinct,
Verify_internal accepts each, and they outnumber the attempts that were released on this message under this key.

In a phase of six rounds an attempt is released once one honest party, signer or helper, has sent its share of the accept bit b, and
b = 1. In a phase of four rounds it is released once every honest signer has sent its fourth and last message on one transcript, the
returned v is the true test value, and the test accepts it. Before that, and for a false v or a rejected attempt, a uniform value covers z.
The count also takes an attempt for which only the sum of round 3 was returned false, although z stays covered then.
A signature is the decoded triple (c̃, z, h), with no quotient. An accepted string has one encoding (`Fips204.Main.canonical`). This is the one-more form: each release excuses one signature on its
message, whatever its c̃. The form by marks is not stated here.
Zeros after a failed verdict are no message. A batch that serves four rounds also takes a phase of six, so a key has only the reading of
six rounds, where a signature is excused before any honest share of z, unless no such phase is begun under any key (`ShortAlone`). That premise limits the
adversary: no honest party refuses such a phase, and the rule of fallback begins one after misses or a failure, which a corrupt signer can force. A release does not fix the triple, since the adversary adds a part
of its choice to the nonce. The coordinator chooses how many attempts run, so it can have releases that end in no signature.
The limits of the model are those of `MoulinHelped/Statement`. SampleInBall reads at most 256 bytes (`Model/ShortChallenge`,
which covers single forgeries).

The error of 2^-169 a run is about 2^-98 at 2^64 batches of 128 parties and 2^-79 at 2^90 runs, and no premise caps the runs.
The bounds say nothing below that, or below 2^-133 for each key, nor from about 2^256 calls on in the classical claims, or 2^170 classical or sequential
quantum calls in the quantum ones, where the terms for hashes pass 1. The terms of the keys pass 1 sooner, by the estimates below. The solver for MSIS stands behind the step on key generation's masks, which costs the power 4095/4096. Calls are
counted and work is not. Each solver makes at most 2^20 calls of its own for each move, and three more in its last step for each of up to 2^64 + 1 signatures, so 2^110 at 2^90 moves. By the linear rule of security/margins.md, a heuristic, this count alone gives
the terms of 2^23 keys about 2^-50 in gates and 2^-27 at the quantum core-SVP estimates, and their sum is void from about 2^160 and 2^137 calls. A search among challenges, near d n / 2^225 for n calls in d layers, voids it once d n reaches about 2^200, so from 2^100 calls in full depth, or 2^112 for one key. These figures take an indexed table of written points. As written the forger scans up to 2^63 of them at each call of H, which voids its term from about 2^139 calls at one gate a test and 2^100 at the quantum estimate. The solver for MSIS compares the signatures in pairs, where sorting would do. These 2^128 tests give 2^-9 over 2^23 keys at the quantum estimate (code/calc/terms/moulin_strong.py). The simulator draws streams for
all pairs of parties of the game in each session, and no form over the light simulator is stated here. No run pins three clauses: b = 1 in
six rounds, the fourth message of every honest signer, and zeros as no message. -/
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals cut)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Common Classical Finset Moulin.Proof
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-! ## The game -/
/-- In the online phase that began with the transcript d, a run of batch number no has sent a message whose step meets P. -/
def SentIn (s : State G) (d : Transcript G) (no : ℕ) (P : Step → Prop) : Prop := ∃ a ∈ s.runs, a.own.1 = no ∧ a.transcript.task = d.task ∧
  d.past <:+ a.transcript.past ∧ ∃ e ∈ a.log, P e.1.step
/-- Under the secrets σ, the cells that the test value v admits hold the mask of attempt τ. -/
def Accepted (r : Row) (σ : OutputShares) (τ : ℕ) (v : Moulin.Fp) : Prop := ∑ j ∈ range 120 with Admitted r v j, (σ (.noise τ) (1 + j)).1 = 1
/-- The true test value of attempt τ under the challenge c. The masked key is the key less its mask. -/
def trueValue (t : Task G) (c : Shared.Gauss.Chal) (τ : ℕ) (σ : OutputShares) : Moulin.Fp :=
  testShare t (fun k => (cut (2816, 0) (σ .key - σ .keyMask) k).1) c τ σ
/-- Attempt x.2 of batch x.1 is released in the phase that began with d. The honest parties hold the points o in this batch. -/
def Released (s : State G) (d : Transcript G) (x : ℕ × ℕ) : Prop := d.task matches .batch .. ∧ ∃ o : Party G → OutputShares,
  (∀ j ∈ d.task.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own = (x.1, o j)) ∧ let σ := secretOf d.task.parties d.task.f o
  if (d.past.headD {}).fast then ∃ r₁ r₂ r₃, let last : Transcript G := ⟨d.task, r₃ :: r₂ :: r₁ :: d.past⟩
    (∀ j ∈ d.task.signers \ G.corrupt, (j, last) ∈ s.fast.marks.map (·.1)) ∧
    ∃ c, SentIn s last x.1 (fun y => ∃ cs, y = .testValue cs ∧ cs x.2 = some c) ∧ let v := trueValue d.task c x.2 σ
      SentIn s last x.1 (fun y => ∃ tv, y = .release tv ∧ tv x.2 = some v) ∧ Accepted d.task.row σ x.2 v
  else ∃ v, SentIn s d x.1 (fun y => ∃ tv, y = .accept tv ∧ tv x.2 = some v) ∧ Accepted d.task.row σ x.2 v
/-- The number of attempts released under a key number in signed phases on the message m, or on μ if onMu is set. -/
def releases (onMu : Bool) (s : State G) (keyNo : ℕ) (m mu : Bytes) : ℕ∞ :=
  {x | ∃ y ∈ s.sessions, y.1 = keyNo ∧ (if onMu then y.2.2.2 = mu else y.2.2.1 = m) ∧ s.Signed y.2.1 ∧ Released s y.2.1 x}.encard
/-- The adversary names a stored share by its place in the list. -/
def wins (onMu : Bool) (o : ℕ × Many) (s : State G) : Box.X Bool := s.stored[o.1]?.elim (pure false) fun (_, key, _) => do
  outnumber hash (key.pk (← call (Ora.a key.rho))) (releases onMu s key.keyNo o.2.1) o.2
def forgery (G : Setup) (A : Adversary G (ℕ × Many)) : ℝ := (game (wins false)).chance A

/-! ## The reductions -/
/-- By the simulator's notes, the sums that the coordinator returned for attempt τ are true on w, on v and on the masked gap of v (the MAC gap of w and the
verdicts are not read). Replies count back from the newest: the
sum of round 3, of round 2, of round 1, then the request. -/
def TrueSums (s : State G) (d : Transcript G) (v : ℕ → Option Moulin.Fp) (τ : ℕ) : Prop :=
  let e (k : ℕ) := (d.past.getD k {}).sum - (s.fast.notes.lookup ⟨d.task, d.past.drop (k + 1)⟩).getD 0
  let ts := (d.past.getD 3 {}).request.1; let b := (ts.filter (v · ≠ none)).idxOf τ
  (∀ g < 1536, (e 2 (1536 * ts.idxOf τ + g)).2 = 0) ∧ (e 1 b).1 = 0 ∧ ∀ g < 4, (e 0 (4 * b + g)).1 = 0
/-- The calls of round 3 move to round 4, and only for attempts with true sums. -/
def putOff (s : State G) (d : Transcript G) : Step → Step
  | .accept _ => .other
  | .release v => .accept fun τ => if TrueSums s d v τ then v τ else none
  | x => x
/-- The pad step of the simulator, with these calls, and its hooks. -/
def pad (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : OverIdeal (Vals × State G) := do
  let .batch _ key _ := a.transcript.task | pure (0, s)
  let no := a.own.1; let o := (a.transcript.past.headD {}).request
  let v ← if f.holds (s.last a) ∧ s.Last a then Sim.calls a.transcript.task.row key no o.1 o.2 (s.secrets a) (putOff s a.transcript f.step) else pure 0
  viaIdeal (State.ideal a f x { s with fast.extra := Function.update s.fast.extra no (s.fast.extra no + v) })
def hooks : Hooks G OverIdeal := { Sim.hooks with pad := pad }
/-- The simulator of `Model/Claims` with this change. It hands on the list under the number of the key. -/
def simulator (G : Setup) : Layer Unit (Move.Reply (G := G)) (ℕ × Many) Unit MoulinMajority.IdealSigner.Call.Reply (ℕ × Many) where
  σ := GameState G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init)
  host x z := lowered (host (mode hooks Sim.firstCommit) x z)
  last o z := pure (z.2.stored[o.1]?.elim (0, [], []) fun y => (y.2.1.keyNo, o.2))
/-- The adversary with the simulator, seen from key number κ. -/
def inner (G : Setup) (κ : ℕ) (A : Adversary G (ℕ × Many)) : MoulinMajority.Strong.Caller := (oneKey G.caps κ).run ((simulator G).run A)
/-- The advantage against ML-DSA-65's own instance of MSIS. -/
def msis (G : Setup) (κ : ℕ) (A : Adversary G (ℕ × Many)) : ℝ := World.rom.msis65 (twin G.caps (inner G κ A))
def loss (G : Setup) (A : Adversary G (ℕ × Many)) (adv : ℕ → ℝ) : ℝ :=
  G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, keyLoss (adv κ) (msis G κ A)
/-- The caps of `MoulinHelped.Classical`. -/
def Classical (G : Setup) (A : Adversary G (ℕ × Many)) (n M : ℕ) : Prop :=
  G.Ok ∧ Clean.Sizes G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Move.isOra (A i) n) ∧ Sends Move.isOra A M
/-- The chance of an input of H that begins with its own value. -/
def fixedPoint (n M : ℕ) : ℝ := (n + 2 ^ 73 * (M + 2)) / 2 ^ 512

/-! ## The claims -/
/-- A win costs a win against the ideal signer with its count of releases. -/
def Simulated : Prop := ∀ (G : Setup) (A : Adversary G (ℕ × Many)), G.Ok →
  (game (wins true)).chance A ≤ checkError G + samplerFactor G * (idealGame G.caps).chance ((simulator G).run A)
/-- A forgery in the sense of `MoulinHelped.forgery` is a win here, as a list of one signature. -/
def asList : Win → ℕ × Many | .forged no m σ => (no, m, [σ]) | _ => (0, [], [])
def Stronger : Prop := ∀ G (A : Adversary G Win), MoulinHelped.forgery G A ≤ forgery G fun i => asList <$> A i
/-- The count is off: over all keys and messages more attempts are released than the least honest signers have spent, or two runs of one
party in one batch hold different points, but for deposits and wide masks, or one attempt is released in two phases. -/
def Miscounted (s : State G) : Prop := (s.attemptsSpent : ℕ∞) < {x | ∃ y ∈ s.sessions, Released s y.2.1 x}.encard ∨
  (∃ a ∈ s.runs, ∃ b ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1 ∧ ∃ x, x ≠ .part ∧ x ≠ .wideMask ∧ a.own.2 x ≠ b.own.2 x) ∨
  ∃ y ∈ s.sessions, ∃ y' ∈ s.sessions, ∃ x, Released s y.2.1 x ∧ Released s y'.2.1 x ∧ (y.1, y.2.1, y.2.2.1) ≠ (y'.1, y'.2.1, y'.2.2.1)
/-- The count cannot be raised, but for the check's error. -/
def Bounded : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok →
  (game fun _ s => pure (decide (Miscounted s))).chance A ≤ checkError G
/-- The count of releases in phases of four rounds alone, and the win against it. -/
def shortReleases (s : State G) (keyNo : ℕ) (m : Bytes) : ℕ∞ :=
  {x | ∃ y ∈ s.sessions, y.1 = keyNo ∧ y.2.2.1 = m ∧ (y.2.1.past.headD {}).fast ∧ s.Signed y.2.1 ∧ Released s y.2.1 x}.encard
def shortWins (o : ℕ × Many) (s : State G) : Box.X Bool := s.stored[o.1]?.elim (pure false) fun (_, key, _) => do
  outnumber hash (key.pk (← call (Ora.a key.rho))) (fun _ => shortReleases s key.keyNo o.2.1) o.2
/-- Where no phase of six rounds is begun under any key, the bounds hold against that count. -/
def ShortAlone : Prop := ∀ (G : Setup) (A : Adversary G (ℕ × Many)), G.Ok → (∀ i, Law.Calls (· matches .online (.sign ..)) (A i) 0) →
  (game shortWins).chance A ≤ forgery G A
/-- From key-only forgery of stock ML-DSA-65 with t shown, and from its MSIS instance. -/
def Unforgeable : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G A (fun κ => World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ A)) + fixedPoint n M) + collision n M
/-- From EUF-CMA of the stock signer with the standard's public key, as in `MoulinHelped.UnforgeableFromStock`, and from MSIS. -/
def UnforgeableFromStock : Prop := ∀ G A n M, Classical G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  forgery G A ≤ loss G A (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38)
    (LowBits.silent .rom (MoulinMajority.Strong.forger G.caps (inner G κ A)))) + 1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, Classical G A n M → let B κ := MoulinMajority.Strong.forger G.caps (inner G κ A)
  forgery G A ≤ loss G A (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + fixedPoint n M) + collision n M
/-- Against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ A.shadow)) +
    v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The same from ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. The step from the forger to MLWE and SelfTargetMSIS has no
circuit here, so these two advantages stay at the shadow. -/
def UnforgeableQuantumFromLattices : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  let B κ := MoulinMajority.Strong.forger G.caps (inner G κ A.shadow)
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- Each solver is the run of one layer, which answers an oracle call by a value or by one call. The forger has written at most one point
for each attempt, and the solver for MSIS writes none. So around a quantum adversary each is a quantum algorithm.
At 2^64 attempts and 2^90 moves each makes under 2^111 calls of its own. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) κ, let C := G.caps; let own := MoulinMajority.Strong.Ideal.own C (2 ^ 20)
  (∃ ans, Hop.Growing ((simulator G).comp (MoulinMajority.Strong.Ideal.forging C κ)) Move.isOra (fun _ => true) (fun A => MoulinMajority.Strong.forger C (inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (fun _ d => {y | d.2.2.2 y ≠ none}.encard ≤ C.opens) ans MoulinMajority.KeyOnly.kinds 1 own 1) ∧
  (∃ ans, Hop.Growing ((simulator G).comp (MoulinMajority.Strong.Ideal.twinning C κ)) Move.isOra (fun _ => true) (fun A => twin C (inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.2.set)) (fun _ d => d.2.2.2 = fun _ => none) ans MoulinMajority.KeyOnly.kinds 1 own 1) ∧
  (C.opens ≤ 2 ^ 64 → ∀ N ≤ 2 ^ 90, own N < 2 ^ 111)
end MoulinHelped.Strong
