import MoulinMajority.Statement
import MoulinMajority.Strong.Ideal.Statement
/-! # Majority Moulin: strong unforgeability, as a count of releases

The game is that of `Model/Game`: ideal channels, static corruption of at most f parties in each committee, plain and packed batches, and the
online phase in six rounds. The adversary now names a message with a list of signatures. It wins if they are distinct, Verify_internal
accepts each, and they outnumber the attempts that were released on this message under this key.

An attempt is released once one honest party has sent its share of the accept bit b, and b = 1. From then on f corrupt shares, if the
adversary holds that many, show the bit, and one honest share of the next round shows z. So a signature is excused also on an attempt
for which no honest party has sent its share of z. A signature is the decoded triple (c̃, z, h), with no quotient. An accepted string has
one encoding (`Fips204.Main.canonical`), and for given z and w₁ one hint at most passes. A release does not fix the triple, since the
adversary adds a part of its choice to the nonce.

This is the one-more form: each release excuses one signature on its message, whatever its c̃. The form by marks, in which a release
excuses only its own c̃, is in `Strong/Marks`. The coordinator chooses how many attempts run, so it can have
releases that end in no signature.

The bounds say nothing below 2^-133 for each key, nor from about 2^256 calls on in the classical claims, or 2^170 classical or sequential
quantum calls in the quantum ones, where the terms for hashes pass 1. The terms of the keys pass 1 sooner, by the estimates below. The solver for MSIS stands behind the step on key generation's masks, which costs the power 4095/4096. Calls are
counted and work is not. Each solver makes at most 2^20 calls of its own for each move, and three more in its last step for each of up to 2^64 + 1 signatures, so 2^110 at 2^90 moves. By the linear rule of security/margins.md, a heuristic, this count alone gives
the terms of 2^23 keys about 2^-50 in gates and 2^-27 at the quantum core-SVP estimates, and their sum is void from about 2^160 and 2^137 calls. A search among challenges, near d n / 2^225 for n calls in d layers, voids it once d n reaches about 2^200, so from 2^100 calls in full depth, or 2^112 for one key. These figures take an indexed table of written points. As written the forger scans up to 2^63 of them at each call of H, which voids its term from about 2^139 calls at one gate a test and 2^100 at the quantum estimate. The solver for MSIS compares the signatures in pairs, where sorting would do. These 2^128 tests give 2^-9 over 2^23 keys at the quantum estimate (code/calc/terms/moulin_strong.py). -/
noncomputable section
namespace MoulinMajority.Strong
open Common Classical Finset Moulin.Proof
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-! ## The game -/
/-- In the online phase that began with the transcript d, attempt x.2 of batch x.1 is released: a run of an honest party has sent its
share of b on the test value v, and on the points o that the honest parties hold in this batch the cells that v admits hold the mask. -/
def Released (s : State G) (d : Transcript G) (x : ℕ × ℕ) : Prop := ∃ a ∈ s.runs, a.own.1 = x.1 ∧ a.transcript.task = d.task ∧
  d.past <:+ a.transcript.past ∧ ∃ e ∈ a.log, ∃ testVal v, e.1.step = .accept testVal ∧ testVal x.2 = some v ∧
    ∃ o : Party G → OutputShares, (∀ j ∈ d.task.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own = (x.1, o j)) ∧
      ∑ j ∈ range 120 with Admitted d.task.row v j, (secretOf d.task.parties d.task.f o (.noise x.2) (1 + j)).1 = 1
/-- The number of attempts released under a key number in signed phases on the message m, or on μ if onMu is set. -/
def releases (onMu : Bool) (s : State G) (keyNo : ℕ) (m mu : Bytes) : ℕ∞ :=
  {x | ∃ y ∈ s.sessions, y.1 = keyNo ∧ (if onMu then y.2.2.2 = mu else y.2.2.1 = m) ∧ s.Signed y.2.1 ∧ Released s y.2.1 x}.encard
/-- The adversary names a stored share by its place in the list. -/
def wins (onMu : Bool) (o : ℕ × Many) (s : State G) : Box.X Bool := s.stored[o.1]?.elim (pure false) fun (_, key, _) => do
  outnumber hash (key.pk (← call (Ora.a key.rho))) (releases onMu s key.keyNo o.2.1) o.2
def forgery (G : Setup) (A : Adversary G (ℕ × Many)) : ℝ := (game (wins false)).chance A

/-! ## The reductions -/
/-- The simulator of `Model/Claims`, which hands on the list under the number of the key. -/
def simulator (G : Setup) : Layer Unit (Move.Reply (G := G)) (ℕ × Many) Unit IdealSigner.Call.Reply (ℕ × Many) :=
  { MoulinMajority.simulator G with last := fun o z => pure (z.2.stored[o.1]?.elim (0, [], []) fun y => (y.2.1.keyNo, o.2)) }
/-- The adversary with the simulator, seen from key number κ. -/
def inner (G : Setup) (κ : ℕ) (A : Adversary G (ℕ × Many)) : Caller := (oneKey G.caps κ).run ((simulator G).run A)
/-- The advantage against ML-DSA-65's own instance of MSIS. -/
def msis (G : Setup) (κ : ℕ) (A : Adversary G (ℕ × Many)) : ℝ := World.rom.msis65 (twin G.caps (inner G κ A))
def loss (G : Setup) (A : Adversary G (ℕ × Many)) (adv : ℕ → ℝ) : ℝ :=
  G.maxRuns / 2 ^ 329 + ∑ κ ∈ range G.maxKeys, keyLoss (adv κ) (msis G κ A)
/-- The caps of `MoulinMajority.Classical`. -/
def Classical (G : Setup) (A : Adversary G (ℕ × Many)) (n M : ℕ) : Prop :=
  G.Ok ∧ Clean.Sizes G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Move.isOra (A i) n) ∧ Sends Move.isOra A M
/-- The chance of an input of H that begins with its own value. -/
def fixedPoint (n M : ℕ) : ℝ := (n + 2 ^ 73 * (M + 2)) / 2 ^ 512

/-! ## The claims -/
/-- A win costs a win against the ideal signer with its own count of releases. -/
def Simulated : Prop := ∀ (G : Setup) (A : Adversary G (ℕ × Many)), G.Ok →
  (game (wins true)).chance A ≤ checkError G + samplerFactor G * (idealGame G.caps).chance ((simulator G).run A)
def asList : Win → ℕ × Many | .forged no m σ => (no, m, [σ]) | _ => (0, [], [])
/-- A forgery in the sense of `MoulinMajority.forgery` is a win here, as a list of one signature. -/
def Stronger : Prop := ∀ G (A : Adversary G Win), MoulinMajority.forgery G A ≤ forgery G fun i => asList <$> A i
/-- The count is off: over all keys and messages more attempts are released than the least honest parties have spent, or two runs of one
party in one batch hold different noise points, or one attempt is released in two phases. -/
def Miscounted (s : State G) : Prop := (s.attemptsSpent : ℕ∞) < {x | ∃ d, Released s d x}.encard ∨
  (∃ a ∈ s.runs, ∃ b ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1 ∧ ∃ τ, a.own.2 (.noise τ) ≠ b.own.2 (.noise τ)) ∨
  ∃ y ∈ s.sessions, ∃ y' ∈ s.sessions, ∃ x, Released s y.2.1 x ∧ Released s y'.2.1 x ∧ (y.1, y.2.1, y.2.2.1) ≠ (y'.1, y'.2.1, y'.2.2.1)
/-- The count cannot be raised, but for the check's error. -/
def Bounded : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok →
  (game fun _ s => pure (decide (Miscounted s))).chance A ≤ G.maxRuns / 2 ^ 329
/-- From key-only forgery of stock ML-DSA-65 with t shown, and from its MSIS instance. -/
def Unforgeable : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G A (fun κ => World.rom.nma65 true (forger G.caps (inner G κ A)) + fixedPoint n M) + collision n M
/-- From EUF-CMA of the stock signer with the standard's public key, as in `MoulinMajority.UnforgeableFromStock`, and from MSIS. -/
def UnforgeableFromStock : Prop := ∀ G A n M, Classical G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  forgery G A ≤ loss G A (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38)
    (LowBits.silent .rom (forger G.caps (inner G κ A)))) + 1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, Classical G A n M → let B κ := forger G.caps (inner G κ A)
  forgery G A ≤ loss G A (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + fixedPoint n M) + collision n M
/-- Against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.nma65 true (forger G.caps (inner G κ A.shadow)) +
    v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The same from ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. The step from the forger to MLWE and SelfTargetMSIS has no
circuit here, so these two advantages stay at the shadow. -/
def UnforgeableQuantumFromLattices : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  let B κ := forger G.caps (inner G κ A.shadow)
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- Each solver is the run of one layer, which answers an oracle call by a value or by one call. The forger has written at most one point
for each attempt, and the solver for MSIS writes none. So around a quantum adversary each is a quantum algorithm.
At 2^64 attempts and 2^90 moves each makes under 2^111 calls of its own. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) κ, let C := G.caps; let own := Ideal.own C (2 ^ 20)
  (∃ ans, Hop.Growing ((simulator G).comp (Ideal.forging C κ)) Move.isOra (fun _ => true) (fun A => forger C (inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (fun _ d => {y | d.2.2.2 y ≠ none}.encard ≤ C.opens) ans KeyOnly.kinds 1 own 1) ∧
  (∃ ans, Hop.Growing ((simulator G).comp (Ideal.twinning C κ)) Move.isOra (fun _ => true) (fun A => twin C (inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.2.set)) (fun _ d => d.2.2.2 = fun _ => none) ans KeyOnly.kinds 1 own 1) ∧
  (C.opens ≤ 2 ^ 64 → ∀ N ≤ 2 ^ 90, own N < 2 ^ 111)
end MoulinMajority.Strong
