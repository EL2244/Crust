import MoulinHelped.Probed.Model.Game
/-! # Helped Moulin with tests of a verdict: the claims

The game is in `Probed/Model/Game`. The bounds have the terms of `MoulinHelped/Statement` and one more, P / 2^183 for at most P tests. It is
2^-110 at 2^73 tests, passes the 2^-98 of that header from 2^85 tests on, and is 2^-93 at the cap of 2^90 moves. The form for one key and
secrecy from MLWE and SelfTargetMSIS are not stated here. No claim here covers copies of a process.

All that the headers of `MoulinHelped/Statement`, `Model/Game`, `Model/Claims` and `Model/Party` list as ideal or left out holds here: static
corruption, ideal channels, random oracles, no erasure, no sealed layer, values of any length, and a cap on runs in the loss that no
premise bounds. Calls are counted, and work is not. The forger draws tables of streams for
all parties of the game, whose number has no cap: about 670 MB for each ordered pair and table, with two tables in a session that commits.
`Probed/Light` has the forger and the finder over the light simulator, which draws for the parties of a session, and at an abort for each other party.
The forger and the finder of keys are shown to be algorithms. The step that signs with a found key is not. -/
open Common MoulinMajority MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.Probed
open Finset MoulinHelped.KeyOnly

/-- The chance of a forgery. -/
def forgery (G : Setup) (A : Adversary G Win) : ℝ := (gameProbed (stock false false)).chance A
/-- The adversary makes at most P tests. -/
def Tests {G : Setup} (A : Adversary G Win) (P : ℕ) : Prop := ∀ i, Law.Calls Move.isPeek (A i) P
/-- From key-only forgery of stock ML-DSA-65, with t shown. -/
def Unforgeable : Prop := ∀ G A n M P, Classical G A n M → Tests A P →
  forgery G A ≤ P / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerProbed G κ A) + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M P, Classical G A n M → Tests A P →
  forgery G A ≤ P / 2 ^ 183 + loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerProbed G κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerProbed G κ A)) + fixedPoint n M) + collision n M
/-- From EUF-CMA of the stock signer with at most L passes of its loop. The reduction first asks for 2^38 signatures and finds t₀ with any
solver S of linear inequalities, whose work is not counted. -/
def UnforgeableFromStock : Prop := ∀ G A n M P, Classical G A n M → Tests A P → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  forgery G A ≤ P / 2 ^ 183 + loss G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerProbed G κ A))) +
    1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- Against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M P : ℕ), G.Ok →
  Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → Tests A.shadow P → let v := Gains.quantum n d h
  forgery G A.shadow ≤ P / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerProbed G κ A.shadow) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The forger is the run of one layer, with the calls that `MoulinHelped/Statement` gives for the game without tests. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction (forgingProbed G false κ) Move.isOra (fun _ => true)
  (forgerProbed G κ) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans kinds 1 4522 1
/-- The finder of keys as one layer. -/
def finding (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedProbed G all).comp ((Reduction.oneKey C κ).comp ((Reduction.keyFree C).comp
    (solver C fun o s => open Classical in (o.2.find? (Moulin.Proof.Box.Finds s.A s.T ·)).getD 0)))
/-- The same holds for the forger where keys and shares count, and for the finder of keys. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) all κ,
  (∃ ans, Hop.Reduction (forgingProbed G all κ) Move.isOra (fun _ => true) (fun A => KeyOnly.forger G.caps (innerProbed G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans kinds 1 4522 1) ∧
  ∃ ans, Hop.Reduction (finding G all κ) Move.isOra (fun _ => true) (fun A => KeyOnly.finder G.caps (innerProbed G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written G.caps ·.2.2.2) ans kinds 1 4522 1
/-- Secrecy from key-only forgery alone: the adversary forges, or outputs a key or the share of an honest party. The second reduction
finds a key among its outputs and signs a random message with it. -/
def SecretFromKeyOnly : Prop := ∀ G A n M P pre, Classical G A n M → Tests A P → (gameProbed (stock true false)).chance A ≤
  P / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (KeyOnly.forger G.caps (innerProbed G true κ A)) + (World.rom.nma65 true
    (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (innerProbed G true κ A) (k.1.2, k.2)) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- All forms of a win, with key recovery, against a classical adversary with n calls of the oracles. -/
def AgainstClassical : Prop := ∀ (G : Setup) (M n P : ℕ) (A : Adversary G Win), Classical G A n M → Tests A P →
  WinsTested G A P (fixedPoint n M) (collision n M)
/-- The same against calls in superposition. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (M n d h P : ℕ) (A : Quantum.Attacker Unit (Move G) Move.Reply Win), G.Ok → Sizes G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Common.Sends Move.isOra A.shadow M → Tests A.shadow P →
  WinsTested G A.shadow P ((Gains.quantum n d h).search 1 (4096 * (M + 2)) (1 / 2 ^ 512))
    ((Gains.quantum n d h).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
/-- Each move but peek has the answer of Model/Game. -/
def SameBeside : Prop := ∀ (G : Setup) (x : Move G) z, (∀ c r, x ≠ .online (.peek c r)) →
  coreProbed x z = host (mode realHooks fun _ _ _ => pure 0) x z
/-- The program makes no test on any path. -/
def NoPeek {G : Setup} {α : Type} : Prog (Move G) Move.Reply α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, NoPeek (k b)
  | .ask x k => Move.isPeek x = false ∧ ∀ r, NoPeek (k r)
/-- Such an adversary has the same chance in both games, so the controls of the game without tests carry over. -/
def SameChance : Prop := ∀ (G : Setup) (α : Type) (last : α → State G → Moulin.Proof.Box.X Bool) (A : Adversary G α), NoPeek (A ()) →
  (gameProbed last).chance A = (game last).chance A

/-! ## The move tests the verdict -/
variable {G : Setup}
/-- No step is commit. -/
def NoCommit : PostCommit G Unit → Prop
  | .send f k => ¬ f.step matches .commit ∧ ∀ r l, NoCommit (k r l)
  | .ask _ k => ∀ y, NoCommit (k y)
  | _ => True
/-- P holds of the steps that wait after message number n, counted from 0. -/
def After (P : (Broadcast G → (Party G → Vals) → PostCommit G Unit) → Prop) : PostCommit G Unit → ℕ → Prop
  | .ask _ k, n => ∀ y, After P (k y) n
  | .send _ k, 0 => P k
  | .send _ k, n + 1 => ∀ r l, After P (k r l) n
  | _, _ => True
/-- On each padded message some reply passes and some reply fails. -/
def Splits (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) : Prop := ∀ v : Vals,
  (∃ r f k', k r 0 = .send f k' ∧ f.holds v) ∧ ∃ r f k', k r 0 = .send f k' ∧ ¬ f.holds v
open Classical in
/-- The move makes the test that the next step makes on the same reply: it answers commit where that step sends zeros and keeps no
message, and the step where that step keeps one more message. No step of four rounds is commit, and after round 3 the test can pass and can fail. -/
def TestIsVerdict : Prop := ∀ G : Setup, (∀ (s : State G) c r x a k f k', s.runs[c]? = some a → s.fast.waits.lookup c = some k → k r 0 = .send f k' →
    let pass := f.holds (s.last { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    State.answerProbed realHooks (.peek c r) s = pure (if pass then f.step else .commit, s) ∧
    (¬ pass → Leaves (fun y => y.1 = .sent { sum := 0 } ∧ y.2.fast.marks = s.fast.marks) (State.answer realHooks (.fastNext c r x) s)) ∧
    (pass → Leaves (fun y => y.2.fast.marks.length = s.fast.marks.length + 1) (State.answer realHooks (.fastNext c r x) s))) ∧
  ∀ (t : Task G) i p ts m, NoCommit (fastSigning t i p ts m) ∧ (i ∈ t.signers → After Splits (fastSigning t i p ts m) 2)
end MoulinHelped.Probed
