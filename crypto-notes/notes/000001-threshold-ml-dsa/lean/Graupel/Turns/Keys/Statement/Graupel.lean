import Graupel.Statement.IdealKeygen.Corollaries
import Graupel.Statement.Tamper.Corollaries
import Graupel.Turns.Keys.Statement.Stages
import Graupel.Turns.Request.Statement.Scheme
/-! # After key generation: Graupel itself, and Graupel with the response on request

The first claim ties the game with stages to the two games that it joins. The other claims carry the bounds of these games
over to Graupel on request, by the relay of Graupel/Turns/Request/Statement/Rule. They have the terms, premises and limits
of Graupel/Statement/Tamper/Release/Claim and Graupel/Statement/IdealKeygen/Claim.

A message counts as signed at one of three moments. All honest signers have sent their locks for one attempt on the same
inputs and pad inputs. Or this attempt has also passed, with the true value and an accepting bit, read from the ciphertexts
under the opening key. Or it has passed with both read in the clear, which costs ε once more. No claim counts at the
release of a share of z. No claim here takes the step to a real key generation. The factor 2 ^ 1.21 falls on the whole term for the key. With all advantages at
zero, ε = 2 ^ (-130.91), 2 ^ 64 messages and the count on ciphertexts, the bound is 2 ^ (-125.86) at
2 ^ 128 oracle calls, and the quantum bound is 2 ^ (-123.85) at q = d = 2 ^ 64 (computed). -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Named)
open Graupel.Tamper.Release (Test entries)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The counts and the terms -/
/-- The three moments: the locks are sent, the attempt has passed on ciphertexts, or it has passed in the clear. -/
inductive Count | answered | passed | clear
def Count.test : Count → Test E
  | answered => Tamper.Release.Answered | passed => Tamper.Release.Opens | clear => Tamper.Release.Clear
/-- The term on the evaluator's error. -/
def Count.error (ε : ℝ) : Count → ℝ | clear => 2 * ε | _ => ε
/-- The terms for the key in a classical bound: the forger's chance, MLWE and SelfTargetMSIS, or EUF-CMA of the stock signer. -/
def classicalTerms : Set (Ladder.KeyOnly .rom → ℝ) :=
  keyTerms ∪ {y | ∃ passes pre S, 814 ≤ passes ∧ passes ≤ 2 ^ 64 ∧ y = advStock passes pre S}

/-! ## Graupel -/
def graupel : Dealt (scheme F T N) Change where
  dist := Oracle.dist
  deal := (fun y => (y.1, y.2, ())) <$> Tamper.dealer F T N
  secrets f s := { s with secrets := f s.secrets }
  base := id
  change d κ i := d.state F T N C (ringElement κ.ok) i
abbrev Forger := Player o (scheme F T N) Change (Forgery types)
abbrev Attacker := Quantum.Attacker (Given E) _ (Reply o (Moves F T N) Change) (Forgery types)
/-- The chance of a forgery on a message with no attempt that meets the test. -/
def forge (test : Test E) : Forger F T N o → ℝ :=
  (graupel F T N C).chance o C (model F T N) (entries F T N test) (Release.goal F T N)
/-- This code gets the dealer's whole view. It holds the halves c0 back until the caller makes its empty choice. -/
def reveal : Quantum.Code (Given E) (Reply .dealer (Moves F T N) Change) α (Given E) (Named (Moves F T N) Change) α where
  σ := Option Halves
  first y := pure (IdealKeygen.hide y, some (y.1.bodiesSk, y.1.bodiesOk))
  host
    | .inl x, s => if s.isNone ∨ onBelow Move.isOracle x then (·, s) <$> call x else pure (IdealKeygen.refusal F T N x, s)
    | .inr _, s => pure (s, none)
  last a _ := pure a
/-- This code makes the empty choice at once, and gives the caller the whole view with the hash of the table as the handle. -/
def asking : Quantum.Code (Given E) (Named (Moves F T N) Change) α (Given E) (Reply .dealer (Moves F T N) Change) α where
  σ := Unit
  first y := (fun b => let t := IdealKeygen.fill (b.getD 0) y.1
    ((t, fun i => (y.2 i).map fun s => { s with secrets := { s.secrets with
      table := t, handle := F.hash (.sharing t.toPublished T N) } }), ())) <$> call (Sum.inr ())
  host x s := (·, s) <$> call (Sum.inl x)
  last a _ := pure a
/-- After the ideal key generation the game is that of IdealKeygen/Game. With the dealer it is that of Tamper/Release/Game,
in both directions, and reveal adds no call, also around a quantum program. -/
def Agrees : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test,
  (∀ A, forge F T N .ideal C test A = IdealKeygen.forge F T N C test A) ∧
  (∀ A, forge F T N .dealer C test A = Tamper.Release.forge F T N C test ((reveal F T N).run A)) ∧
  (∀ A, forge F T N .dealer C test ((asking F T N).run A) = Tamper.Release.forge F T N C test A) ∧
  (∀ (A : Forger F T N .dealer) qH M, Bounded .dealer A qH M → Tamper.Bounded F T N ((reveal F T N).run A) qH M) ∧
  ∀ (B : Attacker F T N .dealer) q d h, B.Caps (isOracle .dealer) 1 q d h →
    (B.inside (reveal F T N)).Caps (Tamper.isOracle F T N) 1 q d h ∧ ∀ M, (∀ i, Law.Calls (!isOracle .dealer ·) (B.shadow i) M) →
      ∀ i, Law.Calls (!Tamper.isOracle F T N ·) ((B.inside (reveal F T N)).shadow i) M
/-- An adversary in the earlier game for the origin, at which the terms of the bounds are read. -/
abbrev Earlier : Origin → Type 1 | .dealer => Tamper.Adversary F T N | .ideal => IdealKeygen.Adversary F T N
/-- The one that stands for A, and the classical shadow of the one that stands for a quantum program. -/
def earlier : (o : Origin) → Forger F T N o → Earlier F T N o | .dealer, A => (reveal F T N).run A | .ideal, A => A
def shadow : (o : Origin) → Attacker F T N o → Earlier F T N o
  | .dealer, B => (B.inside (reveal F T N)).shadow | .ideal, B => B.shadow
/-- The terms on the PRF and the hash. -/
def outer : (o : Origin) → Earlier F T N o → ℝ
  | .dealer, A => Tamper.Release.outer F T N C A
  | .ideal, A => IdealKeygen.outer F T N C A
/-- The terms on the opening key, circular security and the lock, and x at the reduction to the generator. -/
def machinery (x : Generator.Blocks.Teller → ℝ) : (o : Origin) → Earlier F T N o → ℝ
  | .dealer, A => Tamper.Count.staying F T N C A .released + x ((Tamper.Release.Solver.generator F T N C).run A ())
  | .ideal, A => IdealKeygen.staying F T N C A + x ((IdealKeygen.Solver.generator F T N C).run A ())
/-- The term y at the key-only forger, with its factor. -/
def core (y : Ladder.KeyOnly .rom → ℝ) : (o : Origin) → Earlier F T N o → ℝ
  | .dealer, A => 2 ^ (1.21 : ℝ) * y ((Tamper.Release.Solver.forger F T N C).run A)
  | .ideal, A => 2 ^ (1.21 : ℝ) * y ((IdealKeygen.Solver.forger F T N C).run A)

/-! ## The response on request -/
namespace OnRequest
open Graupel.OnRequest (rule)
abbrev Forger := Player o (rule F T N).scheme Change (Forgery types)
/-- The chance of a forgery on request. The locks stand for Graupel's last message. -/
def forge (test : Test E) : Forger F T N o → ℝ := ((graupel F T N C).held (rule F T N)).chance o C (Graupel.OnRequest.model F T N)
  (Noting.held (rule F T N) (entries F T N test)) fun l => (rule F T N).goal (Release.goal F T N l)
abbrev relay := Keys.relay (graupel F T N C) o (rule F T N) (α := Forgery types)
/-- The relay forges against Graupel with the chance of A, with no more oracle calls or messages. Requests for a share and
orders cost it no message. -/
def Relays : Prop := ∀ (E : Evaluator) (F : Primitives E) T N o C (A : Forger F T N o),
  (∀ test, forge F T N o C test A = Keys.forge F T N o C test ((relay F T N o C).run A)) ∧
  ∀ qH M, BoundedHeld o _ A qH M → Bounded o ((relay F T N o C).run A) qH M
/-- The classical bound at each count, read at the relay. -/
def Unforgeable : Prop := ∀ (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Forger F T N o) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → o.Correct E ε → BoundedHeld o _ A qH M → let A' := earlier F T N o ((relay F T N o C).run A)
  forge F T N o C c.test A ≤ bound (calls qH M) (c.error ε) (outer F T N C o A') (machinery F T N C x o A') (core F T N C y o A')
/-- The same in the quantum random oracle model, for q calls in superposition in d layers, h classical oracle calls and M
messages. The terms are read at the shadow of the quantum program that runs B under the relay, within the same caps and the
same count of messages. -/
def QuantumUnforgeable : Prop := ∀ (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker _ _ (Reply o (Move.Reply (S := (rule F T N).scheme)) Change) (Forgery types)) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → o.Correct E ε → B.Caps (isOracle o) 1 q d h →
  (∀ i, Law.Calls (Sum.elim (Sum.elim (rule F T N).isMessage fun _ => true) fun _ => true) (B.shadow i) M) →
  let B' := B.inside (relay F T N o C); let A' := shadow F T N o B'
  (B'.Caps (isOracle o) 1 q d h ∧ ∀ i, Law.Calls (!isOracle o ·) (B'.shadow i) M) ∧ forge F T N o C c.test B.shadow ≤ quantumBound (d * q + calls (q + h) M) (c.error ε)
    (outer F T N C o A') (machinery F T N C x o A') (core F T N C y o A')
end OnRequest
end Graupel.Turns.Keys
