import Graupel.Statement.IdealKeygen.Written
import Graupel.IdealKeygen.Refused.Statement
/-! # Graupel after the ideal key generation, at the opening, on tied seeds and from one coin: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together with the corrupt
parties. Here the goal is read on the log in which each command to reshare names, as its old committee, one with no
party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born and its
first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of the game
as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state and
makes one call for each call. No witness in this folder plays the loss or a win of the stricter game.

The swap passes the choice and the change on. Its counts are in Graupel.IdealKeygen.Refused.carries and lifts, and
beside the coin in Carries and Lifts below. Carries serves each classical bound on the three games, the bound on tied
seeds among them, and with the lifts it serves the quantum bounds. No claim here covers the strong forms. The games
across resharing are in Graupel/Reshare/Refused. -/
noncomputable section
namespace Graupel.IdealKeygen.Counts.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Test)
open Graupel.IdealKeygen.Refused (swap)
open Graupel.IdealKeygen.Written (Coin Count keysAt ora recoined clash)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- Opened.forge, with the goal read on the voided log. -/
def atOpening (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C fun _ _ _ _ _ => True) (false, (false, y.2), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (goal F T N .opened).voided r.1 r.2.2.1.2.2
/-- forgeTied, with the goal read on the voided log. -/
def onTied (seeds : Key → PMF Key) (test : Test E) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← tiedKeys seeds; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let s (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let r ← (A (hide (κ.table, fun i => if i ∈ C then some (s i) else none))).serve (answer F T N C test)
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (Graupel.Release.goal F T N r.2.2.2).voided r.1 r.2.2.1.2.2
/-- Written.forge, with the goal read on the voided log. -/
def fromCoin {Ω : Type} (coin : Coin Ω) (count : Count) (A : Written.Adversary F T N Ω) : ℝ := (Env.random Cell.dist).Pr do
  let ω ← sample coin.law; let κ ← (keysAt (coin.rho ω) (coin.seed ω)).via ora
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let s (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let r ← (A (ω, hide (κ.table, fun i => if i ∈ C then some (s i) else none))).serve (Written.answer F T N C count)
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> ((count.goal F T N r.2.2.2).voided r.1 r.2.2.1.2.2).via ora
/-- The adversary behind the swap, where it is also shown the coin. -/
def swapped {Ω : Type} (A : Written.Adversary F T N Ω) : Written.Adversary F T N Ω :=
  (swapBy (swapBeside (swapBeside voidMove))).run A
/-- The bound of Graupel.unforgeable_at_opening_after_ideal_keygen. -/
def AtOpening : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → let B := (swap F T N).run A
  atOpening F T N C A ≤ bound (calls qH M) ε (Opened.outer F T N C B) (Opened.machinery F T N C B) (Opened.core F T N C B)
/-- The bound of Graupel.unforgeable_from_one_coin. -/
def FromOneCoin : Prop := ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω
  (coin : Coin Ω) (A : Written.Adversary F T N Ω) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  let B := recoined coin F T N (swapped F T N A)
  fromCoin F T N C coin count A ≤ coin.distance +
    bound (calls qH M) ε (clash F T N C B) (count.machinery F T N C B) (count.core F T N C B)
/-- The bound of Graupel.quantum_unforgeable_from_one_coin. -/
def QuantumFromOneCoin : Prop := ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω
  (coin : Coin Ω) (B : Tied.Attacker F T N (Ω × Given E)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  Blind E → B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A : Adversary F T N := (Written.quantum coin F T N (B.inside (swapBy (swapBeside (swapBeside voidMove))))).shadow
  fromCoin F T N C coin count B.shadow ≤ coin.distance +
    quantumBound (d * q + calls (q + h) M) ε (clash F T N C A) (count.machinery F T N C A) (count.core F T N C A)
/-- Beside the coin, a quantum adversary behind the swap keeps its counts, and its shadow has the distribution and the calls
of the swap's run on the shadow. -/
def Lifts : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) Ω (B : Tied.Attacker F T N (Ω × Given E)) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → let B' := B.inside (swapBy (swapBeside (swapBeside voidMove)))
  B'.Caps (isOracle F T N) 1 q d h ∧ (∀ x, Alike (swapped F T N B.shadow x) (B'.shadow x)) ∧
  ((∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → ∀ x, Law.Calls (!isOracle F T N ·) (B'.shadow x) M)
/-- The three stricter chances are the chances behind the swap, which keeps the counts also beside the coin. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (∀ A, atOpening F T N C A = Opened.forge F T N C ((swap F T N).run A) ∧
    ∀ seeds test, onTied F T N C seeds test A = forgeTied seeds F T N C test ((swap F T N).run A)) ∧
  ∀ Ω (A : Written.Adversary F T N Ω),
    (∀ coin count, fromCoin F T N C coin count A = Written.forge coin F T N C count (swapped F T N A)) ∧ ∀ qH M,
    (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
    ∀ x, Law.Calls (isOracle F T N) (swapped F T N A x) qH ∧ Law.Calls (!isOracle F T N ·) (swapped F T N A x) M
/-- The win is stricter: the stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (∀ A, Opened.forge F T N C A ≤ atOpening F T N C A ∧ ∀ seeds test, forgeTied seeds F T N C test A ≤ onTied F T N C seeds test A) ∧
  ∀ Ω (A : Written.Adversary F T N Ω) coin count, Written.forge coin F T N C count A ≤ fromCoin F T N C coin count A
end Graupel.IdealKeygen.Counts.Refused
