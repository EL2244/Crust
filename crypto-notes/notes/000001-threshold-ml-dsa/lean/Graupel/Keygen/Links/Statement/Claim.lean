import Graupel.Keygen.Links.Statement.Keys
import Graupel.Keygen.Links.Statement.Simulator
import Graupel.Keygen.Whole.Statement.Corollaries
/-! # Graupel with no dealer: rounds 23 to 32 on real messages, over the ideal engine

The part of Game 1 of proofs/graupel-keygen.md that lies in rounds 23 to 32, for one key generation, one committee, static
corruption and a classical adversary. The keys of honest pairs, the three keys of each party's coins and hk are uniform. The engine
is ideal, as in Whole.Statement.Engine, and the limits of Tools, Wire and Whole.Statement.Claim hold here. Made and Own join these
rounds to rounds 0 to 22, and Witness/Spec and CorruptSpec play them.

*Terms.* There are three terms for the PRF under many keys and one for the hash. The guesses cost 2 ^ (-150.4) at 2 ^ 180 calls of G
(computed), where the terms of proofs/graupel-keygen.md give 2 ^ (-153) for this part. G is a random oracle with classical calls. The terms have content only
if the PRF, the hashes, loads and the evaluator are feasible programs, and if the inputs of the PRF and the hash are encoded one to
one. No claim counts work. As written, a call under a key of coins forms about 2 ^ 30 bytes and a call under the key of a pair about
2 ^ 21, and the simulator first draws 128 ^ 2 points (computed). The counts of calls are in these units. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Common.Channels (prfMany)

/-- The game of Host.chance, with its oracles left open. -/
def _root_.Graupel.Keygen.Whole.Host.game {α : Type} (H : Host α) (N : ℕ) (C : Finset Party) (A : H.Adversary) : Prog H.Z H.V Prop := do
  let y ← H.init
  let r ← (A y.1).serve (H.ideal N C) (false, y.2)
  H.last r.1 r.2.2
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
variable {Λ T N C loads F} (A : Adversary Λ T N C loads F)
/-- The real game with the secret streams left open. -/
def opened : Reader Λ Λ.Name Λ.Hist Public.Ans Prop := (wire Λ T N C loads F).game N C A
/-- **The chance that A forges on real messages** under a key that an honest party stored. -/
def forgery : ℝ := keyed (opened A) (.random Public.dist)
/-- The advantages against the PRF and the hash. -/
def keyTerms : ℝ := prfMany (.random Public.dist) Λ.pair (toPair (opened A)) + coinTerms (opened A) (.random Public.dist)
/-- Guessed tags, guessed openings and colliding commitments, for q calls of G and M messages. -/
def guesses (q M : ℕ) : ℝ := 128 * M / 2 ^ 256 + 3 * (q + 256 * M) ^ 2 / 2 ^ 512
/-- The calls of oracles and streams, the calls of G, and all other moves. -/
def isOracle : Call Λ T N F ⊕ Names → Bool | .inl (.inl x) => x.isOracle | .inl (.inr (.inl _)) => true | _ => false
def isHash : Call Λ T N F ⊕ Names → Bool | .inl (.inr (.inr (.inl _))) => true | _ => false
def isMessage (x : Call Λ T N F ⊕ Names) : Bool := !isOracle x && !isHash x
def Counted (qH q M : ℕ) : Prop := Law.Calls isOracle (A ()) qH ∧ Law.Calls isHash (A ()) q ∧ Law.Calls isMessage (A ()) M
abbrev Always (p : ∀ (Λ : Tools) T N C loads (E : Evaluator) (F : Primitives E), Adversary Λ T N C loads F → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Λ T N C loads E F A qH q M, Counted A qH q M → p Λ T N C loads E F A qH q M

/-- **On a random function, a forger on real messages is a forger on ideal channels**, but for the guesses. -/
def OnRandom : Prop := Always fun Λ T N C loads _ F A _ q M => T ≤ N → N ≤ 128 →
  (wire Λ T N C loads F).chance N C A ≤ Whole.forge T N C loads F (simulate T N C F A) + guesses q M
/-- **The same under keys.** -/
def ToIdeal : Prop := Always fun _ T N C loads _ F A _ q M => T ≤ N → N ≤ 128 →
  forgery A ≤ Whole.forge T N C loads F (simulate T N C F A) + guesses q M + keyTerms A
/-- **Calls of the simulator.** It passes each call of an oracle and each message on once, and calls three oracles at most for a
message. So Whole.Costs and Whole.Solvers count the calls of the solvers behind it. -/
def Costs : Prop := Always fun _ T N C loads _ F A qH _ M => Whole.Counted T N C loads F (simulate T N C F A) (qH + 3 * M) M
/-- The solver calls the public oracles k times and its challenge n times at most. -/
def Makes {Q : Type} {R : Q → Type} (p : Prog (Public ⊕ Q) (Two Public.Ans R) Prop) (k n : ℕ) : Prop :=
  Law.Calls Sum.isLeft p k ∧ Law.Calls Sum.isRight p n
/-- **Calls of the solvers for the PRF and the hash.** They run the real game. An order to a party reads 384 streams of pairs and one
of coins at most, and a message costs 8,960 calls of the public oracles at most. -/
def Solvers : Prop := Always fun _ _ _ _ _ _ _ A qH q M => let X := opened A; let k := qH + q + 8960 * M + 4
  Makes (toPair X) k (384 * M) ∧ Makes (toOwn X) k M ∧ Makes (toErrors X) k M ∧ Law.Calls (fun _ => true) (toHash X) k
/-- **Down to the problems of the signing claim**, with the bound of Whole.Unforgeable. -/
def Unforgeable : Prop := Always fun _ T N C loads E F A qH q M => ∀ ε : ℝ, T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let B := untied T N C loads F (simulate T N C F A)
  forgery A ≤ checks (qH + 4 * M) + price (bound (calls (qH + 6 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B)) + guesses q M + keyTerms A
/-- At 2 ^ 180 calls of G and 2 ^ 64 messages the guesses cost less than 2 ^ (-150). -/
def Figure : Prop := ∀ q M : ℕ, q ≤ 2 ^ 180 → M ≤ 2 ^ 64 → guesses q M ≤ 1 / 2 ^ 150
end Graupel.Keygen.Links
