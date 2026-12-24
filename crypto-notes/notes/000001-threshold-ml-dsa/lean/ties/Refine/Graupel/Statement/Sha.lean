import Refine.Graupel.Statement.Kmac
/-! # The term on collisions, at SHA3-512

The model's hash is SHA3-512 on labelled strings for well-formed inputs other than blocks (StandardHash in Statement/Hash). The
digest of a block is a call of the circuit, which is not translated. Blocks is the law on it: BlockHash of src/engine.rs, on
words that fix the block. Under this law each pair that the model's reduction returns gives two strings with one SHA3-512, at no
loss. The step reads the strings of two inputs, at most 1,025 for each. The claims are for classical adversaries and one committee. -/
noncomputable section
namespace Refine.Graupel.Sha
open Classical Finset Common Common.Threshold Rust _root_.Graupel MeasureTheory
open Refine.Graupel.Hash (hashInput hashBytes StandardHash standardPrf)
open Fips204.Keccak (sha3)
variable {E : Evaluator}

/-- The chance that B returns two strings with one SHA3-512. -/
def collision (B : Closed (Option (Bytes × Bytes))) : ℝ :=
  odds ((fun o => decide (∃ y ∈ o, y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2)) <$> B)
/-- The string that is hashed for a ciphertext with these halves, and the one for a block. -/
def inner (c : Bytes × Bytes) : Bytes := hashBytes ("graupel/ciphertext", [c.1, c.2])
def outer (l : List (Bytes × Bytes)) (bounds : Bytes) : Bytes :=
  hashBytes ("graupel/ciphertexts", [l.flatMap fun c => sha3 64 (inner c), bounds])
/-- The digest of each block that the evaluator makes is the hash of the hashes of its ciphertexts and of its bounds, and on
one table these words fix the block. -/
structure Blocks (F : Primitives E) where
  words : E.Block → List (Bytes × Bytes)
  bounds : E.Block → Bytes
  short : ∀ T α, let b := E.eval T α
    (words b).length ≤ 2 ^ 10 ∧ (bounds b).length ≤ 2 ^ 24 ∧ ∀ c ∈ words b, c.1.length ≤ 2 ^ 24 ∧ c.2.length ≤ 2 ^ 24
  fixes : ∀ T α α', words (E.eval T α) = words (E.eval T α') → bounds (E.eval T α) = bounds (E.eval T α') →
    E.eval T α = E.eval T α'
  digest : ∀ T α, let b := E.eval T α; F.hash (.block b) = fix 64 (sha3 64 (outer (words b) (bounds b)))
variable {F : Primitives E}
/-- The strings that the crate hashes for an input. -/
def Blocks.strings (W : Blocks F) : HashInput E → List Bytes
  | .block b => outer (W.words b) (W.bounds b) :: (W.words b).map inner
  | x => ((hashInput x).map hashBytes).toList
/-- A collision among the strings of two inputs. -/
def Blocks.find (W : Blocks F) (x : HashInput E × HashInput E) : Option (Bytes × Bytes) :=
  (W.strings x.1 ×ˢ W.strings x.2).find? fun y => y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2
/-- The model's reduction to the hash, followed by this search. -/
def Blocks.finder (W : Blocks F) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) : Closed (Option (Bytes × Bytes)) :=
  (·.bind W.find) <$> (toCollision F T N C).run A ()
/-- For each adversary on the model's game, the term on collisions is at most the chance of a collision of SHA3-512. -/
def Step : Prop := ∀ (E : Evaluator) (F : Primitives E) (W : Blocks F) T N C (A : Adversary F T N), StandardHash F.hash →
  advCollision F T N C A ≤ collision (W.finder T N C A)
/-- The form Kmac.Holds, with SHA3-512 in place of the model's hash. -/
def Holds (chance : (D : Deployment) → Finset Party → D.Attacker → Table' → ℝ)
    (reduction : (D : Deployment) → Finset Party → Adversary D.F D.T D.N → Prog PrfCall PrfCall.Ans Bool)
    (below core : (D : Deployment) → Finset Party → Adversary D.F D.T D.N → ℝ) : Prop :=
  ∀ (D : Deployment) (W : Blocks D.F) L C ε (A : D.Attacker) (qH M : ℕ), StandardHash D.F.hash → D.F.prf = standardPrf →
  2 ^ 23 ≤ L → #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  let B := D.relay A
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, chance D C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤ bound (calls qH M) ε
    (advantage (Kmac.kmacPrf L) (Kmac.teller L (reduction D C B)) + (2 ^ 14 * (M + 2) : ℕ) * (1 / 2 ^ 373) +
      collision (W.finder D.T D.N C B)) (below D C B) (core D C B)
/-- Each bound of Kmac.Joined and Kmac.JoinedWith holds with both symmetric terms at the standards' functions. -/
def Joined : Prop := ∀ chance reduction below core, Kmac.Holds chance reduction below core → Holds chance reduction below core
/-- The premises of Holds are met together at each size, at the error 2 ^ (-130.91), by an evaluator that passes a block on each
table. In the proof the circuit is written in Lean, and the words of a block are its streams. -/
def Met : Prop := ∀ T N, 2 ≤ T ∧ T ≤ N ∧ N ≤ 128 → ∃ D : Deployment, D.T = T ∧ D.N = N ∧ Nonempty (Blocks D.F) ∧
  StandardHash D.F.hash ∧ D.F.prf = standardPrf ∧ D.E.Correct (2 ^ (-130.91 : ℝ)) ∧ ∀ t, ∃ α, D.E.passes (D.E.eval t α)
end Refine.Graupel.Sha
