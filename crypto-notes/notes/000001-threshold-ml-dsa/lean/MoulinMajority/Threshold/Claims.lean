import MoulinMajority.Statement
import MoulinMajority.Threshold.Converse
/-! # The claims in the common threshold game

The scheme, its resource, the limits of this form and the translation `toGame` are in `Threshold/Statement`. The bounds hold at each
level, counted at approval. Level 4 is the strongest. The first bound ends in key-only forgery of ML-DSA-65 with all of t shown.
The caps (`Clean.Sizes`) are 2^23 keys, 2^64 batches, 2^64 attempts and 2^90 moves of `Model/Game`, beside 2^258 calls. The quantum
form charges classical calls at the quantum rate too, in its term for collisions. -/
noncomputable section
namespace MoulinMajority.Threshold
open Common Common.Threshold

/-- A forgery at any level wins the game of `Model/Game`, with no further term. -/
def InOurGame : Prop := ∀ (G : Setup) level A, G.Ok → forgery G level A ≤ MoulinMajority.forgery G ((toGame G).run A)
/-- From key-only forgery of stock ML-DSA-65, for a classical adversary with n calls of the oracles and M other moves. -/
def Unforgeable : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))), G.Ok →
  Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  forgery G level A ≤ loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame G).run A)) + fixedPoint n (5 * (M + 2))) +
    collision n (5 * (M + 2))
/-- The same against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (scheme G)) Threshold.Move.Reply (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 2)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 2) + 2; let v := Gains.quantum n d h
  forgery G level A.shadow ≤ loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame G).run A.shadow)) +
    v.search 1 (4096 * N) (1 / 2 ^ 512)) + v.collide 1 (1024 * N) (1 / 2 ^ 512)
/-- For classical adversaries: from EUF-CMA of the stock signer with the standard's public key, where the reduction first asks for
2^38 signatures and runs a solver of linear inequalities, at a further 2^-199, and from ML-DSA-65's own MLWE and SelfTargetMSIS.
No quantum form of these two is claimed here. -/
def UnforgeableFromStandard : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))),
  G.Ok → Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let B κ := forger G κ ((toGame G).run A); let N := 5 * (M + 2)
  (∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 → forgery G level A ≤ loss G (fun κ => World.rom.euf65 false L
    (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (B κ))) + 1 / 2 ^ 199 + fixedPoint n N) + collision n N) ∧
  forgery G level A ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + fixedPoint n N) + collision n N
/-- The translation makes one call for each call of an oracle, and at most 5 (M + 2) other moves. -/
def Counted : Prop := ∀ (G : Setup) (M n : ℕ) (A : Threshold.Adversary (scheme G) (Forgery (types G))),
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((toGame G).run A i) n) ∧ Sends Move.isOra ((toGame G).run A) (5 * (M + 2))
/-- The forger around the translation is the run of one layer. It makes at most 27,132 calls of its own for each move. Around a
quantum adversary of the usual model it is a quantum algorithm with one call for each of the adversary's, and with two in general.
It uses private random oracles and quantum-accessible memory. Calls are counted, and work is not: the header of the family's
Statement says what the forger draws. -/
def ForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction ((toGame G).comp (KeyOnly.forging G false κ))
  Threshold.Move.isOracle (fun _ => true) (fun A => forger G κ ((toGame G).run A)) (fun s => ((), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
  (fun d => True ∧ Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans KeyOnly.kinds 1 27132 1
end MoulinMajority.Threshold
