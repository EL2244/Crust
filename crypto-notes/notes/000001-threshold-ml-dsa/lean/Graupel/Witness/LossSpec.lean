import Graupel.Statement.Quantum
/-! # Graupel: the size of the bounds for the count at the last message

These bounds carry the factor 2 ^ 1.21 on key-only forgery. The figures take 2 ^ 84 oracle calls, 2 ^ 64 messages, the
evaluator's error 2 ^ (-130.9) of the circuit's noise analysis, and 0 for all other advantages. The chance of key-only
forgery is that of the named forger, whose stated count of hash calls passes 2 ^ 87 at these figures, and 2 ^ 88 in
`WithMsis`. The bits below do not hold this factor of about 9, or 17, on the adversary's calls. A chance of 2 ^ (-128) is a yardstick for the loss: `Searched` sets it beside a plain search and beside the price of lattice attacks, which gives more. -/
noncomputable section
namespace Graupel.Sizes

/-- The classical bound when key-only forgery of ML-DSA-65 has the chance x. -/
def late (x : ℝ) : ℝ := bound (calls (2 ^ 84) (2 ^ 64)) (2 ^ (-130.9 : ℝ)) 0 0 (2 ^ (1.21 : ℝ) * x)
/-- A chance of 2 ^ (-128) loses at most 2.2 bits, against 1.1 for the count at the first online round. At a chance of
2 ^ (-139) the evaluator's error sets the bound. For a quantum adversary with depth times calls plus the classical bound's count up to 2 ^ 90, a chance
of 2 ^ (-128) loses at most 2.2 bits too. -/
def AtLastMessage : Prop := late (2 ^ (-128 : ℝ)) ≤ 2 ^ (-125.8 : ℝ) ∧
  (2 ^ (-130.9 : ℝ) ≤ late (2 ^ (-139 : ℝ)) ∧ late (2 ^ (-139 : ℝ)) ≤ 2 ^ (-130.8 : ℝ)) ∧
  quantumBound (2 ^ 90) (2 ^ (-130.9 : ℝ)) 0 0 (2 ^ (1.21 : ℝ) * 2 ^ (-128 : ℝ)) ≤ 2 ^ (-125.8 : ℝ)
/-- The one-more and strong bounds add MSIS, more calls and, for the strong form, collisions on 48 bytes. With 2 ^ 60
signatures, and with chances of 2 ^ (-128) against MSIS and for key-only forgery, the classical sum loses at most 2.5 bits. -/
def WithMsis : Prop := let n := calls (2 ^ 84 + 7 * 2 ^ 60 + 2 ^ 66) (2 ^ 64)
  2 ^ (-128 : ℝ) + n ^ 2 / 2 ^ 387 + bound n (2 ^ (-130.9 : ℝ)) 0 0 (2 ^ (1.21 : ℝ) * 2 ^ (-128 : ℝ)) ≤ 2 ^ (-125.5 : ℝ)
/-- Across resharing, the bound with LWE, MLWE and SelfTargetMSIS has 76 advantages: 7 outside the power, 67 on the evaluation
and the lock, 60 of them on LWE, and 2 on the key. With each at 2 ^ (-128), the bound at the last message is at most
2 ^ (-121.5), also for a quantum adversary with depth times calls plus the classical bound's count up to 2 ^ 88, where a search for coins among the 2 ^ 38 capsules of proofs/graupel-quantum.md is priced at up to 2 ^ (-128). The terms on LWE lead, and each
must be under about 2 ^ (-137) for their sum to stay below the floor. The one-more and strong bounds for one committee
have 3 advantages outside the power, MSIS among them, and keep the classical figure at their count of calls. -/
def Replaced : Prop := let x : ℝ := 2 ^ (-128 : ℝ); let m := 67 * x + 120 / 769 ^ 768; let c := 2 ^ (1.21 : ℝ) * (2 * x)
  bound (calls (2 ^ 84) (2 ^ 64)) (2 ^ (-130.9 : ℝ)) (7 * x) m c ≤ 2 ^ (-121.5 : ℝ) ∧
  quantumBound (2 ^ 88) (2 ^ (-130.9 : ℝ)) (7 * x) m c ≤ 2 ^ (-121.5 : ℝ) ∧
  let n := calls (2 ^ 84 + 7 * 2 ^ 60 + 2 ^ 66) (2 ^ 64)
  x + n ^ 2 / 2 ^ 387 + bound n (2 ^ (-130.9 : ℝ)) (2 * x) m c ≤ 2 ^ (-121.5 : ℝ)
/-- The term on 48-byte collisions in the quantum strong bound, for q calls in d layers, h classical calls and 2 ^ 64 messages. -/
def collisions (q d h : ℕ) : ℝ := let n := calls (q + (h + 2 ^ 66)) (2 ^ 64); (d * q + n) * n / 2 ^ 379
/-- The term is at most 2 ^ (-121) for 2 ^ 96 calls at depth 2 ^ 64. For 2 ^ 128 calls it lies between 2 ^ (-82) and 2 ^ (-81) at
depth 2 ^ 40, and between 2 ^ (-58) and 2 ^ (-57) at depth 2 ^ 64. It is 1 or more for 2 ^ 126 calls at full depth, and for
2 ^ 189 classical calls. -/
def Collisions : Prop := collisions (2 ^ 96) (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 121 ∧
  (1 / 2 ^ 82 ≤ collisions (2 ^ 128) (2 ^ 40) (2 ^ 64) ∧ collisions (2 ^ 128) (2 ^ 40) (2 ^ 64) ≤ 1 / 2 ^ 81) ∧
  (1 / 2 ^ 58 ≤ collisions (2 ^ 128) (2 ^ 64) (2 ^ 64) ∧ collisions (2 ^ 128) (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 57) ∧
  1 ≤ collisions (2 ^ 126) (2 ^ 126) 0 ∧ 1 ≤ collisions 0 0 (2 ^ 189)
/-- The chances above leave room for a search that fixes a challenge, varies the response and hashes until the challenge comes out. With 2 ^ 84
calls, two a try, its chance is over 2 ^ (-143), and with nine times these calls, the forger's count, under 2 ^ (-139). In superposition it is priced at 4 D over the number of challenges, for depth times
calls D. This is under 2 ^ (-128) at D = 2 ^ 90 and over it at 2 ^ 96. At D = 2 ^ 120 it is under 2 ^ (-103), where the bound is at most 2 ^ (-100.8).
The linear rule of security/margins.md gives lattice attacks 2 ^ 84 / 2 ^ 181 at these calls in the model Core, with no work of the forger counted, and
there the classical bound is at most 2 ^ (-94.8). No claim plays the search. -/
def Searched : Prop := let N : ℝ := Common.Ball.card
  (9 * 2 ^ 83 / N ≤ 1 / 2 ^ 139 ∧ 1 / 2 ^ 143 < 2 ^ 83 / N) ∧ (4 * 2 ^ 90 / N ≤ 1 / 2 ^ 128 ∧ 1 / 2 ^ 128 < 4 * 2 ^ 96 / N) ∧
  (4 * 2 ^ 120 / N ≤ 1 / 2 ^ 103 ∧ quantumBound (2 ^ 120) (2 ^ (-130.9 : ℝ)) 0 0 (2 ^ (1.21 : ℝ) * 2 ^ (-103 : ℝ)) ≤ 2 ^ (-100.8 : ℝ)) ∧
  late (2 ^ (84 - 181 : ℝ)) ≤ 2 ^ (-94.8 : ℝ)
end Graupel.Sizes
