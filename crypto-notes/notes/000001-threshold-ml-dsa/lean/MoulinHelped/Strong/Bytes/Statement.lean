import MoulinHelped.Strong.Statement
import MoulinHelped.Model.Bytes.CleanBound
/-! # Helped Moulin: strong unforgeability on bytes

The game is that of `Model/Bytes/Game`, over ML-KEM and hash functions, with the win of `Strong/Statement`. The bound is the one over ideal
channels, for the adversary behind the wire layer, with the terms of `Model/Bytes/CleanBound` for ML-KEM and the hash functions.

The model is that of `MoulinHelped.OnBytes.unforgeable`: at most f static corruptions in each committee, with f < T and 2f < N, hashes and PRF as random oracles
independent of ML-KEM, no sealed layer, and bytes on the channels alone, so that signatures stay decoded triples. The bound rests on key-only
forgery with all of t shown, or MLWE and SelfTargetMSIS, on MSIS for ML-DSA-65, and on IND-CCA of ML-KEM. The number k.m caps the
ciphertexts in all. The terms for failed and equal ciphertexts grow with k.m times the number of hosts, which no cap bounds here. The value
c = 2n + 2^43 (M + 2) counts the calls of the adversary and of honest parties. The error of 2^-169 a run is about 2^-98 at 2^64 batches
of 128 parties and 2^-79 at 2^90 runs. The bound says nothing below that, nor from about 2^252 classical calls on. Quantum calls add about 16 d n/2^256 under square roots, which is void from
d n = 2^252 on, and from 2^250 calls at depth 1. The terms of the keys end the bound sooner. By the linear rule of security/margins.md, a heuristic, their sum over 2^23 keys is void from about 2^159 classical calls in gates and 2^152 at the core-SVP estimates, at two calls for each, from 2^135 calls in superposition at the quantum ones, at four for each, and by a search among challenges once d n reaches about 2^196. These figures leave out the work on streams and tables. `Strong/Algorithms` prices the solvers' own calls. The pads of the deposit and of a four-round phase read the contexts of the
specification. The count takes an attempt whose sum of round 3 alone was false, as over ideal channels.
The adversary picks the kind of each phase, so a key has only the excuse of six rounds, the first honest share of b, whatever four rounds
would give.

No claim here counts the calls of the solvers around an adversary on bytes or makes them quantum algorithms, so the quantum claim
bounds their advantages at the shadow. `Strong/Algorithms` names circuits for the forger, the solver for MSIS and the solver against ML-KEM,
and none for the step from the forger to MLWE and SelfTargetMSIS. The solver for ML-KEM runs the verdict on the whole list, at four calls for each signature,
which that folder counts for lists of bounded length. No run on bytes is shown to reach a release. -/
noncomputable section
namespace MoulinHelped.Strong.OnBytes
open MoulinMajority.Strong (Many)
open Common CleanOnBytes
variable {G : Setup}

/-- The two endings: key-only forgery with t shown, or MLWE and SelfTargetMSIS. -/
def endings : List (Ladder.KeyOnly .rom → ℝ) := [World.rom.nma65 true, fun B =>
  World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B)]
/-- The map f bounds a win from the bound over ideal channels plus the terms of ML-KEM. The value e is the chance of an input of H that
begins with its own value. -/
def Under (k : Kit G) (A : ByteAdversary G (ℕ × Many)) (e : ℝ) (f : ℝ → ℝ) : Prop := let B := reduced (k := k) A
  ∀ adv ∈ endings, (onBytes k (wins false)).chance A ≤ f (loss G B (fun κ => adv (MoulinMajority.Strong.forger G.caps (inner G κ B)) + e) +
    ManyKeys.kemTerms' (k := k) (wins false) A)
/-- A cap on the forger's own oracle calls in the term e, as twice a product of loose caps: 2^30 moves for each message, 2^73 calls for each move. -/
def forgerCalls (M : ℕ) : ℕ := 2 ^ 104 * (M + 2)
/-- A classical adversary with n oracle calls and M messages. -/
def AgainstClassical : Prop := ∀ (G : Setup) (k : Kit G) (M n : ℕ) (A : ByteAdversary G (ℕ × Many)), k.Ok → Clean.Sizes G M → n ≤ 2 ^ 258 →
  (∀ i, Law.Calls ByteMove.isOra (A i) n) → Common.Sends ByteMove.isOra A M → let c : ℝ := 2 * n + own M
  Under k A ((2 * n + forgerCalls M) / 2 ^ 512) fun x => x + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512
/-- An adversary with n calls in superposition, in d layers, and h classical calls. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (k : Kit G) (M n d h : ℕ)
  (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) ByteMove.Reply (ℕ × Many)),
  k.Ok → Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps ByteMove.isOra 1 n d h → Common.Sends ByteMove.isOra A.shadow M →
  let c : ℝ := 2 * h + own M; let y := 4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own M / 2 ^ 512)
  Under k A.shadow ((√((2 * h + forgerCalls M) / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) fun x =>
    (y + √(x + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2
/-- The cap on the count holds on bytes, with the terms of the step to ideal channels. The solver against ML-KEM
decides `Miscounted` in its last step, which is written as a search over transcripts and maps. `Algorithms.OnTheWire` gives its
circuit, and no claim counts its work. -/
def Bounded : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (A : ByteAdversary G α) (n M : ℕ), k.Ok →
  (∀ i, Law.Calls ByteMove.isOra (A i) n) → Common.Sends ByteMove.isOra A M → ∃ x ≤ checkError G,
    ManyKeys.Close' (k := k) (fun _ s => pure (@decide (Miscounted s) (Classical.dec _))) (Gains.counted n) M A x
end MoulinHelped.Strong.OnBytes
