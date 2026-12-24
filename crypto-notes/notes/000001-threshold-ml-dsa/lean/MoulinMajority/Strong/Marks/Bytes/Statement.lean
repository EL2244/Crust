import MoulinMajority.Strong.Marks.Statement
import MoulinMajority.Strong.Bytes.Statement
/-! # Strong unforgeability by marks, on bytes

The game is that of `Model/Bytes/Game`, over ML-KEM and hash functions, with the win of `Strong/Marks/Statement`. The bound is the one over ideal
channels, for the adversary behind the wire layer, with the terms of `Model/Bytes/CleanBound` for ML-KEM and the hash functions.
Model and limits are those of `Strong/Bytes/Statement`. The verdict, which the solver for ML-KEM runs, recomputes each pick from the true
commitment, at 1,024 calls for each honest run that opened one. No claim equates these picks with those that honest parties hold.
`Marks/Counts` has the step from the count to marks, on bytes for classical adversaries. -/
noncomputable section
namespace MoulinMajority.Strong.Marks.OnBytes
open Common CleanOnBytes
open MoulinMajority.Strong.OnBytes (forgerCalls endings)
variable {G : Setup}

/-- The map f bounds a win from the bound over ideal channels plus the terms of ML-KEM. The value e is the chance of an input of H that
begins with its own value. -/
def Under (k : Kit G) (A : ByteAdversary G (ℕ × Many)) (e : ℝ) (f : ℝ → ℝ) : Prop := let B := reduced (k := k) A
  ∀ adv ∈ endings, (onBytes k (wins false)).chance A ≤ f (loss G B (fun κ => adv (forger G.caps (inner G κ B)) + e) +
    ManyKeys.kemTerms' (k := k) (wins false) A)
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
    (y + √(x + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2
end MoulinMajority.Strong.Marks.OnBytes
