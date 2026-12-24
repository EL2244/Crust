import MoulinMajority.Model.Bytes.MixedQueries
import MoulinHelped.Model.Bytes.ManyKeys
import MoulinHelped.Model.KeyOnly
/-! The plain bound on bytes. The terms of ML-KEM and of the hash functions stand in their counts. -/
open MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.CleanOnBytes
open Shared.Games Moulin.Proof Common
open Common (Sends)
open Moulin.Proof.Box (X)
variable {G : Setup}

/-- The oracle calls of honest parties and of the reduction, for `M` messages. -/
def own (M : ℕ) : ℕ := 2 ^ 43 * (M + 2)
/-- A claim on both reductions. The map f bounds each win from the bound over ideal channels, for the adversary behind the
wire layer, plus the terms of ML-KEM. The value e is the small term of the key-only bound. -/
def Both (k : Kit G) (A : ByteAdversary G Win) (e : ℝ) (f : ℝ → ℝ) : Prop := let B := reduced (k := k) A
  let Under (last : Win → State G → X Bool) (x : ℝ) := (onBytes k last).chance A ≤ f (x + ManyKeys.kemTerms' (k := k) last A)
  ∀ onMu, Under (adversaryWins onMu) (bound G B) ∧ ∀ all, Under (KeyOnly.stock all onMu) (KeyOnly.bound G all B e)
/-- With `c` oracle calls in all, the further terms pay for a guessed secret of 32 bytes and for guessed or equal values
of 64 bytes. -/
def AgainstClassical : Prop := ∀ (G : Setup) (k : Kit G) (M n : ℕ) (A : ByteAdversary G Win), k.Ok → Sizes G M → n ≤ 2 ^ 258 →
  (∀ i, Law.Calls ByteMove.isOra (A i) n) → Sends ByteMove.isOra A M → let c : ℝ := 2 * n + own M
  Both k A (c / 2 ^ 512) fun x => x + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512
/-- With `n` quantum calls in `d` layers and `h` classical calls. The term `y` pays for a search in superposition for
these secrets. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (k : Kit G) (M n d h : ℕ) (A : Quantum.Attacker (Party G → Bytes) (ByteMove G) ByteMove.Reply Win),
  k.Ok → Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps ByteMove.isOra 1 n d h → Sends ByteMove.isOra A.shadow M →
  let c : ℝ := 2 * h + own M; let y := 4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own M / 2 ^ 512)
  Both k A.shadow ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) fun x =>
    (y + √(x + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2
end MoulinHelped.CleanOnBytes
