import MoulinUnaided.Refused.QuantumWire.Statement
import MoulinUnaided.Witness.JoinedWire
/-! # Unaided Moulin on the lattice engine and on real messages, against quantum adversaries of bounded depth

The bound of Refused/QuantumWire on the engine and on real messages, where the term on fingerprints counts layers
(`Common.Channels.Quantum.Deep`). In `Refused.Reaches` this term is cubic at any depth and passes 1 near `2^169` calls. By the estimates of
security/margins.md the level of a stock key lies at `2^170.8` calls in `2^30` layers and at `2^168.9` calls in `2^54` layers, and the caps of `Figure`
lie above both. At these caps a search among the challenges makes the solvers' advantage near 1. The game, the win, the solvers, what is ideal and all other limits are those of `Refused.Secure`. The term counts classical calls
without layers, so `Figure` has few of them and does not replace `Refused.Figure`. The advantage against the PRF is not bounded here. By the same
estimates a search for one key of 32 bytes succeeds with about `2^-31` at the second count and `2^-14` at the caps. -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire.Deep
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (root deepRoot)
open MoulinUnaided.QuantumWire (added searched)
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (𝒜 : Forger f Q Z C R n)

/-- The chance of a forgery, less the advantages against the PRF and the hash of digests, is near `x`, with terms that count layers. -/
def Reaches (s q d h : ℕ) (x : ℝ) : Prop := Near (Refused.wireForgery f 𝒜.shadow - Refused.solved 𝒜.shadow) x
  (root (τ := τ) (suite f) s q d h 2 + deepRoot (τ := τ) (suite f) s q d h 2) (s * 256 / 2 ^ 256 + (s * 258 + h) / 2 ^ 512)
/-- **At bounded depth**, for the two endings of `Refused.Secure`. -/
def Secure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M, Inside 𝒜 α s q d h M →
  let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow
  Reaches 𝒜 s q d h (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D) + added Q q d h M)) ∧
  Reaches 𝒜 s q d h (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer D + searched q d h M) + added Q q d h M))
/-- `2^22` resharings, `2^55` batches, `2^60` attempts, `2^176` quantum calls in `2^64` layers, and `2^72` classical calls, moves and steps. -/
def Sized (Q : Caps) (s q d h M : ℕ) : Prop := Q.names = 1 ∧ Q.resharings ≤ 2 ^ 22 ∧ Q.batches ≤ 2 ^ 55 ∧ Q.attempts ≤ 2 ^ 60 ∧
  q ≤ 2 ^ 176 ∧ d ≤ 2 ^ 64 ∧ h ≤ 2 ^ 72 ∧ M ≤ 2 ^ 72 ∧ s ≤ 2 ^ 72
/-- **In numbers.** The channels add `2^-42 √x + 2^-85` to the bound `x` on the engine. `Joined.Small` bounds the terms of `total` that are no
advantages by `2^-68`, but only for up to `2^62 + 2^55` runs and `2^40` memberships. This claim sets no such cap, and it says nothing from about `2^82` runs on. -/
def Figure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M, Z.Ok C → Sized Q s q d h M → Counts 𝒜 s q d h M →
  let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow
  let Holds (Y : ℝ) := let x := Refused.total Q n B (1.02 * Y ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
    Refused.wireForgery f 𝒜.shadow - Refused.solved 𝒜.shadow ≤ x + √x / 2 ^ 42 + 1 / 2 ^ 85
  Holds (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 148) ∧ Holds (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000)
/-- The term that `Refused.Secure` has in this place is above 1 from `2^170` quantum calls on, at any depth. -/
def Passes : Prop := ∀ f s q d h, 2 ^ 170 ≤ q → 1 < Common.Channels.Quantum.extra (τ := τ) (suite f) s q d h 2
/-- Some forger with no quantum call meets the premises of `Figure` and wins with a positive chance. -/
def Meets : Prop := ∀ f, ∃ 𝒜 : Forger f Witness.caps Path.pair ∅ 2 4, Path.pair.Ok ∅ ∧ Sized Witness.caps 256 0 0 256 256 ∧
  Counts 𝒜 256 0 0 256 256 ∧ 0 < Refused.wireForgery f 𝒜.shadow
end MoulinUnaided.Joined.QuantumWire.Deep
