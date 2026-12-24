import AllLive.Statement
import Common.Hops.Statement.Reduction
/-! # The all-live signer: quantum calls of the oracles

The adversary calls all oracles in superposition and sends classical requests. Its chance is that of its shadow
(`Quantum/Statement/Model.lean`). The proof reads the adversary's calls through five bounds alone (`Common.Gains`), so the
steps that count calls take their quantum forms, in roots, and all other steps stand. The bound ends at SelfTargetMSIS in the form
with two calls: the step to the published form for quantum calls (`Quantum.OneOracleQuantum`) is not joined to it. -/
noncomputable section
namespace AllLive
open Classical Common Finset Real

section Terms
variable (G : Setting) (S : Finset G.Party) (A : Adversary G) (v : Gains) (M : ℕ) {α : ℝ} (F : Figures G.r #G.Cᶜ α)
/-- The secret inputs that the proof hides, as a number of secrets and the size of their range: the dealer's bytes, the
seeds of pieces, the shared keys of honest parcels, the lasting keys with the keys of honest pairs, tokens, and seeds
that were not sent. -/
def secrets : List (ℕ × ℝ) := [(1, 2 ^ 512), (32 * G.r.N, 2 ^ 512), (#G.Cᶜ, 2 ^ 256), (#G.Cᶜ * (#G.Cᶜ + 1) / 2, 2 ^ 256),
  (G.qc, 2 ^ 512), (G.qc, 2 ^ 384)]
/-- The calls of honest code. -/
def ownCalls : ℕ := G.r.work * (M + 2)
/-- The terms that add to the root of the chance. -/
def rootTerms : ℝ := ((secrets G).map fun s => v.hideX 1 (ownCalls G M) (s.1 / s.2)).sum
/-- The terms that add to the chance: classical calls at secrets and equal secrets, repeated fresh bytes, a failed
decapsulation and a second parcel for a digest, IND-CPA, a collision, and the reading of pads by their digests. -/
def plainTerms : ℝ := let n := ownCalls G M
  ((secrets G).map fun s => v.hideE 1 n (s.1 / s.2) + s.1 ^ 2 / (2 * s.2)).sum + G.qc ^ 2 / 2 ^ 385 +
    #G.Cᶜ * (G.κ.fails + v.search 1 n (1 / 2 ^ 256)) + max 0 (∑ j ∈ G.Cᶜ, advCpa A j) + v.collide 1 n (1 / 2 ^ 512) +
    v.factor 1 n (2 ^ 512)
/-- `εcore`, with the setting of challenge inputs in root form. -/
def rootedCore : ℝ := let m := G.qs * G.r.K; let n := 8 * m + 8 + ownCalls G M; let μ := es / 2 ^ 6096
  (√(exp (Λ G F / α) * (es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + advKey S A + advTarget S A)) ^ (1 - 1 / α) + v.freshE 2 n m μ) +
    v.freshX 2 n m μ) ^ 2
/-- The bound at the gains `v`. -/
def rooted : ℝ := (√(plainTerms G A v M +
  (1 / 2 ^ 219 + exp (Λs G) * rootedCore G S A v M F ^ (1 - 1 / 2 ^ 14 : ℝ)) / G.r.π ^ G.r.h) + rootTerms G v M) ^ 2
end Terms

abbrev QuantumAdversary (G : Setting) := Quantum.Attacker (Input G) (Ora G.r G.κ ⊕ Req G) (Reply G) Output
/-- **A form of Theorem 1 of proofs/all-live.md for quantum calls.** The adversary makes `q` calls in superposition in `d` layers, `h` classical calls and `M`
requests. The advantages on the right are those of the same reductions, run around it. -/
def QuantumBound : Prop := ∀ (G : Setting) (S : Finset G.Party) (α : ℝ) (F : Figures G.r #G.Cᶜ α) (A : QuantumAdversary G)
  (q d h M : ℕ), G.r.Ok → #G.C < G.r.T → Disjoint S G.C → #S = G.r.h → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs →
  A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow M →
  (game G).chance A.shadow ≤ rooted G S A.shadow (.quantum q d h) M F
end AllLive
