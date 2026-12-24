import LowerBounds.Aggregate.Quantum.Statement
import LowerBounds.Aggregate.Statement.MLDSA
import Quantum.Statement.Built
/-! # Hedged signers and ML-DSA-65, for calls in superposition

The hedged signer of FIPS 204 hashes a stored seed, 32 fresh random bytes `rnd` and the digest `μ` to a nonce seed, and expands
its nonces from that seed. Here the quantum parties call three random oracles in superposition: the challenge hash, the
seed hash and the expansion. One call may go to any of them, so one limit `Q` counts all calls. Signers, keys and the model
of the standard are those of `LowerBounds.Aggregate.Statement.Hedged` and `LowerBounds.Aggregate.Statement.MLDSA`. Signers have a cap on
attempts here, and each has a matrix of its own: the form for a common matrix is classical alone. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset _root_.Quantum
open Common (Two)

/-- The answers of the seed hash `U → B` and of the expansion `V → Y`. -/
abbrev Side (U B V Y : Type) : U ⊕ V → Type := Two (fun _ => B) fun _ => Y
/-- The two tables as one oracle. -/
def side {U B V Y : Type} (tb : (U → B) × (V → Y)) : (x : U ⊕ V) → Side U B V Y x
  | .inl u => tb.1 u
  | .inr v => tb.2 v
/-- Parties that call the challenge hash `X → C`, the seed hash and the expansion. -/
abbrev Parties3 (X C U B V Y Ω I : Type) (N : ℕ) := Parties (X ⊕ U ⊕ V) (Two (fun _ => C) (Side U B V Y)) Ω I N

/-- The same parties with the tables of the two further oracles among the coins of the world. -/
def tabled {X C U B V Y Ω I : Type} {N : ℕ} (P : Parties3 X C U B V Y Ω I N) :
    Parties X (fun _ => C) (Ω × (U → B) × (V → Y)) I N where
  St := P.St × (U → B) × (V → Y)
  Pub := P.Pub × (U → B) × (V → Y)
  S := P.S
  S' := P.S'
  start := P.start
  start' := P.start'
  setup ω := andThen ((P.setup ω.1).fixSide (side ω.2)) fun st => .ret (st, ω.2)
  shown st := (P.shown st.1, st.2)
  agg p σ := (P.agg p.1 σ).fixSide (side p.2)
  ver st a := (P.ver st.1 a).fixSide (side st.2)
  named st a := P.named st.1 a

section Games
variable {K Pk Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] [Fintype W] [Fintype C] [Fintype F] (G : Signer K Pk Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L)
  (P : Parties3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y A.Ω (Fin N → Option S) N) (pick : F → M)
/-- The two games of `Sound`, played with hedged signers on fresh uniform values `rnd`. The design `A` gives keys, stored seeds,
digests and messages, and the quantum parties `P` take the place of its own. -/
structure HedgedSound (T len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Mean fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    succeeds G A.scheme (tabled P) T len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))
  unframed : ∀ j, (Mean fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) => frames G A.scheme (tabled P) pick j
    (A.derive p.1 p.2 (update (A.scheme.mu p.1.ω) j (A.digest p.1.ω.1 j (pick p.1.f))))) ≤ ε
end Games

/-- **Hedged nonces are private, for calls in superposition.** Put `c = 1/|Rn| + 1/|B|`. With `Q` calls in all, both errors grow
by at most `ζ = N² c + 2 Q √(N c)` when the hedged signer is replaced by the signer with private nonces. -/
def Hedging : Prop :=
  ∀ {K Pk Y W C S M D F Ks Rn B : Type} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B] [Fintype W]
    [Fintype C] [Fintype F] [Nonempty Y] [Nonempty B] [Nonempty Rn] [Nonempty C] [Nonempty F] {N L : ℕ}
    (G : Signer K Pk Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L)
    (P : Parties3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y A.Ω (Fin N → Option S) N) (pick : F → M) (T Q q d h len : ℕ) (δ ε : ℝ),
    P.Counts Q q d h → HedgedSound G A P pick T len δ ε →
    let c : ℝ := 1 / Fintype.card Rn + 1 / Fintype.card B
    let ζ : ℝ := N * N * c + 2 * Q * √(N * c)
    (tabled P).Counts Q q d h ∧ Sound G A.scheme (tabled P) pick L T len (δ + ζ) (ε + ζ)

open Common MLDSA in
/-- **Size of an aggregate of ML-DSA-65 signatures, for calls in superposition.** Take at most `2^20` hedged signers and at most
`2^80` calls in all. Let `p = 1 - 4δ - 4Nε - 2^-14` be positive. Then each of `T` named signers costs `6140 - log₂((16 d q + 4 h)/T)`
bits. If `p ≥ 1/8`, that is 750 bytes a signer for a verifier with `2^64` calls, 765 bytes for `T` calls and `T ≤ 1024`, and 766
bytes for `T` calls in one layer. The numbers `q`, `d` and `h` count calls of all three oracles, and `2^64` is a total, where the
classical claim allows that many calls for each signer. -/
def Size65 : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] [Fintype Ω₀] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀)
    (P : Parties3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin L) Nonce A.Ω (Fin N → Option Signature) N) (pick : Rho → M)
    (T Q q d h len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → N ≤ 2 ^ 20 → Q ≤ 2 ^ 80 → Injective pick → Stock A e →
    P.Counts Q q d h → HedgedSound signer A P pick T len δ ε →
    let p := 1 - 4 * δ - 4 * N * ε - 1 / 2 ^ 14
    0 < p → Long T (16 * d * q + 4 * h) len 6140 p ∧ (1 / 8 ≤ p → (q + h ≤ 2 ^ 64 → 8 * 750 * T ≤ len) ∧
      (q + h ≤ T → (T ≤ 1024 → 8 * 765 * T ≤ len) ∧ (d ≤ 1 → 8 * 766 * T ≤ len)))
end LowerBounds.Aggregate.Quantum
