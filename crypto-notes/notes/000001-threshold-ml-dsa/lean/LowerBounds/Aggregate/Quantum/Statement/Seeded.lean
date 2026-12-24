import LowerBounds.Aggregate.Quantum.Statement.Hedged
import LowerBounds.Aggregate.Seeded.Statement
/-! # Keys from seeds and signers past a cap, for calls in superposition

The signers are those of `LowerBounds.Aggregate.Seeded.Statement`: each derives its key from a private seed `ξ`, the value `rnd` may be
known to all, and a signer may go on by any rule once `L` attempts have failed. The quantum parties call the challenge hash,
the table of the two seed hashes and the expansion of nonces in superposition, and one limit `Q` counts all calls. With the
rule of `LowerBounds.Aggregate.Seeded.Standard` this is the signer of FIPS 204, deterministic or hedged, with no cap, up to the model of the hashes in
`LowerBounds.Aggregate.Statement.MLDSA` and three more idealizations. Key generation and
ExpandS are one oracle, ExpandS and ExpandMask are apart although both hash 66 bytes, and the table of ExpandMask at the
last counter is free to read. Past a cap the seeds must be hidden, so no claim covers a verifier that holds the whole key. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset _root_.Quantum
open _root_.Quantum.Textbook (pr)

section Games
variable {K Pk Y W C S M D F : Type} {N L : ℕ} (G : Signer K Pk Y W C S) (A : Scheme K W C S M D N)
  (P : Parties (D × W) (fun _ => C) A.Ω (Fin N → Option S) N) (pick : F → M)
/-- `succeeds`, when the signers hand in the signatures `σ`. -/
def succeedsOn (T len : ℕ) (σ : Fin N → Option S) (z : Coins A.Ω (D × W) C A.R Y F N L) : ℝ :=
  pr (P.run z.H z.H z.ω σ) (Good T len σ)
/-- `frames`, when signer `j` hands `s₀` to the framing party and the other signers hand in `σ`. -/
def framesOn (j : Fin N) (s₀ : Option S) (σ : Fin N → Option S) (z : Coins A.Ω (D × W) C A.R Y F N L) : ℝ :=
  match s₀ with
  | none => 0
  | some s => pr (P.run z.H (update z.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s)) z.ω
      (update σ j (some s))) fun o => pick z.f ≠ A.msg z.ω j ∧ o.accepted = true ∧ j ∈ o.named
end Games

section Seeds
variable {K Pk Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Fintype W] [Fintype C] [Fintype F]
  (G : Signer K Pk Y W C S) (A : Seeded K Y W C S M D Kp Z Rn B N L)
  (P : Parties3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y ((Fin N → Kp) × A.Ω) (Fin N → Option S) N) (pick : F → M)
/-- The two games with keys and nonces from fresh seeds `ξ`. The design `A` gives keys, values `rnd`, digests and messages, and the
quantum parties `P` take the place of its own. -/
structure SeededSound (T len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Mean fun p : A.Game F × (Fin N → Z) => succeeds G A.scheme (tabled P) T len (A.honest p)
  unframed : ∀ j, (Mean fun p : A.Game F × (Fin N → Z) => frames G A.scheme (tabled P) pick j (A.framing pick j p)) ≤ ε
/-- The same games past a cap, with the rule `more`. -/
structure SeededPast (more : A.Game F × (Fin N → Z) → Fin N → D → Option S) (T len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Mean fun p : A.Game F × (Fin N → Z) =>
    let z := A.honest p
    succeedsOn A.scheme (tabled P) T len (fun j => (A.scheme.sigs G z j).or (more p j (A.scheme.mu z.ω j))) z
  unframed : ∀ j, (Mean fun p : A.Game F × (Fin N → Z) =>
    let z := A.framing pick j p
    let d := A.scheme.digest z.ω j (pick z.f)
    framesOn G A.scheme (tabled P) pick j ((A.scheme.sigOn G z j d).or (more p j d))
      (fun i => (A.scheme.sigs G z i).or (more p i (A.scheme.mu z.ω i))) z) ≤ ε
end Seeds

/-- **Nonces from a private key seed are private, for calls in superposition.** Put `c = 1/|Z| + 1/|B|`. With `Q` calls in all, both
errors grow by at most `ζ = N² c + 2 Q √(N c)`, as for hedged nonces. -/
def Seeding : Prop :=
  ∀ {K Pk Y W C S M D F Kp Z Rn B : Type} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn] [Fintype B]
    [Fintype W] [Fintype C] [Fintype F] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Nonempty C] [Nonempty F]
    {N L : ℕ} (G : Signer K Pk Y W C S) (A : Seeded K Y W C S M D Kp Z Rn B N L)
    (P : Parties3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y ((Fin N → Kp) × A.Ω) (Fin N → Option S) N)
    (pick : F → M) (T Q q d h len : ℕ) (δ ε : ℝ), P.Counts Q q d h → SeededSound G A P pick T len δ ε →
    let c : ℝ := 1 / Fintype.card Z + 1 / Fintype.card B
    let ζ : ℝ := N * N * c + 2 * Q * √(N * c)
    (tabled P).Counts Q q d h ∧ Sound G A.scheme (tabled P) pick L T len (δ + ζ) (ε + ζ)

open Common MLDSA in
/-- **Keys from seeds, with a cap.** For at most `2^20` signers with keys from seeds and a cap of `L ≤ 13107` attempts, and at most
`2^80` calls in all, `Size65` holds with the same `p`. -/
def Size65SeededCapped : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀)
    (P : Parties3 (Dig × W1) Seed (Rho ⊕ Rho × Rho × Dig) ((KeyPart × Rho) × Dig) (Dig × Fin L) Nonce
      ((Fin N → KeyPart) × A.Ω) (Fin N → Option Signature) N) (pick : Rho → M) (T Q q d h len : ℕ) (δ ε : ℝ),
    0 < T → L ≤ 13107 → N ≤ 2 ^ 20 → Q ≤ 2 ^ 80 → Injective pick → StockSeeded A e →
    P.Counts Q q d h → SeededSound signer A P pick T len δ ε →
    let p := 1 - 4 * δ - 4 * N * ε - 1 / 2 ^ 14
    0 < p → Long T (16 * d * q + 4 * h) len 6140 p ∧ (1 / 8 ≤ p → (q + h ≤ 2 ^ 64 → 8 * 750 * T ≤ len) ∧
      (q + h ≤ T → (T ≤ 1024 → 8 * 765 * T ≤ len) ∧ (d ≤ 1 → 8 * 766 * T ≤ len)))

open Common MLDSA in
/-- **The signer of the standard against quantum parties.** The same with any rule past `L ≤ 13107` attempts. Let
`p = 1 - 4δ - 4Nε - 2^-11 - 4(N + 1)N (14/15)^L` be positive. A signer that fails `L` times counts against both games. The step from
`2^-14` to `2^-11` pays for keys with no proved pass rate, and the last term, at the rate 1/15, is below `2^-38` from `L = 814` on. -/
def Size65Seeded : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀)
    (P : Parties3 (Dig × W1) Seed (Rho ⊕ Rho × Rho × Dig) ((KeyPart × Rho) × Dig) (Dig × Fin L) Nonce
      ((Fin N → KeyPart) × A.Ω) (Fin N → Option Signature) N) (pick : Rho → M)
    (more : A.Game Rho × (Fin N → Rho) → Fin N → Dig → Option Signature) (T Q q d h len : ℕ) (δ ε : ℝ),
    0 < T → L ≤ 13107 → N ≤ 2 ^ 20 → Q ≤ 2 ^ 80 → Injective pick → StockSeeded A e →
    P.Counts Q q d h → SeededPast signer A P pick more T len δ ε →
    let p := 1 - 4 * δ - 4 * N * ε - 1 / 2 ^ 11 - 4 * (N + 1) * N * (14 / 15) ^ L
    0 < p → Long T (16 * d * q + 4 * h) len 6140 p ∧ (1 / 8 ≤ p → (q + h ≤ 2 ^ 64 → 8 * 750 * T ≤ len) ∧
      (q + h ≤ T → (T ≤ 1024 → 8 * 765 * T ≤ len) ∧ (d ≤ 1 → 8 * 766 * T ≤ len)))
end LowerBounds.Aggregate.Quantum
