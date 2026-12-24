import LowerBounds.Aggregate.Statement.Hedged
import LowerBounds.Aggregate.Proof.Correct
/-! # The size bound for ML-DSA-65

The signer is the hedged signer of FIPS 204 with at most `L ≤ 13107 = ⌊2^16 / 5⌋` attempts, the range of its nonce counter.
Each use of a hash is its own random oracle. Calls of the challenge hash, of the seed hash and of ExpandMask are counted.
ExpandA, the stream of SampleInBall and the two digests are uniform tables that set-up and verifier may read in full.
Secret keys are uniform on `[-4, 4]`. No hardness assumption enters. All calls are classical.

Under one SHAKE256 these oracles are separate only if their inputs differ in length, so a formatted message must not have
2, 64, 768 or 1,888 bytes. SampleInBall reads 256 bytes of its stream, and no term counts the chance that they fall short.
Each signer has its own seed `ρ` and signs one listed message. Keys under a common matrix, and one key on distinct messages
of the list, change only the chance that two digests agree, and `Shared/Statement.lean` covers them.

The seed hash reads two fields of 32 bytes and `μ`. One field may be any function of the scheme's coins, and the other is
uniform and reaches the signer alone. For the hedged signer these are the stored seed `K` and `rnd`. With the two exchanged,
the claim also covers the deterministic signer, where `rnd = 0`, as long as `K` stays with the signer. The
standard derives `K` and the public `ρ` from one seed, and this file draws them apart, so that hash counts as not inverted. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Common

/-- ML-DSA-65 as a Fiat-Shamir signer with aborts. -/
def signer : Signer Key Pub Nonce W1 Seed Signature := ⟨Key.pub, commit, respond, point, Signature.ct, correct⟩

/-- The keys of `N` signers and the tables of the uncounted hashes, for formatted messages in `M`. -/
structure World (N : ℕ) (M : Type) where
  (rho : Fin N → Rho) (s1 : Fin N → Vec 5 (Fin 9)) (s2 : Fin N → Vec 6 (Fin 9))
  (expandA : Rho → Mat) (ball : Seed → Out) (tr : Rho × Vec 6 (Fin 1024) → Dig) (mu : Dig × M → Dig)

set_option synthInstance.maxSize 2000 in
instance {N : ℕ} {M : Type} [Fintype M] : Fintype (World N M) :=
  .ofEquiv ((Fin N → Rho) × (Fin N → Vec 5 (Fin 9)) × (Fin N → Vec 6 (Fin 9)) × (Rho → Mat) ×
      (Seed → Out) × (Rho × Vec 6 (Fin 1024) → Dig) × (Dig × M → Dig))
    ⟨fun (a, c, d, e, f, g, h) => ⟨a, c, d, e, f, g, h⟩,
      fun w => (w.rho, w.s1, w.s2, w.expandA, w.ball, w.tr, w.mu), fun _ => rfl, fun _ => rfl⟩

variable {N L : ℕ} {M : Type}
def World.key (w : World N M) (j : Fin N) : Key := ⟨w.expandA (w.rho j), w.s1 j, w.s2 j, w.ball⟩
/-- `μ = H(tr ‖ M')` with `tr = H(ρ ‖ t₁)`. -/
def World.digest (w : World N M) (j : Fin N) (m : M) : Dig := w.mu (w.tr (w.rho j, (w.key j).pub.t1), m)

/-- An aggregation scheme for ML-DSA-65. The nonce seed `ρ''` has 64 bytes. -/
abbrev Design (M : Type) (N L : ℕ) := Hedged Key Nonce W1 Seed Signature M Dig Rho Rho Dig N L

/-- The coins of the scheme are a uniform world and any further coins, and the list of messages is fixed ahead. -/
structure Stock (A : Design M N L) {Ω₀ : Type} (e : A.Ω ≃ World N M × Ω₀) : Prop where
  key : ∀ ω, A.key ω = (e ω).1.key
  digest : ∀ ω, A.digest ω = (e ω).1.digest
  msg : ∀ ω ω', A.msg ω = A.msg ω'

/-- **Spread.** Except for a share `2^-295` of matrices, each value `w₁` has probability at most
`(1 + 2^-100) (523777 / q)^1536`, which is below `2^-6143.99`. -/
def Spread65 : Prop :=
  (Pr fun A : Mat => ∃ x : W1, (1 + 1 / 2 ^ 100) * (523777 / q) ^ 1536 < Pr fun y : Nonce => highBits (A.app y.val) = x) ≤
    1 / 2 ^ 295

/-- **Pass rate.** Except for a share `2^-54` of keys and oracles, an attempt passes with probability at least `1/82`, and
signing returns each value `w₁` with probability at most `2^-6140`. -/
def Passes65 : Prop :=
  (Pr fun p : (Mat × Vec 5 (Fin 9) × Vec 6 (Fin 9) × (Seed → Out)) × (W1 → Seed) =>
    let k : Key := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2⟩
    signer.rate k p.2 < 1 / 82 ∨ ∃ L x, 1 / 2 ^ 6140 < signer.returns L k p.2 x) ≤ 1 / 2 ^ 54

/-- **Size of an aggregate of ML-DSA-65 signatures.** The framing party picks its message by 32 random bytes. A run that
passes one of the limits `Q`, `QV` and `len` counts as a failure, and `R` bounds the calls of the seed hash and ExpandMask.
Let `p = 1 - δ - N(ε + 2^-54) - N(N + 3)(N + Q + R) 2^-255` be positive. Then `QV ≥ T`, and each of `T` named signers
costs `6140 - log₂(QV/T)` bits. If `QV = T` and `p ≥ 1/8`, that is 767 bytes a signer, and with `QV ≤ 2^64 T` it is 759. -/
def Size65 : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] [Fintype Ω₀] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (pick : Rho → M)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → Stock A e →
    A.Reads R → A.Sound signer pick T Q QV len δ ε →
    let p := 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))
end LowerBounds.Aggregate.MLDSA
