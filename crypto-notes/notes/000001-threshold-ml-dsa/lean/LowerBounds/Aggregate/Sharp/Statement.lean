import LowerBounds.Aggregate.Seeded.Statement
import LowerBounds.Aggregate.Whole.Statement
/-! # A sharper constant for ML-DSA-65

`Size65` pays for the limit on hints by a second moment and gets 6,140 bits for each named signer. Here the number of
hints is compared with a Poisson variable, with nothing assumed. The tests on `z` and on the low bits pass equally often for each
`w₁` and cancel, and only the limit on hints, met with chance at least 0.359, costs bits. This gives a pass rate of at least
1/15 and 6,142.5 bits, of the 6,144 that `w₁` has. Models, premises and the value `p` are those of
the claims named in each case, except that the better rate also shrinks the term for a cap. The number of whole bytes stays
767. The witnesses and controls of those claims serve here too, and `Witness.lean` adds one at 814 attempts. The scheme that sends each
`w₁` and 384 bits more lies 1.5 bits a signer above the bound. It resists the framing party alone, and is no secure aggregate.
A signer that tries values `rnd` until the first two bits of `w₁` are zero, about four tries on average, already gains two bits, and lies outside. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Common

/-- **Pass rate.** Except for a share `2^-54` of keys and oracles, an attempt passes with probability at least `1/15`, and
signing returns each value `w₁` with probability at most `2^-6142.5`. -/
def Passes65Sharp : Prop :=
  (Pr fun p : (Mat × Vec 5 (Fin 9) × Vec 6 (Fin 9) × (Seed → Out)) × (W1 → Seed) =>
    let k : Key := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2⟩
    signer.rate k p.2 < 1 / 15 ∨ ∃ L x, 1 / 2 ^ (6142.5 : ℝ) < signer.returns L k p.2 x) ≤ 1 / 2 ^ 54

/-- **`Size65` with 6,142.5 bits.** -/
def Size65Sharp : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (pick : Rho → M)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → Stock A e →
    A.Reads R → A.Sound signer pick T Q QV len δ ε →
    let p := 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6142.5 p

/-- **`Size65Seeded` with 6,142.5 bits.** -/
def Size65SeededSharp : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) (pick : Rho → M)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → StockSeeded A e →
    A.Reads R → A.Sound signer pick T Q QV len δ ε →
    let p := 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6142.5 p

/-- **`Size65Uncapped` with 6,142.5 bits,** and with `(14/15)^L` for the chance that a signer passes the cap. -/
def Size65UncappedSharp : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (pick : Rho → M)
    (more : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L → (Fin N → Rho) → Fin N → Dig → Option Signature)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → Stock A e →
    A.Reads R → A.SoundUncapped signer pick more T Q QV len δ ε →
    let p := 1 - δ - N * (14 / 15) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6142.5 p

/-- **`Size65SeededUncapped` with 6,142.5 bits,** and with `(14/15)^L`. -/
def Size65SeededUncappedSharp : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) (pick : Rho → M)
    (more : A.Game Rho × (Fin N → Rho) → Fin N → Dig → Option Signature)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → StockSeeded A e →
    A.Reads R → A.SoundUncapped signer pick more T Q QV len δ ε →
    let p := 1 - δ - N * (14 / 15) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6142.5 p

/-- The term for the cap: below `2^-81` at 814 attempts, the least cap that FIPS 204 allows, and below `2^-1304` at 13,107. -/
def CapTermSharp : Prop := ((14 : ℝ) / 15) ^ 814 ≤ 1 / 2 ^ 81 ∧ ((14 : ℝ) / 15) ^ 13107 ≤ 1 / 2 ^ 1304

/-- **`Whole65` with 25,596 bits** for each signature that can be read back. -/
def Whole65Sharp : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (dec : A.Decoder) (T R len : ℕ)
    (δ : ℝ), Stock A e → A.DecoderReads dec R →
    (1 - δ ≤ Pr fun p : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Unit N L × (Fin N → Rho) =>
      A.Recovers signer dec T len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))) →
    let p := 1 - δ - N / 2 ^ 54 - N * (N + R) / 2 ^ 255
    0 < p → T * 25596 - Real.logb 2 (1 / p) ≤ len + 1
end LowerBounds.Aggregate.MLDSA
