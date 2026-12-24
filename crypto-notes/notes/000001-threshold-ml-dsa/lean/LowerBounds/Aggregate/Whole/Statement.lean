import LowerBounds.Aggregate.Statement.MLDSA
/-! # An aggregate from which each signature can be read back

Some aggregates only recode: from the state of set-up and the string, a decoder reads back the signature of each named
signer. Key and signature fix the nonce, so such a string must carry nearly all 25,600 bits of each nonce. No framing party
and no verifier enter. The decoder reads the challenge hash for free, and set-up may hand it the secret keys. Calls to the
seed hash and to ExpandMask are counted, since whoever finds `rnd` signs again. All calls are classical.

The decoder must return the signer's own signature. One that returns any valid signature lies outside, and only strong
unforgeability would bring it in. Signers are hedged and make at most `L` attempts on independent nonces, as the standard's
do up to `L = 13107`. No form is stated for keys from seeds or past a cap. The bound is nearly met by a decoder that holds
the secret keys. For efficient public decoders it leaves 30 to 46 bytes open, up to the known recodings of 3,229 bytes, if the decoder holds `t₀`, and 3,245 bytes on average. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L)

/-- A decoder gets the state, the string and the whole table of the challenge hash, and returns a signature or none for
each signer. -/
abbrev Decoder := A.St → List Bool → (D × W → C) → Alg3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y (Fin N → Option S)

/-- The aggregate has at most `len` bits and names at least `T` signers, all of them signed, and the decoder returns the
signature of each. -/
def Recovers (dec : A.Decoder) (T len : ℕ) (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) : Prop :=
  let st := A.scheme.st z
  let a := A.scheme.out z (A.scheme.sigs G z)
  a.length ≤ len ∧ T ≤ (A.named st.1 a).card ∧
    ∀ j ∈ A.named st.1 a, (A.scheme.sigs G z j).isSome ∧ (dec st.1 a z.H).eval z.H z.ω.2 j = A.scheme.sigs G z j

/-- Set-up, aggregator and decoder make at most `R` calls to the seed hash and the expansion, for any signatures. -/
def DecoderReads (dec : A.Decoder) (R : ℕ) : Prop := ∀ ω tb H r σ,
  let st := (A.setup ω).eval H tb
  ((A.setup ω).reads H tb ++ (A.agg (A.shown st) r σ).reads H tb ++
    (dec st ((A.agg (A.shown st) r σ).eval H tb) H).reads H tb).length ≤ R
end Hedged

namespace MLDSA
open Common
/-- **Whole signatures.** Let hedged signers of ML-DSA-65 sign, and let the decoder recover all named signatures except with
probability `δ`. If `p = 1 - δ - N 2^-54 - N(N + R) 2^-255` is positive, each of `T` named signers costs 25,593 bits of the 26,472
that a signature has, less `log₂(1/p) + 1` in all. -/
def Whole65 : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (dec : A.Decoder) (T R len : ℕ)
    (δ : ℝ), Stock A e → A.DecoderReads dec R →
    (1 - δ ≤ Pr fun p : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Unit N L × (Fin N → Rho) =>
      A.Recovers signer dec T len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))) →
    let p := 1 - δ - N / 2 ^ 54 - N * (N + R) / 2 ^ 255
    0 < p → T * 25593 - Real.logb 2 (1 / p) ≤ len + 1
end MLDSA
end LowerBounds.Aggregate
