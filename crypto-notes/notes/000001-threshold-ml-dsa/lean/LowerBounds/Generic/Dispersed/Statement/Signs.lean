import LowerBounds.Generic.Dispersed.Statement.Game
/-! # The dispersed signer: Combine, and Lemma 2 -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact Matrix

namespace Params
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) (φ : Format)

/-- The words of one polynomial, from the answers `y` of the `f + g` parties `a`: lift each answer, sum on each window,
round to a digit modulo `p₀`, and solve `Θ ω = d`. -/
def words (a : Fin (ρ.f + φ.g) → Fin ρ.N) (y : Fin (ρ.f + φ.g) → ℕ) (j : Fin φ.g) : ℕ :=
  let d : Fin φ.g → ZMod φ.p₀ := fun r => (near (φ.p₀ * (∑ t ∈ places ρ.f r,
    (weight (window a r) (node ρ.N (a t)) : ZMod E.P) * (near (E.P * y t) (2 ^ φ.b) : ℕ)).val) E.P : ℕ)
  ((((theta a).map (Int.cast : ℤ → ZMod φ.p₀))⁻¹ *ᵥ d) j).val
/-- The byte at place `n` of the string that the words make. -/
def byteOf (w : Fin φ.np → Fin φ.g → ℕ) (n : ℕ) : F := ρ.byte.symm (Fin.ofNat 256 (∑ s ∈ range 8,
  ∑ ν, ∑ j, ∑ t ∈ range φ.κ with φ.spot ν.val j.val t = 8 * n + s, if (w ν j).testBit t then 2 ^ s else 0))
/-- The wrap key, from the tokens of the parties in `A` and the data `y` after the wrapped signature. -/
def unwrap (A : Finset (Fin ρ.N)) (tk : Fin ρ.N → Key F) (y : ℕ → Key F) : Key F :=
  if ρ.named then y 0 - ∑ i ∈ A, tk i else fun b => (Lagrange.interpolate A (fun i => ρ.point i) fun i =>
    if i.val < ρ.T then tk i b else y (i - ρ.T) b - tk i b).eval 0
/-- Combine, up to the test by the verifier. It takes `f + g` answers for each polynomial, from the parties `a ν`, and the
tokens of `A`. It stops if a word reaches `2^κ`. -/
def combine (mu : Bytes) (a : Fin φ.np → Fin (ρ.f + φ.g) → Fin ρ.N) (y : Fin ρ.N → Fin φ.np → ℕ) (A : Finset (Fin ρ.N))
    (tk : Fin ρ.N → Key F) : Option (Fin 3309 → F) :=
  let w := fun ν => ρ.words E φ (a ν) fun t => y (a ν t) ν
  let wk := ρ.unwrap A tk fun e b => ρ.byteOf φ w (3309 + 32 * e + b)
  if ∀ ν j, w ν j < 2 ^ φ.κ then some fun u => ρ.byteOf φ w u - Wrap.pad (fun t => ρ.stream wk (mu, t)) u else none

/-- The refusals that decoding reads: the primes, the room for the output, and the three bounds of Lemma 2. The third bound
is empty for one party, so there are two or more. -/
def Decodes (B' W : ℕ) : Prop :=
  2 ≤ ρ.N ∧ E.P.Prime ∧ ρ.N ≤ E.P ∧ φ.g ≤ ρ.gmax ∧ φ.p₀.Prime ∧ 2 ^ φ.κ < φ.p₀ ∧ ρ.N < φ.p₀ ∧ ρ.bits ≤ φ.np * φ.g * φ.κ ∧
    Widest ρ.N ρ.f φ.g W ∧ 17 * φ.p₀ * W ≤ 16 * 2 ^ φ.b ∧ 36 * φ.p₀ * W * φ.Bsm ≤ E.P ∧
    2 ^ 10 * φ.g * (ρ.N / 2) ^ (ρ.f + φ.g) * φ.κ * (B' + 1) ≤ φ.Bsm
/-- What Combine gives on true answers, under any noise `e`, and on true tokens. The request names `A` in the named form. -/
def honest (d : ρ.Public E) (key : Key F) (sh : Fin ρ.N → ρ.Shares E) (msg : Bytes)
    (a : Fin φ.np → Fin (ρ.f + φ.g) → Fin ρ.N) (e : Fin ρ.N → Fin φ.np → Fin (2 * φ.Bsm + 1)) (A : Finset (Fin ρ.N)) :
    Option (Fin 3309 → F) :=
  let mu := S.rep d.pk msg
  let named := if ρ.named then A else ∅
  ρ.combine E φ mu a (fun i => send φ (value φ d mu named (sh i)) (e i)) A fun i =>
    ρ.token (ρ.master key (.key d.eta i)) (mu, named)
end Params

/-- **Lemma 2.** On dealt shares, any `f + g` true answers for each polynomial and the true tokens of `T` or more parties
(in the named form, of all parties of the set that the request names) give the bytes of `sig_μ`. -/
def Signs : Prop := ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) (φ : Format) (B' W : ℕ),
  ρ.Sized → ρ.Decodes E φ B' W → ∀ (d : ρ.Public E) dk sk key, ρ.Good E B' d.pk d.pub dk (sk, key) d.ct →
  ∀ sh ∈ (ρ.deal E dk).support, ∀ msg, ρ.formed msg → ∀ a, (∀ ν, StrictMono (a ν)) → ∀ e (A : Finset (Fin ρ.N)), ρ.T ≤ #A →
    ρ.honest E φ d key sh msg a e A = some (ρ.encode (ρ.sigAt (sk, key) (S.rep d.pk msg)))
/-- **The output verifies.** At ML-DSA-65, with a signature encoded as its bytes and a key made within the loop bounds: if
the signer's loops end within their bounds, these bytes are its signature, and the standard's verifier accepts them. -/
def SignsValid : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (F : Type) [Field F] [Fintype F]
    (ρ : Params (standard X b) F) (E : ρ.Enc) (φ : Format) (B' W : ℕ),
  (∀ (σ : Bytes) u, ρ.encode (some σ) u = ρ.byte.symm (σ.getD u 0)) → ρ.Sized → ρ.Decodes E φ B' W →
  ∀ k ∈ (law (standard X b).Γ.keygen).support, k.1.1 ≠ [] → ∀ (d : ρ.Public E) dk key, d.pk = k.1 →
  ρ.Good E B' d.pk d.pub dk (k.2, key) d.ct → ∀ sh ∈ (ρ.deal E dk).support, ∀ msg, ρ.formed msg →
  ∀ a, (∀ ν, StrictMono (a ν)) → ∀ e (A : Finset (Fin ρ.N)), ρ.T ≤ #A →
  ∀ σ : Bytes, ρ.sigAt (k.2, key) ((standard X b).rep k.1 msg) = some σ →
    (ρ.honest E φ d key sh msg a e A).map (fun s => List.ofFn fun u => ρ.byte (s u)) = some σ ∧
      Fips204.verifyInternal Fips204.ml65 X b k.1.1 msg σ = some true
/-- **No flag is needed.** At ML-DSA-65, let a passed loop bound be encoded as zero bytes. If a loop passes its bound, Combine
holds 3,309 zero bytes, which the standard's verifier refuses under each key. -/
def FailsRefused : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (F : Type) [Field F] [Fintype F]
    (ρ : Params (standard X b) F) (E : ρ.Enc) (φ : Format) (B' W : ℕ), ρ.encode none = 0 → ρ.Sized → ρ.Decodes E φ B' W →
  ∀ (d : ρ.Public E) dk sk key, ρ.Good E B' d.pk d.pub dk (sk, key) d.ct → ∀ sh ∈ (ρ.deal E dk).support, ∀ msg, ρ.formed msg →
  ∀ a, (∀ ν, StrictMono (a ν)) → ∀ e (A : Finset (Fin ρ.N)), ρ.T ≤ #A →
  ρ.sigAt (sk, key) ((standard X b).rep d.pk msg) = none →
    (ρ.honest E φ d key sh msg a e A).map (fun s => List.ofFn fun u => ρ.byte (s u)) = some (List.replicate 3309 0) ∧
      ∀ pk, Fips204.verifyInternal Fips204.ml65 X b pk msg (List.replicate 3309 0) ≠ some true

end LowerBounds.Generic.Dispersed
