import Fips.Sign
import Fips.Keccak
import Lang.Eval
import Standards.Fips204
/-! The algorithms under the theorems of this note (Fips: over an oracle, with bounded loops), run under SHAKE, against FIPS 204 in note
000014, whose loops are unbounded. Where the first gives a result, the second gives the same (Refines). The first gives none exactly
where the second reads past a bound, or for the empty M′ at ML-DSA-87 (Bounded). -/
namespace Bridge
open MlDsa Standards Standards.Fips204 ML_DSA

/-- Bytes as numbers. -/
def nat (b : List Byte) : List Nat := b.map BitVec.toNat
/-- Under SHAKE the program T gives a value, which is none exactly if p holds. -/
def NoneIff {α : Type} (T : Orc (Option α)) (p : Prop) : Prop := ∃ r, Gives keccakOracle T r ∧ (r = none ↔ p)

/- F is the instance by which note 000014 calls SHAKE; the claims take that of FIPS 202. -/
variable [P : ParameterSet] [F : Fips202.Functions]
omit F in
/-- The empty M′ at ML-DSA-87. -/
def Refused (M : List Byte) : Prop := lam = 256 ∧ M = []

structure Refines : Prop where
  keyGen : ∀ (ξ : 𝔹 32) keys, Gives keccakOracle (Fips.keyGen (nat ξ)) (some keys) →
    (KeyGen_internal ξ).map (fun r => (nat r.1.toList, nat r.2.toList)) = some keys
  sign : ∀ (sk : PrivateKey) M (rnd : 𝔹 32) σ, Gives keccakOracle (Fips.sign (nat sk) (nat M) (nat rnd)) (some σ) →
    (Sign_internal sk (bitsOfBytesLsb M) rnd).map (nat ·.toList) = some σ
  signMu : ∀ (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) σ, Gives keccakOracle (Fips.signMu (nat sk) (nat μ) (nat rnd)) (some σ) →
    (Sign_μ sk μ rnd).map (nat ·.toList) = some σ
  verify : ∀ pk M σ b, Gives keccakOracle (Fips.verify (nat pk) (nat M) (nat σ)) (some b) →
    (Refused M → b = false) ∧ (¬ Refused M → LengthChecked (Verify_internal · (bitsOfBytesLsb M) ·) pk σ = some b)

/-- Algorithm 30 needs more than 1,008 bytes for an entry of A. -/
def LongA (ρ : 𝔹 32) : Prop := ∃ r < k, ∃ s < ℓ, let z := G (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1) 1008
  ((List.finRange 336).filterMap fun t => CoeffFromThreeBytes z[3 * t.val] z[3 * t.val + 1] z[3 * t.val + 2]).length < 256
/-- Algorithm 31 needs more than 512 bytes for a polynomial of s₁ or s₂. -/
def LongS (ρ : 𝔹 64) : Prop := ∃ r < ℓ + k, (((H (ρ ++ IntegerToBytes r 2) 512).toList.flatMap fun z =>
  [z.toNat mod 16, ⟨z.toNat / 16, by omega⟩]).filterMap CoeffFromHalfByte).length < 256
/-- Algorithm 29 reads more than 256 bytes (384 at ML-DSA-87), or never ends. -/
def LongC (ct : 𝔹 (lam / 4)) : Prop :=
  ∀ ctx ∈ (List.range' (256 - τ) τ).foldlM (fun ctx i => (·.1) <$> SampleInBall.while i (H.Squeeze ctx 1).1 (H.Squeeze ctx 1).2)
    (H.Squeeze (H.Absorb H.Init ct) 8).1, (if lam = 256 then 384 else 256) < ctx.extracted
/-- A is long, or Algorithm 7 rejects 1,024 attempts, or it rejects n attempts and the challenge of the next one is long. -/
def LongSign (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) : Prop :=
  let (ρ, K, _, s₁, s₂, t₀) := skDecode sk
  let ρ'' := H (K ++ rnd ++ μ) 64
  LongA ρ ∨ ∃ A ∈ ExpandA ρ, ∃ n ≤ 1024,
    (∀ j < n, Sign_internal.attempt ((cast s₁).map NTT) ((cast s₂).map NTT) ((cast t₀).map NTT) A μ ρ'' (ℓ * j) = some none) ∧
    let w := (MatrixVectorNTT A ((cast (ExpandMask ρ'' (ℓ * n))).map NTT)).map NTTinv
    (n = 1024 ∨ LongC (H (μ ++ w1Encode (HighBits.vec w) fun i j => by simpa [HighBits.vec] using HighBits_range _) (lam / 4)))

structure Bounded : Prop where
  keyGen : ∀ ξ : 𝔹 32, let x := split 32 96 (H (ξ ++ IntegerToBytes k 1 ++ IntegerToBytes ℓ 1) 128)
    NoneIff (Fips.keyGen (nat ξ)) (LongA x.1 ∨ LongS (split 64 32 x.2).1)
  sign : ∀ (sk : PrivateKey) M (rnd : 𝔹 32), NoneIff (Fips.sign (nat sk) (nat M) (nat rnd))
    (Refused M ∨ LongSign sk (H ((skDecode sk).2.2.1 ++ M) 64) rnd)
  signMu : ∀ (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32), NoneIff (Fips.signMu (nat sk) (nat μ) (nat rnd)) (LongSign sk μ rnd)
  verify : ∀ (pk : PublicKey) M (σ : Signature), NoneIff (Fips.verify (nat pk) (nat M) (nat σ))
    (¬ Refused M ∧ (sigDecode σ).2.2 ≠ none ∧ (LongA (pkDecode pk).1 ∨ LongC (sigDecode σ).1))
  lengths : ∀ pk M σ, LengthChecked (fun _ _ => some true) pk σ = some false → Gives keccakOracle (Fips.verify (nat pk) (nat M) (nat σ)) (some false)

end Bridge
