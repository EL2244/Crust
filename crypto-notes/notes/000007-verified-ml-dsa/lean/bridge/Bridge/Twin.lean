import Statement
import Proof.Twin.Fips204
import Spec.Real
/-! The two statements against the form of FIPS 204 on lists with which note 000003 computes. -/
namespace Bridge.Twin
open MlDsa PQ.Spec Classical

/-- The lengths of section 3.6.2, and at ML-DSA-87 a message M′ that is not empty. -/
def Fits (P : Dsa.Params) (pk M σ : List Byte) : Prop :=
  pk.length = 32 + 320 * P.k ∧ σ.length = P.lam / 4 + P.l * 32 * (1 + Dsa.bitlen (P.γ1 - 1)) + P.ω + P.k ∧ (P = Dsa.mldsa87 → M ≠ [])

structure Refines (P : Dsa.Params) : Prop where
  keyGen : ∀ ξ keys, Gives keccakOracle (Fips.keyGen (nat ξ)) (some keys) →
    (Dsa.keyGenInternal P ξ).map (Prod.map nat nat) = some keys
  sign : ∀ sk M rnd σ, Gives keccakOracle (Fips.sign (nat sk) (nat M) (nat rnd)) (some σ) →
    (Dsa.signInternal P sk M rnd).map nat = some σ
  signMu : ∀ sk μ rnd σ, Gives keccakOracle (Fips.signMu (nat sk) (nat μ) (nat rnd)) (some σ) →
    (Dsa.signMu P sk μ rnd).map nat = some σ

section
open Dsa
variable (P : Params)
/-- The first n bytes of x, then bytes 0xFF, which Algorithms 14 and 15 refuse: a loop that needs more than n bytes never ends. -/
def cut (x : Xof) (n : Nat) : Xof := ⟨fun i => if i < n then x.byte i else 0xFF⟩
/-- Algorithm 30 needs more than 1,008 bytes for an entry of A. -/
def LongA (ρ : List Byte) : Prop :=
  ∃ r < P.k, ∃ s < P.l, rejNTTLoop (cut (.G (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)) 1008) 0 [] = none
/-- Algorithm 31 needs more than 512 bytes for a polynomial of s₁ or s₂. -/
def LongS (ρ : List Byte) : Prop := ∃ r < P.l + P.k, rejBoundedLoop P.η (cut (.H (ρ ++ integerToBytes r 2)) 512) 0 [] = none
/-- Algorithm 29 reads more than 256 bytes (384 at ML-DSA-87), or never ends. -/
def LongC (ct : List Byte) : Prop :=
  ∀ n ∈ (List.range' (256 - P.τ) P.τ).foldlM (fun pos i => (· + 1) <$> nextAtMost (.H ct) i pos) 8, (if P.lam = 256 then 384 else 256) < n
/-- A is long, or Algorithm 7 rejects 1,024 attempts, or it rejects n attempts and the challenge of the next one is long. -/
def LongSign (sk μ rnd : List Byte) : Prop :=
  let s := skDecode P sk
  let ρ := H (s.K ++ rnd ++ μ) 64
  LongA P s.ρ ∨ ∃ A ∈ expandA P s.ρ, ∃ n ≤ 1024, (∀ j < n, attempt P s A μ ρ (P.l * j) = some none) ∧
    let w := (matrixVectorNTT A ((expandMask P ρ (P.l * n)).map ntt)).map nttInv
    (n = 1024 ∨ LongC P (H (μ ++ w1Encode P (each (highBits P.γ2) w)) (P.lam / 4)))

structure Bounded : Prop where
  keyGen : ∀ ξ, let x := H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128
    NoneIff (Fips.keyGen (nat ξ)) (LongA P (x.take 32) ∨ LongS P ((x.drop 32).take 64))
  sign : ∀ sk M rnd, NoneIff (Fips.sign (nat sk) (nat M) (nat rnd))
    (P = mldsa87 ∧ M = [] ∨ LongSign P sk (H ((skDecode P sk).tr ++ M) 64) rnd)
  signMu : ∀ sk μ rnd, NoneIff (Fips.signMu (nat sk) (nat μ) (nat rnd)) (LongSign P sk μ rnd)
  verify : ∀ pk M σ, NoneIff (Fips.verify (nat pk) (nat M) (nat σ))
    (Fits P pk M σ ∧ (sigDecode P σ).2.2 ≠ none ∧ (LongA P (pkDecode P pk).1 ∨ LongC P (sigDecode P σ).1))
end

end Bridge.Twin
