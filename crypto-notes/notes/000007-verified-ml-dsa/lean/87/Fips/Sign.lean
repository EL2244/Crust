import Fips.Verify
/-! KeyGen_internal and Sign_internal of FIPS 204 for ML-DSA-87. Loops are bounded (Appendix C asks for at least 481 bytes
in RejBoundedPoly and 814 attempts in Sign_internal); the result is none where a bound is reached or M' is empty. -/
namespace MlDsa.Fips
open Sig.Encode (w1Encode sigEncode weight)
open Rounding (power2Round highBits lowBits makeHint norm)

/-- Algorithm 33, with Algorithm 31 on 512 bytes: s₁, then s₂. -/
def expandS (ρ : Bytes) : Orc (List (List Int)) := (List.range 15).mapM fun r => do
  let s ← hash .shake256 (ρ ++ counter r 2) 512
  pure ((halves s).take 256)
/-- Algorithm 34. -/
def expandMask (ρ : Bytes) (κ : Nat) : Orc (List (Array Int)) := (List.range 7).mapM fun r => do
  let v ← hash .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640
  pure (mask v)

/-- Algorithm 6: pk and sk. -/
def keyGen (ξ : Bytes) : Orc (Option (Bytes × Bytes)) := do
  let x ← hash .shake256 (ξ ++ counter 8 1 ++ counter 7 1) 128
  let A ← expandA (x.take 32)
  let s ← expandS ((x.drop 32).take 64)
  if (∃ a ∈ A, a.length < 256) ∨ ∃ a ∈ s, a.length < 256 then return none
  let w := times A ((s.take 7).map fun a => poly (a[·]!))
  let t (i j : Nat) := power2Round (w[i]![j]! + s[7 + i]![j]!)
  let pk := Sig.Codec.pkEncode (x.take 32) fun i j => (t i j).1.toNat
  let tr ← hash .shake256 pk 64
  return some (pk, skEncode (x.take 32) (x.drop 96) tr (s[·]![·]!) fun i j => (t i j).2)

/-- Lines 11 to 30 of Algorithm 7, on the transforms of s₁, s₂ and t₀: none if SampleInBall runs out, else the signature or ⊥. -/
def pass (A : List (List Nat)) (s₁ s₂ t₀ : List (Array Int)) (μ ρ : Bytes) (κ : Nat) : Orc (Option (Option Bytes)) := do
  let y ← expandMask ρ κ
  let w := times A y
  let ct ← hash .shake256 (μ ++ w1Encode fun i j => highBits 261888 w[i]![j]!) 64
  let c ← sampleInBall ct
  if c.2 < 256 then return none
  let c := ntt (poly c.1)
  let (cs₁, cs₂, ct₀) := (scale c s₁, scale c s₂, scale c t₀)
  let z (i j : Nat) := y[i]![j]! + cs₁[i]![j]!
  let r (i j : Nat) := w[i]![j]! - cs₂[i]![j]!
  let h (i j : Nat) := makeHint 261888 (-ct₀[i]![j]!) (r i j + ct₀[i]![j]!)
  if (∃ i < 7, ∃ j < 256, 524288 - 120 ≤ norm (z i j)) ∨ (∃ i < 8, ∃ j < 256, 261888 - 120 ≤ (lowBits 261888 (r i j)).natAbs) ∨
    (∃ i < 8, ∃ j < 256, 261888 ≤ norm ct₀[i]![j]!) ∨ 75 < weight h then return some none
  return some (some (sigEncode ct (fun i j => centred (z i j)) h))
/-- At most n attempts, from the counter κ on. -/
def passes (f : Nat → Orc (Option (Option Bytes))) : Nat → Nat → Orc (Option Bytes)
  | 0, _ => pure none
  | n + 1, κ => do match ← f κ with
    | some none => passes f n (κ + 7)
    | r => pure r.join
/-- Algorithm 7 without line 6, on a given μ. ρ, K and tr are cut from sk, which may have any length. -/
def signMu (sk μ rnd : Bytes) : Orc (Option Bytes) := do
  let s := secrets sk
  let A ← expandA (sk.take 32)
  if ∃ a ∈ A, a.length < 256 then return none
  let ρ ← hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64
  passes (pass A s.1 s.2.1 s.2.2 μ ρ) 1024 0
/-- Algorithm 7. The deterministic variant takes 32 zero bytes for rnd. The empty M' is refused; Algorithms 2 and 4 never form it. -/
def sign (sk M rnd : Bytes) : Orc (Option Bytes) := do
  if M = [] then return none
  let μ ← hash .shake256 ((sk.drop 64).take 64 ++ M) 64
  signMu sk μ rnd
end MlDsa.Fips
