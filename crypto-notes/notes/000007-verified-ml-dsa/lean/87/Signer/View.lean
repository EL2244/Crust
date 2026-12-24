import Fips.Sign
/-! What key generation and signing show, from the algorithms of FIPS 204 alone, and an oracle under which they succeed. -/
namespace MlDsa.Signer
open Fips
open Sig.Encode hiding bitPack bitUnpack

/-- For each byte, whether RejBoundedPoly accepts its low half (1) and its high half (2). -/
def taken (s : Bytes) : List Nat := s.map fun b => (halves [b % 16]).length - 1 + 2 * ((halves [b / 16 % 16]).length - 1)
/-- ρ, the accepted halves in each stream of ExpandS, t₁ and pk. -/
def keyView (ξ : Bytes) : Orc (List Ev) := do
  let x ← hash .shake256 (ξ ++ [8, 7]) 128
  let s ← (List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512
  let last : List Ev := match ← keyGen ξ with
    | some (pk, _) => [.reveal (pk.drop 32), .reply pk []]
    | none => [.reply [] []]
  return .reveal (x.take 32) :: s.map (.reveal <| taken ·) ++ last
/-- What attempt κ with the result r shows first. Quiet (no k): 0 if it is rejected, 2 if SampleInBall ran out, else 1 and c~.
Quick: c~ (lines 11 to 15 of Algorithm 7), and a bit for each test up to the first that fails, which k tells. -/
def opening (k : Option (Nat → Fin 3)) (A : List (List Nat)) (μ ρ : Bytes) (κ : Nat) (r : Option (Option Bytes)) : Orc (List Ev) :=
  match k with
  | none => pure (match r with | some none => [.reveal [0]] | none => [.reveal [2]] | some (some σ) => [.reveal [1], .reveal (sigC σ)])
  | some k => do
    let w := times A (← expandMask ρ κ)
    let ct ← hash .shake256 (μ ++ w1Encode fun i j => Rounding.highBits 261888 w[i]![j]!) 64
    return .reveal ct :: match r with
      | some none => .replicate (k κ) (.reveal [1]) ++ [.reveal [0]] | none => [] | some (some _) => .replicate 3 (.reveal [1])
/-- As Fips.passes: the openings, then z and h of the signature and the reply. -/
def tries (f : Nat → Orc (Option (Option Bytes))) (g : Nat → Option (Option Bytes) → Orc (List Ev)) : Nat → Nat → Orc (List Ev)
  | 0, _ => pure [.reply [] []]
  | n + 1, κ => do
    let r ← f κ
    let l ← g κ r
    match r with
    | some none => return l ++ (← tries f g n (κ + 7))
    | none => return l ++ [.reply [] []]
    | some (some σ) => return l ++ [.reveal ((σ.drop 64).take 4480),
        .reveal ((List.range 2048).map fun n => ((sigH σ).any (· (n / 256) (n % 256))).toNat), .reply σ []]
/-- As signMu: ρ, then the attempts. -/
def muView (k : Option (Nat → Fin 3)) (sk μ rnd : Bytes) : Orc (List Ev) := do
  let s := secrets sk
  let A ← expandA (sk.take 32)
  if ∃ a ∈ A, a.length < 256 then return [.reveal (sk.take 32), .reply [] []]
  let ρ ← hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64
  return .reveal (sk.take 32) :: (← tries (pass A s.1 s.2.1 s.2.2 μ ρ) (opening k A μ ρ) 1024 0)
/-- Signing on μ (ext) or on M'. -/
def signView (k : Option (Nat → Fin 3)) (ext : Bool) (sk M rnd : Bytes) : Orc (List Ev) :=
  if ext then if M.length = 64 then muView k sk M rnd else pure [.reply [] []]
  else if M = [] then pure [.reply [] []] else do muView k sk (← hash .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd

/-- An oracle that does not read its input: all bytes are 0 for SHAKE128 and 136 for SHAKE256. -/
def still : XQ → Chunk := fun q _ => if q.1 = .shake128 then 0 else 136
/-- O with three zero bytes at the start of each output and all bytes below 64. -/
def bent (O : XQ → Chunk) : XQ → Chunk := fun q i => if q.2.2 = 0 ∧ i < 3 then 0 else O q i % 64
/-- O with zero for SHAKE128 and at the first 32 bytes of each output, and half-bytes 0 or 1. -/
def mild (O : XQ → Chunk) : XQ → Chunk := fun q i => if q.1 = .shake128 ∨ q.2.2 = 0 ∧ i < 32 then 0 else O q i &&& 17
/-- ρ and s₁ in a private key. -/
def front (sk : Bytes) : Bytes × Bytes := (sk.take 32, (sk.drop 128).take 672)
end MlDsa.Signer
