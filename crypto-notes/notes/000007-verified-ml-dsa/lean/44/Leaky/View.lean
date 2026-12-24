import Signer.Game
import Fips.Sign
/-! What an attempt of Algorithm 7 shows, on the values of the transcription, and how the reveals of the two forms are read off it. -/
namespace MlDsa.View
open Fips
open Sig.Encode (w1Encode weight)
open Rounding (highBits lowBits makeHint norm)

/-- The bytes of t₀ in a private key. -/
def low (sk : Bytes) : Bytes := sk.drop 896
/-- One entry for each coefficient of n polynomials: 1 where p holds, else 0. -/
def places (n : Nat) (p : Nat → Nat → Bool) : Bytes := (List.range (256 * n)).map fun m => (p (m / 256) (m % 256)).toNat
/-- The lines of Fips.pass. Shown are c~, w₁, the places where z and r₀ fail and, if there are none, the result of the test on the hint,
with z and h if it passes. -/
def attempt (A : List (List Nat)) (s₁ s₂ t₀ : List (Array Int)) (μ ρ : Bytes) (κ : Nat) : Orc (List Bytes) := do
  let y ← expandMask ρ κ
  let w := times A y
  let w₁ := w1Encode fun i j => highBits 95232 w[i]![j]!
  let ct ← hash .shake256 (μ ++ w₁) 32
  let c ← sampleInBall ct
  let c := ntt (poly c.1)
  let (cs₁, cs₂, ct₀) := (scale c s₁, scale c s₂, scale c t₀)
  let z (i j : Nat) := y[i]![j]! + cs₁[i]![j]!
  let r (i j : Nat) := w[i]![j]! - cs₂[i]![j]!
  let h (i j : Nat) := makeHint 95232 (-ct₀[i]![j]!) (r i j + ct₀[i]![j]!)
  let fz := places 4 fun i j => 131072 - 78 ≤ norm (z i j)
  let fr := places 4 fun i j => 95232 - 78 ≤ (lowBits 95232 (r i j)).natAbs
  let rest := [(List.range 4).flatMap fun i => bitPack 18 131072 fun j => centred (z i j), places 4 h]
  let bad := (∃ i < 4, ∃ j < 256, 95232 ≤ norm ct₀[i]![j]!) ∨ 80 < weight h
  return [ct, w₁, fz, fr] ++ if 1 ∈ fz ++ fr then [] else if bad then [[0]] else [1] :: rest
/-- The loop of Fips.passes, with one view for each attempt that is made. -/
def attempts (f : Nat → Orc (Option (Option Bytes))) (v : Nat → Orc (List Bytes)) : Nat → Nat → Orc (List (List Bytes))
  | 0, _ => pure []
  | n + 1, κ => do
    let x ← v κ
    match ← f κ with
    | some none => (attempts f v n (κ + 4)).map (x :: ·)
    | _ => pure [x]
def signMu (sk μ rnd : Bytes) : Orc (List (List Bytes)) := do
  let A ← expandA (sk.take 32)
  if ∃ a ∈ A, a.length < 256 then return []
  let ρ ← hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64
  let (s₁, s₂, t₀) := secrets sk
  attempts (pass A s₁ s₂ t₀ μ ρ) (attempt A s₁ s₂ t₀ μ ρ) 1024 0
/-- The call is refused for the length of its message. -/
def refused (ext : Bool) (M : Bytes) : Bool := ext && M.length != 64
def sign (ext : Bool) (M sk rnd : Bytes) : Orc (List (List Bytes)) :=
  if refused ext M then pure [] else if ext then signMu sk M rnd else do signMu sk (← hash .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd

/-! ### Reading the events of a call -/
/-- The reveals, split into attempts. -/
def parts : List Bytes → List (List Bytes)
  | ct :: w₁ :: fz :: fr :: l =>
    let n := if 1 ∈ fz ++ fr then 0 else if l.head? = some [1] then 3 else 1
    (ct :: w₁ :: fz :: fr :: l.take n) :: parts (l.drop n)
  | _ => []
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega
def reveals (l : List Ev) : List Bytes := l.filterMap fun | .reveal x => some x | _ => none
def answer (l : List Ev) : Bytes := (l.findSome? fun | .reply x _ => some x | _ => none).getD []
/-- What the quiet or the quick form shows of the attempt with the view v. -/
def narrow (quick accepted : Bool) (v : List Bytes) : Orc (List Bytes) := do
  let full := 256 ≤ (← sampleInBall v[0]!).2
  let rest := v.drop 5
  if !quick then return if accepted then [1] :: v[0]! :: rest else [[if full then 0 else 2]]
  return v[0]! :: if ¬ full then [] else if 1 ∈ v[3]! then [[0]] else if 1 ∈ v[2]! then [[1], [0]] else
    [1] :: [1] :: if accepted then [1] :: rest else [[0]]
/-- An attempt is accepted if it is the last one and the reply σ is a signature. -/
def narrowAll (quick : Bool) (σ : Bytes) : List (List Bytes) → Orc (List Bytes)
  | [] => pure []
  | v :: l => do pure ((← narrow quick (l.isEmpty && !σ.isEmpty) v) ++ (← narrowAll quick σ l))
/-- The events of the specification, from ρ and the events l of the signer that shows its attempts. -/
def cover (quick ext : Bool) (M ρ : Bytes) (l : List Ev) : Orc Signer.Events := do
  let u ← narrowAll quick (answer l) (parts (reveals l))
  return ((if refused ext M then [] else [ρ]) ++ u).map .reveal ++ [.reply (answer l) []]
end MlDsa.View
