import Signer.Game
import Fips.Sign
import Fips.Use
/-! What the entries compute and reveal, on polynomials. -/
namespace MlDsa.Signer.Spec
open Skel Classical
open Problems (Mat polysQ abar tab)
open Sig.Polys (Rq coef toq matVec)
open Fips (bitPack bitUnpack)
open Sig.Encode (w1Encode sigEncode weight)
open Rounding (power2Round highBits lowBits makeHint)

/-- Vectors are flat: entry n is coefficient n mod 256 of polynomial n / 256. -/
def flat (p : Nat → Rq) (n : Nat) : Int := coef (p (n / 256)) (n % 256)
def cent (p : Nat → Rq) (n : Nat) : Int := Sig.cmod (flat p n) 8380417
def rows (v : Nat → Int) (i j : Nat) : Int := v (256 * i + j)
/-- BitPack of n polynomials, and BitUnpack from byte o on. -/
def packed (c : Nat) (b : Int) (n : Nat) (v : Nat → Int) : Bytes := (List.range n).flatMap fun i => bitPack c b (rows v i)
def unpacked (c : Nat) (b : Int) (x : Bytes) (o n : Nat) : Int :=
  bitUnpack c b ((x.drop (o + 32 * c * (n / 256))).take (32 * c)) (n % 256)
def Short {α : Type} (A : List (List α)) : Prop := ∃ a ∈ A, a.length < 256

/-! ### Key generation -/
/-- Which halves of the bytes RejBoundedPoly accepts. -/
def pattern (s : Bytes) : List Nat := s.map fun b => (if b % 16 < 15 then 1 else 0) + if b / 16 < 15 then 2 else 0
def secret (ss : List Bytes) (n : Nat) : Int := (Fips.halves (ss.getD (n / 256) [])).getD (n % 256) 0
def pkOf (ρ : Bytes) (t : Nat → Int) : Bytes := Sig.Codec.pkEncode ρ fun i j => (power2Round (rows t i j)).1.toNat
def skOf (ρ K tr : Bytes) (s t : Nat → Int) : Bytes := ρ ++ K ++ tr ++ packed 3 2 15 s ++ packed 13 4096 8 fun n => (power2Round (t n)).2
noncomputable def keygen (ξ : Bytes) : Orc Events := do
  let x ← hash .shake256 (ξ ++ [8, 7]) 128
  let A ← Fips.expandA (x.take 32)
  let ss ← (List.range 15).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512
  let shown : Events := .reveal (x.take 32) :: ss.map fun s => .reveal (pattern s)
  if Short A ∨ Short (ss.map Fips.halves) then return shown ++ [.reply [] []]
  let t := flat (abar (Fips.matrix A) (polysQ (secret ss)))
  let pk := pkOf (x.take 32) t
  let tr ← hash .shake256 pk 64
  return shown ++ [.reveal (pk.drop 32), .reply pk (skOf (x.take 32) (x.drop 96) tr (secret ss) t)]

/-! ### Signing -/
def high (w : Nat → Rq) : Bytes := w1Encode fun i j => highBits 261888 (coef (w i) j)
/-- The coefficients of z and of LowBits(r) that fail their tests. b lowers the bound on z. -/
def failZ (b : Nat) (z : Nat → Int) : List Bool := tab 1792 fun n => decide (524168 - b ≤ (z n).natAbs)
def failR (r : Nat → Rq) : List Bool := tab 2048 fun n => decide (261768 ≤ (lowBits 261888 (flat r n)).natAbs)
def hint (ct₀ r : Nat → Rq) (i j : Nat) : Bool := makeHint 261888 (-coef (ct₀ i) j) (coef (r i) j + coef (ct₀ i) j)
def hintOk (ct₀ r : Nat → Rq) : Prop := (∀ n < 2048, (cent ct₀ n).natAbs < 261888) ∧ weight (hint ct₀ r) ≤ 75
/-- One attempt of the loop: c~, whether SampleInBall was complete, the tests on z, on LowBits and on the hint, z and h. -/
structure Pass where
  ct : Bytes
  (full okZ okR okH : Bool)
  z : Nat → Int
  h : Nat → Nat → Bool
namespace Pass
variable (p : Pass)
def accepts : Bool := p.full && p.okZ && p.okR && p.okH
def stops : Bool := !p.full || p.accepts
def bit (b : Bool) : Ev := .reveal [b.toNat]
def rest : Events := [.reveal (packed 20 524288 7 p.z), .reveal (tab 2048 fun n => (p.h (n / 256) (n % 256)).toNat)]
/-- The quiet form shows one value for an attempt that does not accept: 0, or 2 if SampleInBall ran out. The quick form shows c~ and the
results of the tests up to the first that fails. -/
def shows : Bool → Events
  | false => if p.accepts then [.reveal [1], .reveal p.ct] ++ p.rest else [.reveal [if p.full then 0 else 2]]
  | true => .reveal p.ct :: if !p.full then [] else bit p.okR :: if !p.okR then [] else bit p.okZ :: if !p.okZ then [] else
      bit p.okH :: if !p.okH then [] else p.rest
def sig : Bytes := if p.accepts then sigEncode p.ct (rows p.z) p.h else []
end Pass
/-- The events of a list of attempts, and the reply. -/
def events (quick : Bool) (l : List Pass) : Events := l.flatMap (·.shows quick) ++ [.reply (l.getLast?.elim [] (·.sig)) []]
/-- At most n attempts, up to the first that stops. -/
def upTo {Q A α : Type} (stops : α → Bool) (f : Nat → Prog Q A α) : Nat → Nat → Prog Q A (List α)
  | 0, _ => .ret []
  | n + 1, κ => (f κ).bind fun p => if stops p then .ret [p] else (upTo stops f n (κ + 7)).map (p :: ·)
def mask (ρ : Bytes) (κ : Nat) : Orc (Nat → Int) := do
  let v ← (List.range 7).mapM fun r => hash .shake256 (ρ ++ [(κ + r) % 256, (κ + r) / 256]) 640
  pure (unpacked 20 524288 v.flatten 0)
noncomputable def pass (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Orc Pass := do
  let y ← mask ρ κ
  let w := matVec A (polysQ y)
  let ct ← hash .shake256 (μ ++ high w) 64
  let b ← Fips.sampleInBall ct
  let c := toq (.ofCoeffs b.1)
  let z := cent fun l => polysQ y l + c * polysQ s l
  let r := fun i => w i - c * polysQ s (7 + i)
  let ct₀ := fun i => c * polysQ t₀ i
  pure ⟨ct, decide (256 ≤ b.2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
noncomputable def signMu (quick : Bool) (sk μ rnd : Bytes) : Orc Events := do
  let A ← Fips.expandA (sk.take 32)
  if Short A then return [.reveal (sk.take 32), .reply [] []]
  let ρ ← hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64
  let l ← upTo Pass.stops (pass (Fips.matrix A) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ ρ) 1024 0
  return .reveal (sk.take 32) :: events quick l
noncomputable def sign (quick ext : Bool) (sk M rnd : Bytes) : Orc Events :=
  if ext then if M.length = 64 then signMu quick sk M rnd else pure [.reply [] []]
  else if M = [] then pure [.reply [] []] else do signMu quick sk (← hash .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd

noncomputable def exec : Exec
  | .keygen, [_, _, _, ξ] => keygen ξ
  | .sign quick ext, [_, M, sk, rnd] => sign quick ext sk M rnd
  | _, _ => pure []
end MlDsa.Signer.Spec
