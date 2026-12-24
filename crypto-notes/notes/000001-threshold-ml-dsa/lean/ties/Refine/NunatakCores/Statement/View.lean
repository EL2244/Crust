import Refine.NunatakCores.Statement.Values
import Refine.Mldsa.Statement.Samplers
import Rust.NunatakCores.Funs.View
/-! # What an attempt has shown, and the tests on it

Section 4 of specs/nunatak-cores.md, as far as signers and the coordinator compute alike. Coefficient j of polynomial i is place 256 i + j. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)

/-- The value at place l, and the vector with given values at its places. -/
def place {α : Type} [Inhabited α] {n : ℕ} (v : Vector (Vector α 256) n) (l : ℕ) : α := (v[l / 256]!)[l % 256]!
def byPlace {α : Type} (n : ℕ) (f : ℕ → α) : Vector (Vector α 256) n := Vector.ofFn fun i => Vector.ofFn fun j => f (256 * i + j)
/-- G = 2γ₂, γ₂, β and B = γ₁ - β - 1. -/
abbrev G : ℤ := 523776
abbrev γ₂ : ℤ := 261888
abbrev β : ℤ := 196
abbrev B : ℤ := 524091

/-- The constants of the tests under the profile p and the vector t. -/
structure IsLimits (L : view.Limits) (p : Profile) (t : Vector Rq 6) : Prop where
  profile : L.profile = p
  nonce : L.ranges.1.val.map ranges = (List.range 1280).map (atNonce p)
  core : L.ranges.2.val.map ranges = (List.range 1536).map (atCore p)
  t0 : ∀ i : Fin 6, si L.t0.val[i.val]! = t[i].map fun x => (power2Round x).2
  slots : L.slots.val.length = p.slots.val
  slot : ∀ s (h : s < L.slots.val.length), pairs L.slots.val[s].1 = runs p (block p) s ∧ L.slots.val[s].2.val.length = 24 ∧
    ∀ l < 1536, bit L.slots.val[s].2.val l = decide (slotOf p (block p) (l % block p) = s)
  without : L.without.val = 0

/-- Bytes of the common part of the reply to a step, and bytes that a signer sends in it. -/
def replyBytes (p : Profile) (step : ℕ) : ℕ := if step = 0 then 768 else if step ≤ p.stages.val then block p * 23 / 8 else 3680
def sentBytes (p : Profile) (step : ℕ) : ℕ :=
  if step ≤ p.stages.val then replyBytes p step else if step = p.stages.val + 1 then 3680 + 64 * p.f.val
  else 160 * (releaseBits p).getD 23

/-- μ; x₀, the public top digits and ϱ by place; the reply to the top, w₁, the commitment hash with zeros up to 64 bytes, and c; the
sums of the blocks, ψ' - x₀; and ψ. -/
@[ext] structure Shown where
  mu : Bytes
  x0 : List ℕ
  high : List ℕ
  rest : List ℤ
  top : Bytes
  w1 : Vector R 6
  ct : Bytes
  c : Rq
  low : Vector Rq 6
  psi : Vector Rq 5
def shown (v : view.View) : Shown := ⟨bytes v.mu.val, nats v.x0.val, nats v.high.val, ints v.rest.val, bytes v.top.val, vi v.w1.val 6,
  bytes v.c_tilde.val, rq v.c, vq v.low.val 6, vq v.psi.val 5⟩
/-- The lengths and ranges that a view keeps. -/
structure FitView (v : view.View) : Prop where
  x0 : v.x0.val.length = 1536 ∧ Red v.x0.val
  high : v.high.val.length = 1536 ∧ ∀ x ∈ v.high.val, x.val < 16
  rest : v.rest.val.length = 1536 ∧ ∀ x ∈ v.rest.val, |x.val| ≤ 2 ^ 23
  top : v.top.val.length = 0 ∨ v.top.val.length = 768
  w1 : AllUnder 16 v.w1.val 6
  c : Mldsa.Red v.c ∧ norm1 (centre1 (rq v.c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq v.c))[j].natAbs ≤ 49
  low : AllRed v.low.val 6
  psi : AllRed v.psi.val 5

/-- The view at Start, from D (exact form) or J (coarse form) and μ. -/
def opening (p : Profile) (difference : List ℕ) (mu : Bytes) : Shown where
  mu := mu
  x0 := difference.map fun d => if p.form = .Exact then 16 * d % q else 16 * cell p * d % q
  high := difference.map fun d =>
    (if p.form = .Exact then nearest d p.middle.val / 2 ^ p.middle.val else d / 2 ^ (p.cell_bits.val - 4)) % 16
  rest := difference.map fun d => if p.form = .Exact then remainder d p.middle.val else 0
  top := []
  w1 := byPlace 6 0
  ct := List.replicate 64 0
  c := .replicate 256 0
  low := byPlace 6 0
  psi := byPlace 5 0

/-! ## Tests -/
section
variable (p : Profile) (t : Vector Rq 6) (s : Shown)
/-- ψ' at place l. -/
def lowPart (l : ℕ) : ℤ := (place s.low l + s.x0[l]!).val
/-- r⁺ and r⁻ in the exact form, and twice ⌊(ψ' + w₁) / 16⌋ - γ₂ in the coarse form. -/
def ends (l : ℕ) : ℤ × ℤ :=
  let v := lowPart s l + place s.w1 l - 8 * G
  if p.form = .Coarse then (v / 16, v / 16)
  else (v / 16 + (atCore p l).centres.2, ⌈((v - 15 * T p : ℤ) / 16 : ℚ)⌉ - maskSum p 2 + (atCore p l).centres.2)
/-- The block of stage i passes. In the coarse form ϱ is zero. -/
def BlockPasses (i : ℕ) : Prop := ∀ l, i * block p ≤ l → l < (i + 1) * block p →
  s.rest[l]! + (atCore p l).block.2 + 16 * β ≤ lowPart s l ∧ lowPart s l < s.rest[l]! + q - (atCore p l).block.1 - 16 * β ∧
  (p.form = .Exact → β - γ₂ < (ends p s l).2 ∧ (ends p s l).1 < γ₂ - β)
/-- c t₀ over the integers. -/
def shift : Vector R 6 := t.map fun x => intProduct (centre1 s.c) (x.map fun y => (power2Round y).2)
def HintsPass : Prop :=
  ((Finset.range 1536).filter fun l => γ₂ < (ends p s l).1 + place (shift t s) l ∨ (ends p s l).2 + place (shift t s) l ≤ -γ₂).card ≤ 55
def NoncePasses : Prop := ∀ l < 1280, let ψ : ℤ := (place s.psi l).val; let κ := atNonce p l
  κ.nonce.2 + 8 * β ≤ ψ ∧ ψ < q - κ.nonce.1 - 8 * β ∧
  (p.form = .Exact → 8 * (G + maskSum p 0 - κ.centres.1 - B) + 7 * T p ≤ ψ ∧ ψ < 8 * (G - κ.centres.1 + B) - 6)

/-- The reply to the top holds the four digits of W, digit by digit. It gives w₁, the commitment hash and c. -/
def afterTop (reply : Bytes) : Shown :=
  let w1 : Vector R 6 := byPlace 6 fun l =>
    ((s.high[l]! + ∑ e ∈ Finset.range 4, 2 ^ e * ((number reply).testBit (1536 * e + l)).toNat) % 16 : ℕ)
  let ct := real.h (s.mu ++ w1Encode ml65 w1) 48
  { s with top := reply, w1 := w1, ct := ct ++ List.replicate 16 0, c := toRq (ballLoop real used 49 ct).1 }
/-- The common part of the reply to a step before the release: the new view, and whether the attempt goes on. -/
def take (step : ℕ) (reply : Bytes) : Except seed_engine.Abort (Shown × Bool) :=
  if reply.length ≠ replyBytes p step then .error .Malformed
  else if step = 0 then let s' := afterTop s reply; .ok (s', (sampleInBall ml65 real used (s'.ct.take 48)).isSome)
  else if p.stages.val < step then (orElse .Malformed (unpackQ 1280 reply)).map fun sums =>
    let s' := { s with psi := byPlace 5 fun l => (sums[l]! : ℕ) }
    (s', decide (NoncePasses p s'))
  else (orElse .Malformed (unpackQ (block p) reply)).map fun sums =>
    let first := (step - 1) * block p
    let s' := { s with low := byPlace 6 fun l => if first ≤ l ∧ l < first + block p then (sums[l - first]! : ℕ) else place s.low l }
    (s', decide (BlockPasses p s' (step - 1) ∧ (step < p.stages.val ∨ HintsPass p t s')))
/-- z from g and the sum of the releases, or none if 8 does not divide a numerator. The coarse form reads the sum from -32 T on. -/
def response (g released : List ℕ) : Option (Vector Rq 5) :=
  let sum (l : ℕ) : ℤ := if p.form = .Coarse then ((released[l]! + 32 * T p) % 2 ^ (releaseBits p).getD 23 : ℕ) - 32 * T p else released[l]!
  let top (l : ℕ) : ℤ := (place s.psi l).val + g[l]! - sum l
  if ∀ l < 1280, 8 ∣ top l then some (byPlace 5 fun l => (top l / 8 - G + (atNonce p l).centres.1 : ℤ)) else none
end

/-- **The constants under a key.** All rules are in force. -/
def OnLimits : Prop := Words64 →
  (∀ g : key.Group, Row g.profile → AllRed g.t.val 6 → view.Limits.new g ⦃ L => IsLimits L g.profile (vq g.t.val 6) ⦄) ∧
  (∀ L rule, view.Limits.holds L rule ⦃ r => r = true ⦄) ∧
  ∀ L p t, Row p → IsLimits L p t → ∀ step : Usize,
    view.Limits.reply_bytes L step ⦃ r => r.val = replyBytes p step.val ⦄ ∧ view.Limits.sent_bytes L step ⦃ r => r.val = sentBytes p step.val ⦄

/-- **Views.** new takes any words, and take any step and any bytes. A refusal leaves the view as it was. The reading loses nothing. -/
def OnViews : Prop := Words64 → ∀ L p t, Row p → IsLimits L p t →
  (∀ (difference : Slice U32) (mu : Array U8 64#usize), difference.val.length = 1536 →
    view.View.new L difference mu ⦃ v => FitView v ∧ shown v = opening p (nats difference.val) (bytes mu.val) ⦄) ∧
  (∀ v, FitView v → ∀ (step : Usize) (reply : Slice U8), view.View.take v L step reply ⦃ r v' => FitView v' ∧
    match take p t (shown v) step.val (bytes reply.val) with
    | .ok (s, b) => r = .Ok b ∧ shown v' = s
    | .error e => r = .Err e ∧ v' = v ⦄) ∧
  (∀ v, FitView v → ∀ (g : Slice U8) (released : Slice U32), 1280 ≤ g.val.length → 1280 ≤ released.val.length →
    view.View.response v L g released ⦃ r => r.map (vq ·.val 5) = response p (shown v) (nats g.val) (nats released.val) ∧
      ∀ z ∈ r, AllRed z.val 5 ⦄) ∧
  ∀ v v', FitView v → FitView v' → shown v = shown v' → v = v'

end Refine.NunatakCores
