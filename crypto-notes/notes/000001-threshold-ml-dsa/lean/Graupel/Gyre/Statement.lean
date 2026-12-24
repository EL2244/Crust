import Gyre.Online.Statement
/-! # Encrypted Gyre: the integers of one attempt

Encrypted Gyre runs the Gyre circuit's work before the message under Graupel's threshold encryption. This file takes the
encryption as exact and defines the integers of one attempt, at the parameters of ML-DSA-65.

An attempt holds a wide nonce `y₀` below `M = 2^20 - 2^10`, a rounding mask `R` below `q`, a dither `u` below 16 and two short
masks `m` and `m'`. The nonce of the signature is `y = y₀ - M/2 - m`. Put `x = 16 (A y + m' + ν₀) + u` modulo `q`, with
`ν₀ = γ₂ - 4`. The parties open `D = x - R` before the message. On a message they open a digit `w₁°` that gives the high bits,
then `ψ` and `χ`, which hold `c s₁` and `c s₂`, and the mask `m` if a public test passes. A coordinator adds the parties'
messages and returns each sum, so the parties hold only its claims. They release `m` under a lock that opens if a vector `δ`
of differences is zero.

The file holds definitions alone, which `Graupel.Gyre.Online.Statement` imports: the draws and the view of an attempt, the coordinator's claims, the public
test, the differences `δ`, the attempt on true replies, the openings that Fit rebuilds from a stock signature, one pass of the stock signer's loop and the
factor `κ`.

It states no claim on them, no game and no reduction, and no bound on forgery covers this form, on true or on false replies. The shared lemma `Wrapped.Claim`
does not give such a bound, since
it fixes `κ = (2^23/q)^1280` and a pass rate
of `19/100`, which are both below the values here.

Three premises of the model. The types hold the ranges of `y₀`, `R` and `u`, which in the protocol means that the flags of good
slots are true. An attempt meets one agreed claim on each value and one challenge: two challenges on one draw show
`(c - c') s₁`, and the protocol's pads and one-time state must rule them out. All of `t` is public: the test
and Fit read `t₀`, which FIPS 204 keeps in the secret key, so the stock game to compare with shows `t` in full, and
`Common.LowBits`, which removes `t₀` from it, is not composed here. Claims on `D`, `ψ` and `χ` are natural numbers, so that a claim
above its modulus can be stated, and a claim on the digit has four bits.

Not covered: the encryption and its noise, the generator of the integers, flags and routing, shares, pads, the lock itself
and its random weights, split views, reuse of an attempt, several attempts, the packing of `w₁°` and `m` for sending, the form
that sends `ψ` and `χ` apart, and the rate of acceptance. -/
noncomputable section
namespace Graupel.Gyre
open Classical Finset Common
open LowerBounds.Exact (law fixedHash)
open _root_.Gyre.Online (maskSample)
open scoped BigOperators ENNReal

/-! ## One attempt -/

/-- The modulus `M = 2^20 - 2^10` of the response. Half of it is `523776`. -/
abbrev M : ℕ := 1047552
/-- The wide values of an attempt: `y₀`, the dither `u` and the rounding mask `R`. -/
structure Wide where (y : Vec 5 (ZMod M)) (u : Vec 6 (ZMod 16)) (r : Vec 6 Fq)
/-- The wide values are uniform and independent. -/
def wide : PMF Wide := do pure ⟨← unif _, ← unif _, ← unif _⟩
/-- The part `9 u + 125 k - 505` of the mask `m`, for `u` uniform below 16 and `k` uniform below 8. This `u` comes from the
nonce's slots and is not the dither. -/
def widening : PMF (Vec 5 ℤ) := do
  let u ← boxInt 5 0 15; let k ← boxInt 5 0 7
  pure fun i => 9 * u i + 125 * k i - 505
/-- The masks `(m, m')`: `m = k' + 9 u + 125 k - 505` in `[-509, 509]`, with `k'` and `m'` uniform on `[-4, 4]`. -/
def masks : PMF Pair := do pure ((← boxInt 5 (-4) 8) + (← widening), ← boxInt 6 (-4) 8)

/-- The value `D = x - R` that opens before the message, where `x = 16 (A (y₀ - M/2) - b + ν₀) + u` for `b = A m - m'`. -/
def opened (A : Mat) (b : Vec 6 Fq) (a : Wide) : Vec 6 Fq := fun k =>
  16 * (A.app (fun i => ((a.y i).val : Fq) - 523776) k - b k + 261884) + ((a.u k).val : Fq) - a.r k
/-- The digit `w₁° = (u - R + wrap) mod 16`, where `wrap` says that `R ≥ 2^7 ⌊(q - D)/2^7⌋` for the claimed value `D`. -/
def digit (a : Wide) (d : Vec 6 ℕ) : Vec 6 (ZMod 16) := fun k =>
  a.u k - (a.r k).val + if 2 ^ 7 * (((q : ℤ) - d k) / 2 ^ 7) ≤ (a.r k).val then 1 else 0
/-- On the first 1,280 places one value `y₀ + c s₁ + M (R - 16 c s₂)` opens modulo `q M`, and is read as `ψ + M χ`. -/
def packed (s : Pair) (c : Fin 256 → ℤ) (a : Wide) (i : Fin (5 * 256)) : ℕ :=
  let k : Fin (6 * 256) := i.castLE (by norm_num)
  (((a.y i).val + scale c s.1 i + M * ((a.r k).val - 16 * scale c s.2 k) : ℤ) : ZMod (q * M)).val
/-- The values that open on a message: `w₁°`, `ψ` and `χ`. -/
abbrev View := Vec 6 (ZMod 16) × Vec 5 (ZMod M) × Vec 6 Fq
/-- The true view under the key `s`, for the claimed value `D` and the challenge `c`. On the last 256 places
`χ = R - 16 c s₂` opens alone, modulo `q`. -/
def view (s : Pair) (c : Fin 256 → ℤ) (a : Wide) (d : Vec 6 ℕ) : View :=
  (digit a d, fun i => packed s c a i, fun k =>
    if h : k.val < 5 * 256 then (packed s c a ⟨k, h⟩ / M : ℕ) else a.r k - 16 * (scale c s.2 k : ℤ))

/-! ## Claims, the test and the lock's differences -/

/-- What the coordinator returns for `D`, `w₁°`, `ψ` and `χ`. -/
structure Claims where (d : Vec 6 ℕ) (w : Vec 6 (ZMod 16)) (psi : Vec 5 ℕ) (chi : Vec 6 ℕ)
/-- The representatives in `[0, n)`. -/
def vals {l n : ℕ} (v : Vec l (ZMod n)) : Vec l ℕ := fun i => (v i).val
/-- The claims that state the value `D` and the view `v`. -/
def Claims.of (d : Vec 6 Fq) (v : View) : Claims := ⟨vals d, v.1, vals v.2.1, vals v.2.2⟩
/-- The high bits `w₁ = (w₁° - D) mod 16`, from which the challenge is computed. -/
def highOf (d : Vec 6 ℕ) (w : Vec 6 (ZMod 16)) : Vec 6 (ZMod 16) := fun k => w k - d k
/-- `ψ' = (D + χ) mod q`. -/
def Claims.sum (cl : Claims) : Vec 6 ℕ := fun k => (cl.d k + cl.chi k) % q
/-- `ν = ⌊(ψ' + w₁)/16⌋ - ν₀`, which is `LowBits(A z - c t) + m'` in an accepted attempt. -/
def Claims.nu (cl : Claims) : Vec 6 ℤ := fun k => ((cl.sum k + (highOf cl.d cl.w k).val) / 16 : ℕ) - 261884
/-- The public test. Each `ψ` keeps `β` away from both ends, each `|ν|` is at most `261687 = γ₂ - β - 1 - 4`,
and at most 55 coefficients take a hint for some `m'`. -/
def Test (t : Vec 6 Fq) (c : Fin 256 → ℤ) (cl : Claims) : Prop :=
  let e := scale c (low t)
  (∀ i, 196 ≤ cl.psi i ∧ cl.psi i < M - 196) ∧ (∀ k, |cl.nu k| ≤ 261687) ∧
  #{k | 261888 < cl.nu k + 4 + e k ∨ cl.nu k - 4 + e k ≤ -261888} ≤ 55
/-- The four vectors of differences modulo `q` that the lock checks, with `t = A s₁ + s₂` and `b = A m - m'`. -/
def delta (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (b : Vec 6 Fq) (a : Wide) (cl : Claims) :
    Vec 5 Fq × Vec 6 Fq × Vec 6 Fq × Vec 6 Fq :=
  (fun i => (a.y i).val + (scale c s.1 i : ℤ) - cl.psi i,
   fun k => a.r k - 16 * (scale c s.2 k : ℤ) - cl.chi k,
   fun k => -16 * b k + (a.u k).val -
     (cl.sum k - 16 * (A.app (fun i => (cl.psi i : Fq) - 523776) k - scale c (image A s) k + 261884)),
   fun k => (a.u k).val - (((highOf cl.d cl.w k).val + cl.sum k) % 16 : ℕ))

/-! ## The attempt on true replies, and its simulation from a stock signature -/

/-- `c~` under a fixed function `H` in place of the hash. The challenge is `sampleInBall (H c~)`. -/
def commitment (H : Bytes → Out) (mu : Bytes) (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) : Bytes :=
  take 48 (H (mu ++ w1Encode (highOf (vals d) w)))
/-- The value `D` and the view with `b` in place of `A m - m'`. The digit is computed on the claim `reply D`, and `ψ` and `χ`
on a challenge that may depend on `D` and the digit in any way. -/
def seen (A : Mat) (s : Pair) (b : Vec 6 Fq) (reply : Vec 6 Fq → Vec 6 ℕ)
    (chal : Vec 6 Fq → Vec 6 (ZMod 16) → Fin 256 → ℤ) (a : Wide) : Vec 6 Fq × View :=
  let d := opened A b a
  (d, view s (chal d (digit a (reply d))) a (reply d))
/-- What an attempt shows after `D`: its view, and the mask `m` if the test passes. -/
abbrev Shown := View × Option (Vec 5 ℤ)
/-- The signature of an accepted attempt, `z = ψ - M/2 - m` with the hints, which anyone computes from the openings. -/
def signature (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (cl : Claims) (m : Vec 5 ℤ) : Sig :=
  let z : Vec 5 Fq := fun i => (cl.psi i : Fq) - 523776 - m i
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ highOf cl.d cl.w k⟩
/-- An attempt on `μ` with true replies, on drawn values: `D`, what it shows, and its signature if it is accepted. -/
def outcome (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (m : Pair) (a : Wide) : Vec 6 Fq × Shown × Option Sig :=
  let (d, v) := seen A s (maskSample A m) vals (fun d w => sampleInBall (H (commitment H mu d w))) a
  let ct := commitment H mu d v.1
  let c := sampleInBall (H ct)
  (d, if Test (image A s) c (.of d v) then ((v, some m.1), some (signature A (image A s) ct c (.of d v) m.1))
    else ((v, none), none))
/-- One attempt. -/
def attempt (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) : PMF (Vec 6 Fq × Shown × Option Sig) := do
  pure (outcome H A s mu (← masks) (← wide))
/-- The openings after `D`, rebuilt with no key from a stock signature, masks and a dither. They are kept if `ψ` lies in
`[0, M)` as an integer and the test passes. -/
def rebuilt (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) (m : Pair) (u : Vec 6 (ZMod 16)) : Option Shown :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => centred σ.z i + m.1 i + 523776
  let v : View := (fun k => highBits r k + (d k).val, fun i => psi i, fun k =>
    16 * (lowBits r k + m.2 k + 261884) + ((u k).val : Fq) - ((highBits r k).val : Fq) - d k)
  if (∀ i, 0 ≤ psi i ∧ psi i < M) ∧ Test t c (.of d v) then some (v, some m.1) else none
/-- Fit draws masks and a dither, and rebuilds the openings. -/
def fit (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (σ : Sig) : PMF (Option Shown) := do
  pure (rebuilt H A t d σ (← masks) (← unif _))
/-- One pass of the stock signer's loop on the nonce `y`: the body of `Stock.attempt` after its draw. -/
def pass (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 ℤ) : Option Sig :=
  let w := A.app (modq y)
  let ct := take 48 (H (mu ++ w1Encode (highBits w)))
  let c := sampleInBall (H ct)
  let z := modq y + scale c (modq s.1)
  let r := w - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧ weight h ≤ 55
    then some ⟨ct, z, h⟩ else none
/-- One accepted attempt stands for `κ = (2^20/M)^1280` passes of the stock loop that sign and fit. -/
def kappa : ℝ := (2 ^ 20 / M) ^ 1280


end Graupel.Gyre
