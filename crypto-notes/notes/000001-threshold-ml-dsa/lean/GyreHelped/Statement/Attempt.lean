import Wrapped.Statement
/-! # helped Gyre: one attempt

In helped Gyre a committee of helpers prepares attempts on packed shares, before any message and with no key, and
hands each one off to `T` signers as additive shares. The circuit runs on packed shares, with one attempt in each lane,
and compares by quadratic characters where Gyre's compares by bits, but it computes Gyre's attempt up to three constants and one new clause of the test.
For one attempt it leaves a wide nonce `ξ`, uniform modulo `q`, a dither `u`, two short masks `m` and `m'`, and one opened value `D = x - R`,
where `R` is a uniform mask and

  `x = 16 (A (y - m) + m' + γ₂) + u`,  with `y = ⌊ξ/8⌋ - 523776`.

On a message the signers open, in turn, the digits `E` that give the high bits `w₁ = (-D - E) mod 16`, then
`ψ = ξ + 8 c s₁` and `ψ' = x - 16 c s₂` for the challenge `c` of `w₁`, and the mask `m` if the public test passes. Anyone then
computes the signature: `z = ⌊ψ/8⌋ - 523776 - m`, and the hints from `w₁`.

This file takes the preparation as ideal: the adversary names `D`, and the other values are drawn when the message comes.
The property Ahead of the circuit (`GyreHelped.Statement.Ahead`) says that all that opens before the message is
independent of `(ξ, m, m', u)`; joining it to the games built on this attempt is step 2 of the proof in `proofs/gyre-helped.md`.

The attempt differs from Gyre's (`Gyre.Online`) in three places. Write `b = A m - m'` for the masks' image.
* The mask `m` is uniform on `[-292, 283]` in place of `[-288, 287]`: the circuit makes it as `U[-4, 4] + 9 U[-32, 31]`.
* The constant inside `x` is `γ₂ = 261888` in place of `261880`.
* The rounding reads `x` in the window `[o, o + q)`, where `o = D + 1024 ⌊(q - D + 512)/1024⌋ - q` lies in `[-511, 512]`; in
  Gyre the offset moves in steps of `256` and lies in `(-256, 0]`. So the public test has a new clause, (T1), which keeps
  `ψ'` `16β` inside that window. In Gyre the same fact follows from (T2).

This file states the facts behind the four properties that `Wrapped` asks of an attempt (Masks, Uniform, Fit and
Rare; Masks holds by the definition of `attempt`): an accepted attempt shows what a stock pass that signs and fits shows,
`kappa` times as likely (`OneLaw`), on a uniform `b` the view is uniform (`UniformView`), and a uniform view seldom passes
(`Rare`). Beside them, every accepted attempt signs (`Signs`), and the masks' law widens the key's (`Widens`). -/
noncomputable section
namespace GyreHelped
open Classical Finset Function Common
open LowerBounds.Exact (fixedHash)
open Gyre.Online (View Shown signature kappa)
open scoped BigOperators ENNReal

/-! ## One attempt -/

/-- The law of `(m, -m')`: `m` uniform on the 576 values of `[-292, 283]`, and `m'` uniform on the 18 values of `[-9, 8]`. -/
def maskKey : PMF Pair := do pure (← boxInt 5 (-292) 575, ← boxInt 6 (-8) 17)
/-- The offset `o = D + 1024 ⌊(q - D + 512)/1024⌋ - q`, in `[-511, 512]`, that the opened value `D` fixes. Since
`o ≡ D - q (mod 1024)` and `o` lies in a range of 1,024 values, a signer computes it from `D mod 1024`. -/
def offset (d : Fq) : ℤ := d.val + 2 ^ 10 * ((q - d.val + 512) / 2 ^ 10 : ℕ) - q
/-- The representative of `x` in `[o, o + q)`, for the offset `o` of `D`. -/
def lift (d x : Fq) : ℤ := offset d + (x - offset d).val
/-- `x = 16 (A y - b + γ₂) + u`, for `y = ⌊ξ/8⌋ - 523776` and `b = A m - m'`. -/
def scaled (A : Mat) (xi : Vec 5 Fq) (b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k =>
  16 * (A.app (fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776) k - b k + 261888) + ((u k).val : Fq)
/-- The high bits that the rounding gives: `w₁ = (u - X) mod 16` for the lift `X` of `x`. Since `16 · 2γ₂ = q - 1`, they
are a residue modulo 16. In a rejected attempt they may differ from HighBits near the end of a cell. -/
def rounded (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 (ZMod 16) := fun k => u k - lift (d k) (x k)
/-- The digits that round 1 opens: `E = (-D - w₁) mod 16`, read in `[0, 16)`. -/
def digits (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => ((-(((d k).val : ZMod 16)) - w1 k).val : Fq)
/-- The high bits `w₁ = (-D - E) mod 16` that a signer reads from `D` and opened or claimed digits `E`. -/
def highOf (d e : Vec 6 Fq) : Vec 6 (ZMod 16) := fun k => -(((d k).val : ZMod 16)) - (((e k).val : ZMod 16))
/-- The public test, for the offsets of `D`, on the view `(w₁, ψ, ψ')`. Put `v = ⌊(ψ' + w₁)/16⌋ - γ₂`, which is
`LowBits(A z - c t) + m'` in an accepted attempt.
* (T1) Each `ψ'` keeps `16β` inside the window `[o, o + q)`, so that `ψ' + 16 c s₂` is the lift of `x`.
* (T2) Each `v` lies in a window that is narrowed by the width of `m'`.
* (T3) At most 55 coefficients take a hint for some `m'`.
* (T4) Each `ψ` keeps `8β` away from both ends. -/
def Passes (d t : Vec 6 Fq) (c : Fin 256 → ℤ) (view : View) : Prop :=
  let v (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261888
  let e := scale c (low t)
  (∀ k, offset (d k) + 16 * 196 ≤ ((view.2.2 k).val : ℤ) ∧ ((view.2.2 k).val : ℤ) < offset (d k) + q - 16 * 196) ∧
  (∀ k, -261683 ≤ v k ∧ v k ≤ 261682) ∧
  #{k | 261888 < v k + 9 + e k ∨ v k - 8 + e k ≤ -261888} ≤ 55 ∧
  (∀ i, 8 * 196 ≤ (view.2.1 i).val ∧ (view.2.1 i).val < q - 8 * 196)

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The view under the key `s`, after the opened value `D`, with `b` in place of `A m - m'`, beside `c~` and `c`. -/
def view (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) : Prog Q R (View × Bytes × (Fin 256 → ℤ)) := do
  let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16)))
  let x := scaled A xi b u
  let w1 := rounded d x u
  let (ct, c) ← challengeOf hash mu w1
  pure ((w1, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)), ct, c)
/-- One attempt on `μ` after the opened value `D`: what it shows, and its signature if it is accepted. -/
def attempt (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let e ← sample maskKey
  let (v, ct, c) ← view hash A s (image A e) d mu
  pure (if Passes d (image A s) c v then ((v, some e.1), some (signature A (image A s) ct c v e.1))
    else ((v, none), none))
/-- Fit: draws masks, a dither and the low bits of `ξ` beside a stock signature, rebuilds the openings after `D`, and keeps
them if they pass the test. -/
def fit (A : Mat) (t d : Vec 6 Fq) (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let e ← sample maskKey; let l ← sample (boxInt 5 0 7); let u ← sample (unif (Vec 6 (ZMod 16)))
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + e.1 i + 523776) + l i
  let v : View := (highBits r, modq psi,
    fun k => 16 * (lowBits r k - e.2 k + 261888) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  pure (if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ Passes d t c v then some (v, some e.1) else none)
end Attempt

/-! ## The properties of one attempt -/

/-- **Signs.** Every accepted attempt gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (d : Vec 6 Fq) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := fixedHash H
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← attempt hash a.2 s d (← digest hash pk m)
    r.2.elim (pure True) (accepts hash 55 pk m)) = 1
/-- **One law.** An accepted attempt shows what a stock pass that signs and fits shows, and is `kappa = (2^23/q)^1280` times as
likely. So every signature of this signer is one that a stock signer gives. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (x : Shown) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := fixedHash H
  Env.closed.Pr ((· = (x, some σ)) <$> attempt hash A s d mu) = kappa * Env.closed.Pr (do
    let answer ← Stock.attempt hash 55 A s mu
    pure (answer = some σ ∧ (← fit hash A (image A s) d σ) = some x))
/-- **Uniform view.** On a uniform `b` the view is uniform, whatever the key, `D`, the hash and the message. -/
def UniformView : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes),
  (unif (Vec 6 Fq)).bind (fun b => (LowerBounds.Exact.law (view (fixedHash H) A s b d mu)).map Prod.fst) = unif View
/-- **Rare.** A uniform view passes the test with chance at most `19/100`, for every `D` and `t`, however the challenge
depends on the view. (T2) and (T4) alone give about `0.186`. -/
def Rare : Prop := ∀ (d t : Vec 6 Fq) (cf : View → Fin 256 → ℤ),
  (unif View).toOuterMeasure {v | Passes d t (cf v) v} ≤ 19 / 100
/-- What widens a sample of ML-DSA-65's MLWE to `A m - m'`: `m = s₁ + 9 u - 288` and `-m' = s₂ + 9 u' - 4`. -/
def widening : PMF Pair := do
  let u ← boxInt 5 0 63; let u' ← boxInt 6 0 1
  pure (fun i => 9 * u i - 288, fun k => 9 * u' k - 4)
/-- **Widens.** The masks' law is `Stock.key` convolved with `widening`, so each MLWE term at the masks' distribution is a
term of ML-DSA-65's own MLWE instance (rung 2). -/
def Widens : Prop := maskKey = conv Stock.key widening
end GyreHelped
