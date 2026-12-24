import MoulinUnaided.Statement.Values
import Moulin.Statement.Pick
/-! # One attempt online: the four steps of a party and the coordinator's last step

A loaded attempt holds the party's shares of its rows and of the values they carry, its lifted share `y` of the nonce and
the public digits of the nonce's public part. The four rounds are pure functions of these and of the coordinator's replies,
and the coordinator's last step is a pure function of public values. Padding by zero-shares is not part of these
functions: the scheme adds the pads, or takes them as ideal.

The least party of the signer set adds each public constant to its share; `first` says whether the party is that one. -/
noncomputable section
namespace MoulinUnaided
open Common Moulin Finset Classical

/-- What a party keeps of one attempt once its batch is loaded. -/
structure Attempt where
  /-- Its shares of the rows, of the mask `φ` and of the cover rows. -/
  rows : Shares AttemptRow.Mask
  /-- Its shares of the values that the test row carries, and of the masks `mw` of the digit rows. -/
  test : TestMask → Fp
  mw : Fin 768 → Fp
  /-- Its lifted share of the nonce, first part. -/
  y : Vec 5 Fq
  /-- The rounded commitment of the nonce's public part. -/
  pub : Digits

namespace Attempt
variable (a : Attempt) (first : Bool)
/-- Round 1: the share of `W = dw + mw`, for the loaded sum `dw`. -/
def openW (dw : Fin 768 → Fp) : Fin 768 → Fp := a.mw + if first then dw else 0
/-- Round 2: on the returned `W'`, the pick, and then the share of `v` for the loaded key sums `d`. It is `none` if no
offset gives a challenge that passes the filter. -/
def openV {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (ρ : Moulin.Row) (d : KeyVec) (A : Mat) (mu : Bytes)
    (W' : Fin 768 → Fp) : M (Option (Moulin.Pick × Fp)) := do
  pure ((← pick hash A mu (unpack W' + a.pub)).map fun p =>
    (p, ∑ k, vCoef ρ p.c d k * a.test k + if first then vConst ρ p.c d else 0))
/-- Round 3: on the returned `v'`, the share of the check value of all claims less the share of `φ`. -/
def openCheck (ρ : Moulin.Row) (d : KeyVec) (c : Poly) (dw W' : Fin 768 → Fp) (v' : Fp) : F :=
  a.rows.masked (attemptClaims ρ d c (W' - dw) v')
/-- Round 4: on the returned sum `σ'`, the share of `z` under the cover, for the share `ks` of `s₁` modulo `q`. -/
def respond (c : Poly) (ks : Vec 5 Fq) (σ' : F) : Vec 5 Fp := embed (a.y + scale c ks) + a.rows.cover σ'
end Attempt

/-- The unit vector at coefficient 0 of element `j`. -/
def unitAt (j : Fin 5) : Vec 5 Fq := fun i => if i = finProdFinEquiv (j, 0) then 1 else 0
/-- The offset `o_k = (X^(k mod 512), X^⌊k/512⌋, 0, 0, 0)`. -/
def offsetVec (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (unitAt 0) + rot ((k.val / 512 : ℕ) : ZMod 512) (unitAt 1)
/-- The coordinator's last step, run on public values: the sum of the responses modulo `P`, reduced modulo `q`, plus the
public part `y_pub` of the nonce and the pick's offset, with the hints against `w₁` of the pick. It gives the signature only
if the stock verifier accepts it on the formatted message. -/
def assemble {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (pk : PK) (msg : Bytes) (p : Moulin.Pick)
    (W' : Fin 768 → Fp) (pub : Digits) (ypub : Vec 5 Fq) (Z : Vec 5 Fp) : M (Option Sig) := do
  let w₁ := bucket (offsetBy pk.A (unpack W' + pub) p.offset)
  let z := reduce Z + ypub + offsetVec p.offset
  let σ : Sig := ⟨p.ct, z, hintsFor pk p.c z w₁⟩
  let ok ← accepts hash 55 pk msg σ
  pure (if ok then some σ else none)
end MoulinUnaided

