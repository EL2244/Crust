import Common.Lattice
import Graupel.Statement.Reductions.Thin
open Graupel.Reductions
/-! # Graupel: the reductions to the two problems on the table

Each reduction builds the dealer's table from the rows that its problem gives, and then plays the ideal signer on that
table (`tabled`). The holder k has the signing key k.s, the rounded autocorrelation Γ (k.γ) and the lock secrets k.D.
A reduction gives `tabled` the generator's seed, the rows under sk and the rows under ok, each as a pair (a, c0) of
the uniform half and the published half. In this file w is a seed value of the generator and v is a part of it. They
are not the commitment w and the opened value v. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Matrix
open Graupel.Proof.Two

/-! ## Ring-LWE under the opening key -/
/-- One half of the rows under ok, from one half of 48 samples. Four samples form each of the six rows of degree
61,440, the next four are reduced modulo Q, and the last 20 stay as they are. The coefficients come from
`LockRing.centred`, which inverts the coefficient map by choice. Its value does not depend on the choice, and an
implementation holds each sample by its coefficients. -/
def arrangeOk (y : openingRows.R) : rowsOk.R :=
  let c (n : ℕ) : Coefficients := LockRing.centred (y (.ofNat 48 n))
  (fun i => RingSk.reduce _ (RingSk.element fun a => c (4 * i + a)), ringElement (c 24), fun j => ringElement (c (25 + j)),
    fun r => y (.ofNat 48 (28 + r)))
/-- The reduction draws sk, the seed values w and the real rows under sk, and reads the generator's seed from w. It
asks once for the 48 samples (a, c0), and adds the payloads that read no ok to the halves c0. A payload that is a
multiple of g ok, for a lock secret g, is made by adding the same multiple of g to the uniform half a. -/
def toOpening := tabled caps engine (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret
  let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ))
  let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))

/-! ## Circular security -/
/-- The matrix T of the product by tp on the four coordinates of ℤ[ζ₅]. -/
def tpMatrix : Matrix (Fin 4) (Fin 4) ℝ := fun a i => zeta5Mul tp (Pi.single i 1) a
/-- The dealer's seed value w has width 284.3, and the seed row has the phase w / tp. Up to a factor near 1, w is v + tp e
for an error e of width 3.2 and an independent v, whose four coordinates at each place have this covariance. -/
def restCovariance : Matrix (Fin 4) (Fin 4) ℝ := (284.3 : ℝ) ^ 2 • 1 - (3.2 : ℝ) ^ 2 • (tpMatrix * tpMatrixᵀ)
/-- The values v of the three seed rows. At each of 3 · 15,360 places, v is a discrete Gaussian on ℤ⁴ at this
covariance. -/
def seedRest : PMF (Fin 3 → Parts) :=
  each 3 fun _ => (each 15360 fun _ => Lattice.gaussMat restCovariance⁻¹ 0).map fun v a place => v place a
/-- The reduction draws v, which fixes the generator's seed since v and w agree modulo tp. It asks once for the 42
rows (a, c0), and adds to the halves c0 the payloads that read no sk: v / tp on the seed rows, and those of the
signing key and of Γ. The rows under ok are uniform. -/
def toCircular := tabled caps engine (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest
  let y ← call ()
  let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows)
end Graupel
