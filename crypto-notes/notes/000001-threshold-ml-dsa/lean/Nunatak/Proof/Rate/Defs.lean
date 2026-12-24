import Nunatak.Statement.Completes
import Common.Regularity.Proof.Plan
/-! # The rate of honest runs: windows on the nonce and on `A y`

Fix the three attempt pieces. An attempt then passes both tests if its nonce `y` and `w = A y` *fit*: the challenge at the high
bits `a` of `w` is good, each coefficient of `y` lies in a window of 1,047,125 values, each coefficient of `w` lies in a window of
523,301 values of its cell, and at most 55 coefficients of `w` lie in the end of the window that may take a hint. The places
of the windows and the sizes of the ends depend on `a`. Two steps bound the chance of a fit: `A y` may be replaced by a uniform
vector (`Gap`), and then the coefficients are independent (`Ideal`). -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The upper or the lower `m` values of the window of 523,301 values from `b`. -/
def endSpan (b : ℤ) (m : ℕ) (up : Bool) : Finset Fq := if up then span (b + 523301 - m) m else span b m
/-- The windows, as functions of the high bits `a`: which `a` are good, where the windows of `y` start, where those of `w` start
within the cell, and the size and side of the end that may take a hint. -/
structure Windows where
  (good : Vec 6 (ZMod 16) → Prop) (z : Vec 6 (ZMod 16) → Vec 5 ℤ) (r : Vec 6 (ZMod 16) → Vec 6 ℤ)
  (m : Vec 6 (ZMod 16) → Vec 6 ℕ) (up : Vec 6 (ZMod 16) → Vec 6 Bool)
/-- The start of the window of coefficient `k` of `w`. -/
def Windows.start (V : Windows) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) : ℤ := 523776 * ((a k).val : ℤ) + V.r a k
/-- The windows of `y` lie in the stock signer's range, those of `w` in their cells, and the ends in their windows. -/
structure Windows.Placed (V : Windows) : Prop where
  z : ∀ a i, -524287 ≤ V.z a i ∧ V.z a i + 1047125 ≤ 524289
  r : ∀ a k, -261887 ≤ V.r a k ∧ V.r a k + 523301 ≤ 261889
  m : ∀ a k, V.m a k ≤ 523301
/-- The windows are placed, and at a good `a` the ends are short in sum. -/
structure Windows.Valid (V : Windows) : Prop extends V.Placed where
  calm : ∀ a, V.good a → ∑ k, V.m a k ≤ 21504000
/-- `y` and `w` fit the windows at the high bits of `w`. -/
def Windows.Fits (V : Windows) (y : Vec 5 Fq) (w : Vec 6 Fq) : Prop :=
  V.good (highBits w) ∧ (∀ i, y i ∈ span (V.z (highBits w) i) 1047125) ∧
    (∀ k, w k ∈ span (V.start (highBits w) k) 523301) ∧
    #{k | w k ∈ endSpan (V.start (highBits w) k) (V.m (highBits w) k) (V.up (highBits w) k)} ≤ 55
/-- The stock signer's range of nonces. -/
abbrev box : Finset (Vec 5 Fq) := Fintype.piFinset fun _ => span (-524287) 1048576

/-- `A y` may be replaced by a uniform vector. -/
def Gap : Prop := ∀ (A : Mat) (V : Windows), V.Valid →
  (𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0) - eps A / 2 ≤ 𝔼 y ∈ box, if V.Fits y (A.app y) then (1 : ℝ) else 0
/-- With a uniform `w`, a fit has chance at least an eighth of the share of good high bits, over `κ`. -/
def Ideal : Prop := ∀ V : Windows, V.Valid →
  (𝔼 a, if V.good a then (1 : ℝ) else 0) / 8 ≤ Gyre.Online.kappa * 𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0
end Nunatak.Protocol.RateProof
