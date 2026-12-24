import Aggregate.Flat.Statement.DigestRing
import Aggregate.Statement.Quantum
import Aggregate.Statement.Tail

/-! # Flat aggregates with a digest: what the digits mean -/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Iop Digest.Family
open Fips204 (real)

/-- The digits of a slot, as one polynomial. -/
def digitsOf (L : ℕ → BitVec 64) : Digits flatRing := .of fun _ _ => .of fun v => digit7 L v
/-- The bit at place `t` of coefficient `u`. -/
def bitOf (X : Digits flatRing) (t u : ℕ) : ℤ := X 0 0 (.ofNat _ (16 * u + t / 7)) / 2 ^ (t % 7) % 2
/-- The same bits in the eleven digits of the module form: the low and high parts of `z`, then hints and signs. -/
def regroup (X : Digits flatRing) : Digest.Digits := .of fun c g => .of fun u =>
  let i := g.val + 6 * c.val
  if i < 5 then ∑ e ∈ range 10, 2 ^ e * bitOf X (20 * i + e) u + 631 * bitOf X (20 * i + 19) u
  else if i < 10 then ∑ e ∈ range 9, 2 ^ e * bitOf X (20 * (i - 5) + 10 + e) u + 511 * bitOf X (20 * (i - 5) + 19) u
  else if i = 10 then ∑ e ∈ range 8, 2 ^ e * bitOf X (100 + e) u else 0
/-- The signature that digits give. -/
def unpack (pk M : Bytes) (X : Digits flatRing) : Bytes := signatureOf real pk M (regroup X)
/-- The row of a half of the digest. -/
def half : Fin 2 → Row flatRing := ![.inl 0, .inr 0]

/-- The digits of a slot regroup to those that unpack its signature, and the relation of the rounds implies that of
the digest scheme. -/
def DigestMeaning : Prop :=
  (∀ L, regroup (digitsOf L) = .of fun c g => .of fun u => Decode.digit L (g + 6 * c) u) ∧
  ∀ (S : Digested) z (M : ℕ → KeyMatrix flatRing) (D : Value flatRing),
    (∀ h, ∀ j < S.s, ∀ t : Fin 4096, S.mat h j t = M j (half h) 0 t) → (∀ h, ∀ v : Fin 4096, S.shown h v = D (half h) 0 v) →
    S.Opens z → Digest.Family.Opens flatRing M (range S.s) D fun j => digitsOf (Decode.blk (z j))

end Aggregate.Flat
