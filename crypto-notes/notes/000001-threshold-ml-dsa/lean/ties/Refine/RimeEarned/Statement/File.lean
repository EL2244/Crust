import Refine.RimeEarned.Statement.Tests
import Refine.RimeCappedLevers.Statement.File
/-! # Groups, the file and the offset (section 4, on the third file)

Centre, Tri and the test of a rate are those of Refine.RimeCappedLevers.Statement.File. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open RimeCapped.Group (rot)
open RimeCappedLevers (tri place Rate)

/-- What the recovery data or the record of a key fix. For a fixed set, images lists the image of each party's key part. -/
structure Group where (ρ : Row) (did gid : Bytes) (A : Matrix ρ.P) (pk tr : Bytes) (t₀ : ℕ → ℤ) (images : List (Vector Rq ρ.k))
/-- A file as the third file holds it, with the number k of polynomials of the key for which it was installed. -/
structure File extends RimeCappedLevers.File where k : ℕ
variable (φ : Fns) (g : Group)
def install (b : Bytes) : Except Why File := do
  need (b.length = 619072) .malformed
  pure ⟨⟨g.gid, φ.H "file" [g.gid, b], b, fun p => 2 ^ 13 * co (pkDecode g.ρ.P g.pk).2[p / 256]! (p % 256)⟩, g.ρ.k⟩

namespace File
variable (F : File)
/-- Line 1 of Off and Centre, where base holds values whose residues mod L0 are beta. -/
def centred (b : ℕ) (base : List ℕ) : ℕ → ℤ := F.centre fun p =>
  (g.ρ.wide.dA * (base[p]! % g.ρ.L0 : ℕ) + (rot (intt (g.A[0]!)[1]!) b p).val - F.high p) % q
/-- The image of u less 2^13 t1. -/
def image (u : ℕ → ℤ) (p : ℕ) : ℕ := ((entries (g.A.times u) p - F.high p) % q).toNat
/-- u = (u₀, X^b, 0, …, 0) and o. -/
def off (e : ℕ) (base : List ℕ) : (ℕ → ℤ) × (ℕ → ℕ) :=
  let u := RimeCappedLevers.File.lift (fun i => F.centred g (e / 512) base i + F.turned (e % 512) i) (e / 512); (u, F.image g u)
end File
/-- Hints0, where base holds values whose residues mod L0 are beta. -/
def Group.hints (base : List ℕ) (o : ℕ → ℕ) : ℕ := let ρ := g.ρ; let w := (6 * (ρ.T * 2 ^ 40 / ρ.bW + 2 ^ 28)).sqrt
  ∑ p ∈ range 256, tri w (G / 2 - |place ((ρ.wide.dA * (base[p]! % ρ.L0 : ℕ) + o p) % (q - 1))|)
/-- The caller draws the seed afresh once it holds the file, which no claim shows. -/
def File.rate (F : File) (seed : Bytes) : Except Why Rate := do
  need (F.gid = g.gid ∧ seed ≠ List.replicate 32 0) .refused
  let b (r : ℕ) := φ.H "rate" [F.fd, seed, le 1 r] (2 + room g.ρ.L0 256)
  let β ← must .nobody (every 64 fun r => digits ((b r).drop 2) g.ρ.L0 256)
  let x (r : ℕ) := F.off g (num (b r) 0 2) (β r)
  pure ⟨∑ r ∈ range 64, g.hints (β r) (x r).2, ∑ r ∈ range 64, ∑ p ∈ range 256, ((x r).1 p).natAbs ^ 2,
    (range 64).sup fun r => (range 256).sup fun p => ((x r).1 p).natAbs, (range 64).sup fun r => g.hints (β r) (x r).2,
    (∃ p < 256, F.v0 p ≠ 0) ∧ ∀ p < 256, |F.v0 p| ≤ 2 ^ 17⟩
end Refine.RimeEarned
