import Refine.RimeCappedLevers.Statement.Counts
/-! # The file and the offset (section 6, on sections 4 and 5 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.RimeCappedLevers
open Classical Finset Rust Fips204 RimeCapped
open RimeCapped.Group (rot)

/-- What the recovery data or the record fix, as the steps of both files read it. -/
structure Public where (ρ : Row) (way : Way) (gid : Bytes) (A : Matrix) (pk tr : Bytes) (t₀ : ℕ → ℤ)
/-- A file under the key for which it was installed, with its name, its bytes and 2^13 t1 of this key. -/
structure File where (gid fd bytes : Bytes) (high : ℕ → ℤ)
variable (φ : Fns) (g : Public)
def install (b : Bytes) : Except Why File := do
  need (b.length = 619072) .malformed
  pure ⟨g.gid, φ.H "file" [g.gid, b], b, fun p => 2 ^ 13 * co (pkDecode ml65 g.pk).2[p / 256]! (p % 256)⟩

/-! ## Centre -/
def sgn (n : ℕ) (a : ℤ) : ℤ := (a + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)
def phase (v : ℤ) : ℤ := (v * 2 ^ 16 + q / 2) / q % 2 ^ 16
namespace File
variable (F : File)
/-- The four parts. -/
def dual (j p : ℕ) : ℤ := num F.bytes (128 * j + p / 2) 1 / 16 ^ (p % 2) % 16
def mu (j i : ℕ) : ℤ := sgn 16 (num F.bytes (65536 + 2 * (∑ r ∈ range j, (511 - r) + (i - j - 1))) 2)
def y (j p : ℕ) : ℤ := sgn 24 (num F.bytes (225088 + 768 * j + 3 * p) 3)
def v0 (p : ℕ) : ℤ := sgn 24 (num F.bytes (618304 + 3 * p) 3)
/-- Steps 1 and 2, step 3 at row j, and step 4. -/
def start (w : ℕ → ℤ) (j : ℕ) : ℤ := (∑ p ∈ range 256, F.dual j p * ((phase (w p) + 128) / 256 % 16) + 8) % 16 - 8
def plane (x : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  Function.update x j (sgn 16 (x j - 16 * (sgn 32 (512 * x j + ∑ i ∈ Ioo j 512, F.mu j i * x i + 4096) / 2 ^ 13)))
def centre (w : ℕ → ℤ) (p : ℕ) : ℤ := sgn 24 (∑ j ∈ range 512, (List.range 192).reverse.foldl F.plane (F.start w) j * F.y j p) / 16

/-! ## Off -/
/-- Line 1 and Centre, where base holds values whose residues mod L0 are beta. -/
def centred (b : ℕ) (base : List ℕ) : ℕ → ℤ := F.centre fun p =>
  (g.ρ.wide.dA * (base[p]! % g.ρ.L0 : ℕ) + (rot (intt g.A[0][1]) b p).val - F.high p) % q
/-- Coefficient i of X^e v0 over the integers, for e below 512. -/
def turned (e i : ℕ) : ℤ := let f := (i + 512 - e) % 512; if f < 256 then F.v0 f else -F.v0 (f - 256)
/-- The vector (u₀, X^b, 0, 0, 0), and its image less 2^13 t1. -/
def lift (u₀ : ℕ → ℤ) (b p : ℕ) : ℤ := if p < 256 then u₀ p else if p = 256 + b then 1 else 0
def image (u : ℕ → ℤ) (p : ℕ) : ℕ := ((entries (g.A.times u) p - F.high p) % q).toNat
/-- u and o. -/
def off (e : ℕ) (base : List ℕ) : (ℕ → ℤ) × (ℕ → ℕ) :=
  let u := lift (fun i => F.centred g (e / 512) base i + F.turned (e % 512) i) (e / 512); (u, F.image g u)
end File

/-! ## Rate -/
def tri (w : ℕ) (d : ℤ) : ℕ := let s := (min (w - d).toNat (2 * w) * (2 ^ 40 / w)) >>> 32
  if s ≤ 256 then s ^ 2 else 2 ^ 17 - (512 - s) ^ 2
/-- The centred place of a in its cell. -/
def place (a : ℤ) : ℤ := (a + G / 2 - 1) % G - (G / 2 - 1)
/-- Hints0, where base holds values whose residues mod L0 are beta. -/
def Public.hints (base : List ℕ) (o : ℕ → ℕ) : ℕ := let ρ := g.ρ; let w := (6 * (ρ.T * 2 ^ 40 / ρ.bW + 2 ^ 28)).sqrt
  ∑ p ∈ range 256, tri w (G / 2 - |place ((ρ.wide.dA * (base[p]! % ρ.L0 : ℕ) + o p) % (q - 1))|)
/-- The two sums, the largest size of an entry of a u₀, the largest Hints0 of a trial, and whether v0 differs from zero and is short. -/
structure Rate where (hints squares largest most : ℕ) (turns : Bool)
def Rate.Passes (r : Rate) : Prop :=
  r.turns ∧ r.largest < 2 ^ 18 ∧ r.most ≤ 8 * 2 ^ 17 ∧ r.hints ≤ 64 * 4 * 2 ^ 17 ∧ r.squares ≤ 64 * 256 * 2 ^ 32
/-- The caller draws the seed afresh once it holds the file, which no claim shows. -/
def File.rate (F : File) (seed : Bytes) : Except Why Rate := do
  need (F.gid = g.gid ∧ seed ≠ List.replicate 32 0) .refused
  let b (r : ℕ) := φ.H "rate" [F.fd, seed, le 1 r] (2 + room g.ρ.L0 256)
  let β ← must .nobody (every 64 fun r => digits ((b r).drop 2) g.ρ.L0 256)
  let x (r : ℕ) := F.off g (num (b r) 0 2) (β r)
  pure ⟨∑ r ∈ range 64, g.hints (β r) (x r).2, ∑ r ∈ range 64, ∑ p ∈ range 256, ((x r).1 p).natAbs ^ 2,
    (range 64).sup fun r => (range 256).sup fun p => ((x r).1 p).natAbs, (range 64).sup fun r => g.hints (β r) (x r).2,
    (∃ p < 256, F.v0 p ≠ 0) ∧ ∀ p < 256, |F.v0 p| ≤ 2 ^ 17⟩
end Refine.RimeCappedLevers
