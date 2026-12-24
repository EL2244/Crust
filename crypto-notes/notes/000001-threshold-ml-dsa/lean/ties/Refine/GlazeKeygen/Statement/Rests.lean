import Refine.GlazeKeygen.Statement.Class
/-! # Seeds, shares and rests (section 3 of specs/glaze-keygen.md)

A vector is a function on the places 256 j + c of its coefficients. -/
noncomputable section
namespace Refine.GlazeKeygen
open Rust Classical Finset
open Common (Bytes Fq)
open Fips204 (R Rq)
open Refine.Mldsa (read)
open Refine.Glaze (Flow cshake two)
open Refine.Pingo (lex hashed putBits)
open Rime.Lemmas.Sampler (blk)

abbrev V := ℕ → ℤ
/-- A set as a word, with bit u for party u. -/
def word (G : Finset ℕ) : ℕ := ∑ u ∈ G, 2 ^ u
/-- The first n polynomials of a vector. -/
def polysOf (n : ℕ) (x : V) : List R := (List.range n).map fun j => .ofFn fun i => x (256 * j + i)
/-- pack: n polynomials modulo q, 23 bits a value. -/
def pack (n : ℕ) (x : ℕ → Fq) : Bytes := putBits (.replicate (256 * n) 23) ((List.range (256 * n)).map fun e => (x e).val)

namespace Class
variable (c : Class)
/-- The holder sets, as sets and in order. -/
def holders : Finset (Finset ℕ) := powersetCard c.m (range c.N)
def ordered : List ℕ := lex (List.range c.N) c.m
/-- The member of rank x mod m deals the seed of the set at index x. -/
def dealer (H : ℕ) : ℕ := ((List.range c.N).filter H.testBit)[c.ordered.idxOf H % c.m]!
/-- Sample at the variances v / 2^16, from the start of a stream. -/
def sample (v : ℕ × ℕ) (f : Flow) : Option V :=
  let l := c.par.l; let k := c.par.k; let X := Glaze.Nonce.bit (c.polys / 2) (read f 0 (64 * (c.polys / 2) * 136))
  let B₁ := blk v.1 (2 ^ 16); let B₂ := blk v.2 (2 ^ 16)
  if Gauss.fails l k X B₁ B₂ then none else some fun e => if e < 256 * l then Gauss.first l k X B₁ (e / 256) (e % 256)
    else if e < 256 * c.polys then Gauss.second l k X B₁ B₂ (e / 256 - l) (e % 256) else 0
/-- The set is listed, or has a listed size if no set is listed. -/
def Serves (S : Finset ℕ) : Prop := S ⊆ range c.N ∧ if c.sets = [] then #S ∈ c.sizes else word S ∈ c.sets
/-- L_H(x) modulo q. -/
def lagrange (H : Finset ℕ) (x : Fq) : Fq := ∏ u ∈ range c.N \ H, ((u + 1 : Fq) - x) * (u + 1 : Fq)⁻¹
/-- The image A x_1 + x_2 under the matrix of rho. It is ExpandA where its sampler ends within the bound of the crate mldsa. -/
def matrix (rho : Bytes) : Glaze.Dealer.Matrix c.first.format := Mldsa.matrixOf c.par Fips204.real Mldsa.used rho
def image (rho : Bytes) (x : ℕ → Fq) (e : ℕ) : Fq :=
  let poly (j : ℕ) : Rq := .ofFn fun i => x (256 * j + i)
  ((Fips204.add (Fips204.matrixVector (Fips204.untransform (c.matrix rho)) (.ofFn fun j => poly j))
    (.ofFn fun r => poly (c.par.l + r)))[e / 256]!)[e % 256]!
/-- A vector as a part of a hash: each value modulo 2^32, in 4 bytes. -/
def words (x : V) : Bytes := Glaze.Listed.signed 4 ((List.range (256 * c.polys)).map x)
end Class

/-- What party i holds on a run: its names, and a seed for each holder set. It reads only the seeds of the sets that hold it. -/
structure Held where
  c : Class
  (sid salt : Bytes)
  i : ℕ
  seed : ℕ → Bytes
namespace Held
variable (k : Held)
def held : List ℕ := k.c.ordered.filter (·.testBit k.i)
def others : List ℕ := (List.range k.c.N).filter (· ≠ k.i)
def seeds : Bytes := k.held.flatMap k.seed
def root (G : Finset ℕ) : Bytes :=
  hashed "glaze/key-root" (k.sid ++ le 8 (word G) ++ (k.c.ordered.filter fun H => ∀ u ∈ G, H.testBit u).flatMap k.seed) 64
/-- Piece(G) for a holder set, and Noise(G) for a smaller group. -/
def draw (G : Finset ℕ) : Option V := k.c.sample (k.c.level #G)
  (cshake (if #G = k.c.m then "glaze/key-piece" else "glaze/key-noise") (k.salt ++ le 8 (word G) ++ k.root G))
def value (G : Finset ℕ) : V := (k.draw G).getD 0
/-- The groups and holder sets that hold the party. -/
def groups : Finset (Finset ℕ) := {G ∈ powerset (range k.c.N) | k.i ∈ G ∧ #G ≤ k.c.m}
/-- No draw fails. -/
def Good : Prop := ∀ G ∈ k.groups, (k.draw G).isSome
/-- ShareAndRest, lines 1 to 4. -/
def share (S : Finset ℕ) : V := ∑ H ∈ k.c.holders with k.i ∈ H, (k.c.D / #(H ∩ S) : ℕ) • k.value H
def estimate (G : Finset ℕ) : V := k.value G + ∑ H ∈ k.c.holders with G ⊆ H, k.value H
def acc (S : Finset ℕ) : V := ∑ G ∈ k.groups with #G < k.c.m, k.c.beta #S #G (#(G ∩ S) - 1) • k.estimate G
def rest (S : Finset ℕ) : V := fun e => k.share S e - (k.c.D * k.acc S e + 2 ^ 29) / 2 ^ 30
/-- Sum(i, j). -/
def common (j : ℕ) : V := if j = k.i then k.value {j} else ∑ G ∈ k.groups with j ∈ G, k.value G
def drawn : Bytes :=
  hashed "glaze/key-drawn" (k.salt ++ two k.i ++ (k.others ++ [k.i]).flatMap fun j => k.c.words (k.common j)) 32
/-- The pieces that the party deals, and f. -/
def dealt : V := ∑ H ∈ k.c.holders with k.c.dealer (word H) = k.i, k.value H
def weighed (e : ℕ) : Fq := ∑ H ∈ k.c.holders with k.i ∈ H, k.c.lagrange H (k.i + 1) * k.value H e
end Held
/-- KeyCheck passes on the vector x at each listed row of this size. -/
def Class.Passes (c : Class) (size : ℕ) (x : V) : Prop :=
  ∀ r ∈ c.rows, r.1.signers.val = size → (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf c.polys x) c.D).isOk
/-- (G5) on pieces and noises. -/
def Held.Checked (k : Held) : Prop := k.Good ∧ ∀ S, k.c.Serves S → k.i ∈ S → k.c.Passes #S (k.rest S)

end Refine.GlazeKeygen
