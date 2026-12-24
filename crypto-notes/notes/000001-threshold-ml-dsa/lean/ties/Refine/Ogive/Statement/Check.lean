import Refine.Ogive.Statement.Halves
import Refine.Nunatak.Statement.Values
import Nunatak.Engine.Statement.Check
/-! # The check of a pool (section 7)

Each party P proves its gates by Nunatak's check in the field of 256 bits, whose levels, final pairs and test are those of
Nunatak.Engine.Check. A shape lists the slots of each relation of a lane, and tables hold one bit in a byte. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)
open Refine.Nunatak (GF gfOf fieldBytes fieldAt)
open _root_.Nunatak.Engine.Check (level pair₁ pair₂ test count)

/-- Draw number p of a stream, Coin on a stream (its first draw that is no node), and a table of bits. -/
def draws (x : Stream) (p : ℕ) : GF := fieldAt (read x (32 * p) 32) 0
def coinOn (x : Stream) : GF := draws x (sInf {m | 2 ^ 16 ≤ number (read x (32 * m) 32)})
def table (b : Bytes) (i : ℕ) : ZMod 2 := ((b.getD i 0).val : ZMod 2)
abbrev embed : ZMod 2 →+* GF := ZMod.castHom (dvd_refl 2) GF
/-- The bytes of level n, of the levels before it, and of all five levels, for lanes of ns slots. -/
def levelLen (ns n : ℕ) : ℕ := 32 * count ns n
def levelsTo (ns n : ℕ) : ℕ := ((List.range n).map (levelLen ns)).sum
/-- A final pair with its last point. -/
def pairBytes (x : GF × GF) (last : GF) : Bytes := fieldBytes x.1 ++ fieldBytes x.2 ++ fieldBytes last
/-- The last points of V1 and V2 agree, and the final test passes. -/
def Accepts (first second : Bytes) : Prop :=
  first.drop 64 = second.drop 64 ∧ test (fieldAt first 0, fieldAt first 32) (fieldAt second 0, fieldAt second 32)

variable (φ : Fns) (pid : Bytes) (P : ℕ)
/-- dg_n, under the salt of the group G of P and V2. -/
def proofDigest (G : Link) (n : ℕ) (b : Bytes) : Bytes :=
  φ.H .three "proof" [pid, le 2 P, le 2 n, G.H φ "pool/salt" [le 2 P] 32, b]
/-- The stream cn_n on the joined digests, the weights, and the points 1 to 5. -/
def coinFlow (chain : Bytes) (n : ℕ) : Stream := φ.flow .three "coin" [pid, le 2 P, chain.take (64 * (n + 1))]
def weightsOf (chain : Bytes) : ℕ → GF := draws (φ.weights (read (coinFlow φ pid P chain 0) 0 64) (chain.take 64))
def pointsOf (chain : Bytes) (n : Fin 5) : GF := coinOn (coinFlow φ pid P chain (n.val + 1))
/-- The stream holds a draw that is no node, so that Coin ends. A uniform draw is a node with chance 2^-240. -/
def Ends (x : Stream) : Prop := ∃ m, 2 ^ 16 ≤ number (read x (32 * m) 32)
/-- Coin ends at the points 1 to n on the joined digests, and on all streams of coins. -/
def PointsEnd (chain : Bytes) (n : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ n → Ends (coinFlow φ pid P chain k)
def CoinsEnd : Prop := ∀ parts, Ends (φ.flow .three "coin" parts)

variable (shape : List ℕ)
/-- The first n levels of P and the digests dg_0 to dg_n, on the factors u and v and the strings z of all gates. G₁ and G₂ are the
groups that P shares with V1 and V2. A level reads the points before it alone. -/
def proveTo (G₁ G₂ : Link) (u v z : Bytes) : ℕ → Bytes × Bytes
  | 0 => ([], proofDigest φ pid P G₂ 0 z)
  | n + 1 =>
    let x := proveTo G₁ G₂ u v z n
    let values := level embed gfOf shape (table u) (table v) 0 0 (weightsOf φ pid P x.2) (draws (G₁.flow φ "pool/first" [le 2 P]))
      (draws (G₂.flow φ "pool/second" [le 2 P]) 0) (pointsOf φ pid P x.2) (.ofNat 5 n)
    let m := (List.range (count shape.sum n)).flatMap fun p => fieldBytes (values p)
    (x.1 ++ m, x.2 ++ proofDigest φ pid P G₂ (n + 1) m)
/-- V1 on the six digests, with the factors u and the linear terms l: the final pair and the last point. -/
def firstPair (G : Link) (u l chain : Bytes) : Bytes :=
  pairBytes (pair₁ embed gfOf shape (table u) (table l) (weightsOf φ pid P chain) (draws (G.flow φ "pool/first" [le 2 P]))
    (pointsOf φ pid P chain)) (pointsOf φ pid P chain 4)
/-- V2 on the five levels, with the factors v, the linear terms l and the strings z: the six digests, then the final pair and the
last point. -/
def secondPair (G : Link) (v l z levels : Bytes) : Bytes × Bytes :=
  let m (n : ℕ) := part levels (levelsTo shape.sum n) (levelLen shape.sum n)
  let chain := proofDigest φ pid P G 0 z ++ (List.range 5).flatMap fun n => proofDigest φ pid P G (n + 1) (m n)
  (chain, pairBytes (pair₂ embed gfOf shape (table v) (table l) (weightsOf φ pid P chain) (fun n p => fieldAt (m n.val) (32 * p))
    (draws (G.flow φ "pool/second" [le 2 P]) 0) (pointsOf φ pid P chain)) (pointsOf φ pid P chain 4))
end Refine.Ogive
