import Refine.RimeWider.Statement.World
/-! # Records, pieces, shares, rests and the key check (sections 4, 5 and 10), and the local test (section 7) -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open AllLive.Tie (unpackAt)
open Rime (Challenge times conj)
open AllLive (V₀ wt shift)
variable (φ : Fns)

/-! ## Records -/
/-- Record, for the image t and the numerators phi of the fraction, counted through both parts. -/
def record (ρ : Row) (rho : Bytes) (t : Vec 6 Fq) (phi : ℕ → ℕ) (salt origin digests : Bytes) : Bytes :=
  ρ.title ++ ρ.digest φ ++ rho ++ bitPack 10 (fun p => (high t p).val) ++ bitPack 13 (fun p => (4096 - low t p).toNat) ++
    packed ρ.grid 11 phi ++ salt ++ origin ++ digests
/-- A row and the bytes of a record. Reading tests the length. -/
structure Group where (ρ : Row) (bytes : Bytes)
namespace Group
variable (g : Group)
def gid : Bytes := φ.H "group" [g.bytes]
def pk : Bytes := part g.bytes 69 1952
def A : Mat := φ.mat (g.pk.take 32)
def t0 : Vec 6 ℤ := fun p => 4096 - unpackAt g.bytes 2021 13 p.val
/-- The first part of the fraction, with 2^-10 read mod q. With integer pieces it is zero. -/
def fraction : Vec 5 Fq := (2 ^ g.ρ.grid : Fq)⁻¹ • unpackQ 5 g.bytes 4517 g.ρ.grid
/-- The place of the salt. -/
def tail : ℕ := 4517 + 352 * g.ρ.grid
def salt : Bytes := part g.bytes g.tail 64
def origin : Bytes := part g.bytes (g.tail + 64) 64
def digest (i : ℕ) : Bytes := part g.bytes (g.tail + 128 + 64 * (i - 1)) 64
def head : Bytes := φ.H "head" [g.bytes.take (g.tail + 128)]
/-- Reading a record: a row's name and digest, the length, and a matrix whose bytes sufficed. -/
def read (b : Bytes) : Except Why Group := do
  let ρ ← must .malformed (Row.named (b.take 5)); let g : Group := ⟨ρ, b⟩
  need (part b 5 64 = ρ.digest φ ∧ b.length = g.tail + 128 + 64 * ρ.N ∧ φ.whole (g.pk.take 32)) .malformed
  pure g
/-- The same on a row that the reader knows. -/
def on (ρ : Row) (b : Bytes) : Except Why Group := do
  let g : Group := ⟨ρ, b⟩
  need (b.take 5 = ρ.title ∧ part b 5 64 = ρ.digest φ ∧ b.length = g.tail + 128 + 64 * ρ.N ∧ φ.whole (g.pk.take 32)) .malformed
  pure g
/-- The tests that come first on such a row: the length, the name and the digest, then the origin. -/
def comesFrom (ρ : Row) (b origin : Bytes) : Except Why Unit := do
  let g : Group := ⟨ρ, b⟩
  need (b.length = g.tail + 128 + 64 * ρ.N ∧ b.take 5 = ρ.title ∧ part b 5 64 = ρ.digest φ) .malformed
  need (g.origin = origin) .refused
/-- mu of FIPS 204, for a context of at most 255 bytes. -/
def mu (ctx msg : Bytes) : Except Why Bytes := do
  need (ctx.length < 256) .refused
  pure (take 64 (φ.fips (take 64 (φ.fips g.pk) ++ AllLive.format ctx msg)))
end Group

/-! ## Pieces, noises and keys -/
def piece (ρ : Row) (seed salt : Bytes) (m : ℕ) : Option Pair := sample ρ.piece (φ.flow "piece" [seed, salt, le 8 m])
/-- Key(G), where seed gives the seed at each place. -/
def keyOf (ρ : Row) (seed : ℕ → Bytes) (G : Parties) : Bytes :=
  φ.H "group-key" [le 8 (bitset G), (holding (ρ.holders φ) G).flatMap seed] 32
def noise (ρ : Row) (seed : ℕ → Bytes) (salt : Bytes) (n : ℕ) : Option Pair :=
  sample ρ.noise (φ.flow "noise" [keyOf φ ρ seed (ρ.groups φ)[n]!, salt, le 8 n])

/-! ## Shares and rests -/
section Rests
variable (ρ : Row) (p : ℕ → Pair)
/-- The estimate of the group at place n, for the pieces p and the noises ζ by their places, and zero past the list of groups. -/
def estimate (ζ : ℕ → Pair) (n : ℕ) : Pair :=
  if n < (ρ.groups φ).length then ζ n + ((holding (ρ.holders φ) (ρ.groups φ)[n]!).map p).sum else 0
variable (i : ℕ) (S : Parties)
/-- L over the number of holders in S of the piece at place m. -/
def portion (m : ℕ) : ℤ := (ρ.L / #((ρ.holders φ)[m]! ∩ S) : ℕ)
/-- xhat, the share times D. -/
def share : Pair := ((ρ.held φ i).map fun m => portion φ ρ S m • p m).sum
/-- With a family of groups, the mean Y of the piece at place m given the estimates e, which the code keeps in 64 bits. -/
def mean (e : ℕ → Pair) (m : ℕ) : Pair :=
  onEach (·.bmod (2 ^ 64)) ((ρ.own φ i).map fun n => φ.weights ρ.plain.title i m n • e n).sum
/-- What the rest subtracts, from the estimates e of the party's groups alone. On a ramp a group weighs by the number of its further
signers. The file specs/rime-wider.md and the code sum classes of pieces under the weights w_k in place of estimates, and the refinement shows that the
two sums are equal. -/
def cut (e : ℕ → Pair) : Pair :=
  match ρ.estimates with
  | .weighed β₀ β₁ β₂ => onEach (fun x => (ρ.L * x + 2 ^ 19) / 2 ^ 20)
      ((ρ.own φ i).map fun n => ([β₀, β₁, β₂][#((ρ.groups φ)[n]! ∩ S) - 1]! : ℕ) • e n).sum
  | .family _ => onEach (fun x => (x + 2 ^ 23) / 2 ^ 24) ((ρ.held φ i).map fun m => portion φ ρ S m • mean φ ρ i e m).sum
/-- rhat, the rest times D. -/
def rest (ζ : ℕ → Pair) : Pair := share φ ρ p i S - cut φ ρ i S (estimate φ ρ p ζ)
end Rests

/-- KeyCheck, on a scaled rest. -/
def KeyCheck (ρ : Row) (r : Pair) : Prop :=
  match ρ.test with
  | .matched b d _ _ =>
    let a (j : Fin 256) : ℤ := ∑ l, times (Common.part r.1 l) (conj (Common.part r.1 l)) j +
      32 * ∑ l, times (Common.part r.2 l) (conj (Common.part r.2 l)) j
    let room : ℤ := 32 * b ^ 2 * (ρ.V - V₀) * ρ.D ^ 2 - 49 * d ^ 2 * a 0
    size r.1 ≤ 2 ^ 30 ∧ size r.2 ≤ 2 ^ 30 ∧ 0 ≤ room ∧
      4 * 1250 * d ^ 4 * ∑ j : Fin 256 with 1 ≤ j.val ∧ j.val ≤ 127, a j ^ 2 ≤ room ^ 2
  | .own _ nom tilt off nb => Rime.keyCheck nb nom tilt off (Rime.scaled r)

/-- A party with the pieces that it holds and the noises of its groups, by their places, and k_ij by j. -/
structure Signer where (g : Group) (i : ℕ) (piece noise : ℕ → Pair) (key : ℕ → Bytes)
namespace Signer
variable (a : Signer) (S : Parties)
def share : Pair := RimeWider.share φ a.g.ρ a.piece a.i S
def rest : Pair := RimeWider.rest φ a.g.ρ a.piece a.i S a.noise
/-- (V7) -/
def Checked : Prop := ∀ S, a.g.ρ.Quorum S → a.i ∈ S → KeyCheck a.g.ρ (a.rest φ S)
end Signer
/-- The pieces, noises and keys of party i, from the seeds of the pieces that it holds, in the order of their places. -/
def expanded (g : Group) (i : ℕ) (seeds : Bytes) : Except Why Signer := do
  let ρ := g.ρ; let seed (m : ℕ) := part seeds (32 * (ρ.held φ i).idxOf m) 32
  let x ← must .nobody (every (ρ.held φ i) fun m => piece φ ρ (seed m) g.salt m)
  let y ← must .nobody (every (ρ.own φ i) (noise φ ρ seed g.salt))
  pure ⟨g, i, x, y, fun j => if j = i then φ.H "own-key" [le 2 i, seeds] 32 else keyOf φ ρ seed {i, j}⟩
/-- Load on a record that was read. -/
def assemble (g : Group) (i : ℕ) (seeds : Bytes) : Except Why Signer := do
  let a ← expanded φ g i seeds
  need (a.Checked φ) .check
  pure a

/-! ## The local test -/
/-- The bytes of coins that one attempt reads. -/
def Row.coins (ρ : Row) : ℕ := match ρ.test with | .matched .. => 8 | .own .. => 512
/-- Accept, for a nonce y, a challenge c, a scaled rest r, a pad and the coins of the attempt. -/
def Accepts (ρ : Row) (y : Pair) (c : Challenge) (r : Pair) (pad : ℤ) (coins : Bytes) : Prop :=
  match ρ.test with
  | .matched b d m tab =>
    let v := shift c r; let Z : ℤ := 32 * ρ.V
    let left := pad * |pad| * m ^ 2 * Z * (b ^ 2 * ρ.D ^ 2 * Z - d ^ 2 * wt v v)
    let gap (j : ℕ) : ℤ := ((j : ℤ) - 10 * m) * b * ρ.D * Z - m * d * wt y v
    num coins 0 8 < tab[#{j ∈ range (20 * m + 1) | (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap j * |gap j|) ≤ left}]!
  | .own lnMZ .. =>
    Rime.accept (64 * ρ.D ^ 2 * ρ.V) ρ.D lnMZ c (Rime.scaled r) y fun j => Rust.fix 8 (coins.drop (8 * j.val))
end Refine.RimeWider
