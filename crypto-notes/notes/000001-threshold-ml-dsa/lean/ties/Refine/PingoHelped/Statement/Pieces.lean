import Refine.PingoHelped.Statement.Plans
import Refine.PingoHelped.Statement.Shape
import Refine.PingoHelped.Statement.Steps
/-! # Seeds, pieces, shares and rests, the record, and the values for a signer set

Sections 4 and 5 of specs/glaze-helped.md. Pieces and noises are read from streams of cSHAKE256, by Rime's sampler or by half-bytes.
Shares, estimates and rests are a text of this tie: no claim joins them to the dealer of Pingo or to Pingo.Sizes. kappa is
the key check for cells of 10 bits, so it is not the specification's on the row with cells of 11 bits. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest)
open List (ofFn range)

/-- What party i stores: the names of the key, and a seed for each listed group that holds i. -/
structure Keyed where
  (x : Plan) (sid salt kid : Bytes) (i : ℕ) (seed : ℕ → Bytes)
/-- Half-byte n of a stream, the low half of a byte first. -/
def half (f : Flow) (n : ℕ) : ℕ := (f (n / 2)).val / 16 ^ (n % 2) % 16
/-- The stream holds 2,816 half-bytes below 9, and these give a stock vector. -/
def Rich (f : Flow) : Prop := ∃ n, 2816 ≤ Nat.count (half f · < 9) n
def stockOf (f : Flow) : Pair := let v (c : ℕ) : ℤ := 4 - half f (Nat.nth (half f · < 9) c); (fun c => v c, fun c => v (1280 + c))
def sampled (v : ℕ × ℕ) (f : Flow) : Option Pair := Rime.gaussianSample (v.1, 1) (v.2, 1) fun n => fix 136 (read f (136 * n) 136)

namespace Keyed
variable (k : Keyed)
def held : List ℕ := k.x.seeded.filter (·.testBit k.i)
def root (G : ℕ) : Bytes := hashed "pingo/key-root" (k.sid ++ le 8 G ++ (k.x.seeded.filter fun H => H &&& G = G).flatMap k.seed) 64
def sigma (G : ℕ) : Bytes := hashed "pingo/key-sigma" (k.kid ++ le 8 G ++ k.root G) 32
def flow (l : String) (set G : ℕ) : Flow := cshake l (k.salt ++ le 8 set ++ k.root G)
def pieceFlow (G : ℕ) : Flow := k.flow "pingo/key-piece" (k.x.all ^^^ G) G
def piece (G : ℕ) : Option Pair := if k.x.line.stock then some (stockOf (k.pieceFlow G)) else sampled k.x.line.piece (k.pieceFlow G)
def noise (v : ℕ × ℕ) (G : ℕ) : Option Pair := sampled v (k.flow "pingo/key-noise" G G)
/-- The holders of the pieces that the party holds, and its groups of s parties. -/
def mine : List ℕ := k.x.holders.filter (·.testBit k.i)
def groups (s : ℕ) : List ℕ := (lex (range k.x.row.N) s).filter (·.testBit k.i)
/-- Each stock draw of the party ends, and no Gaussian draw fails. -/
def Ends : Prop := k.x.line.stock → ∀ G ∈ k.mine, Rich (k.pieceFlow G)
def Good : Prop := (∀ G ∈ k.mine, (k.piece G).isSome) ∧ ∀ e ∈ k.x.line.estimates, ∀ G ∈ k.groups e.1, (k.noise e.2.1 G).isSome
def estimate (v : ℕ × ℕ) (G : ℕ) : Pair :=
  ((k.x.holders.filter fun H => H &&& G = G).map fun H => (k.piece H).getD 0).sum + (k.noise v G).getD 0
/-- D times the share and D times the rest in the active set A. -/
def share (A : ℕ) : Pair := (k.mine.map fun G => ((k.x.line.lcm / size (G &&& A) : ℕ) : ℤ) • (k.piece G).getD 0).sum
def known (A : ℕ) : Pair := (k.x.line.estimates.flatMap fun e => (k.groups e.1).map fun G =>
  ((e.2.2.getD (size (G &&& A) - 1) 0 : ℕ) : ℤ) • k.estimate e.2.1 G).sum
def rest (A : ℕ) (j : Fin 11) (t : Fin 256) : ℤ :=
  Pieces.coeff (k.share A) j t - (k.x.line.lcm * Pieces.coeff (k.known A) j t + 2 ^ 19) / 2 ^ 20
def carried : Pair := ((k.x.pieces.filter (·.2 = k.i)).map fun y => (k.piece y.1).getD 0).sum
def kappa (A : ℕ) : Except glaze.key.KeyCheck (Fin 128 → ℤ) := checked k.x.row k.x.line.scale (k.rest A)
/-- The first part of the share modulo q, and kappa. -/
def part (A : ℕ) : Option (Common.Vec 5 Fq × (Fin 128 → ℤ)) :=
  (k.kappa A).toOption.map ((k.x.line.scale : Fq)⁻¹ • Common.modq (k.share A).1, ·)
end Keyed

/-- The values of a fraction: none on stock pieces. -/
def Plan.steps (x : Plan) : ℕ := if x.line.stock then 0 else 2816
def recordText (y : Record) : Bytes :=
  y.did ++ y.sid ++ y.lst ++ y.salt ++ y.rho ++ putBits (.replicate y.steps.length 10) y.steps ++ putBits (.replicate 1536 23) y.t
def recorded (x : Plan) : P Record := do
  let y : Record := ⟨← take 64, ← take 64, ← take 64, ← take 64, ← take 32,
    ← orElse .Malformed (getBits (.replicate x.steps 10) (← take (x.steps * 10 / 8))), ← image'⟩
  done
  pure y

/-- A signer set and, by (A1), the named set. A key for dealt masks has none. -/
def Plan.Admits (x : Plan) (set active : List ℕ) : Prop := x.line.dealt = false ∧ set.Pairwise (· < ·) ∧ set.length = x.row.T ∧
  (∀ p ∈ set, p < x.row.N) ∧ active.Pairwise (· < ·) ∧ active ⊆ set ∧ if x.named then x.CanBeActive (setOf active) else active = []
/-- The parties by place. -/
def placed (set active : List ℕ) : List ℕ := active ++ set.filter (· ∉ active)

variable {Γ : Family}
/-- The signer at place j, for the parties S by place. -/
def signerOf (k : Keyed) (tr : Bytes) (S : Place Γ ↪ Party Γ) (j : Place Γ) : Signer Γ where
  S := S
  j := j
  kid := k.kid
  tr := tr
  seed U := k.sigma (word (Seeds.group S U))
  pair p := k.sigma (word {S j, S p})
  part n := if Γ.Active n j then k.part (word ((Γ.actives n).map S)) else none
  blocks := 0
  size := 0
  named := k.x.named
  online := k.x.forms = 0
  free := k.x.IsOpen
  approvers := k.x.approvers
  link p := k.sigma (word {S j, p})

/-- Approve from outside, past the test of the description: (A5) to (A7), and one key for each receiver. -/
def Keyed.approve (k : Keyed) (tr kid : Bytes) (party : ℕ) (ctx msg : Bytes) : P Bytes := do
  need (kid = k.kid ∧ party = k.i ∧ k.x.IsOpen ∧ k.x.forms = 0) .Refused
  let R := number (← take 8)
  done
  need (R ≠ 0 ∧ R &&& k.x.all = R ∧ ¬ R.testBit k.i) .Refused
  let mu ← orElse .Refused (muOf tr ctx msg)
  pure ((members R).flatMap fun p => approvalKey (k.sigma (2 ^ k.i ||| 2 ^ p)) k.kid mu k.i p)

end Refine.PingoHelped
