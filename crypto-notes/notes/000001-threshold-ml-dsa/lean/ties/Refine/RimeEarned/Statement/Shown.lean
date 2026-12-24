import Refine.RimeEarned.Statement.Values
/-! # The sum shown on the public values of the group

The claim holds on any values in memory, with no relation to a load. The sum reads neither the row, gid, the samplers and tables nor the
values that only a coordinator reads. That the seal comes from a second forming is not stated. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Result Rust rime_earned
/-- One more word in the sum. -/
def addWord (s w : ℕ) : ℕ := (s * 0x9e3779b97f4a7c15 + w) % 2 ^ 64
/-- The coefficients of a list of polynomials, each read by f. -/
def cells {α : Type} [Inhabited α] (f : α → ℕ) (v : List (Array α 256#usize)) : List ℕ :=
  (List.range (256 * v.length)).map fun p => f ((v[p / 256]!).val[p % 256]!)
/-- The words that the sum reads: the sizes and the entries in use of the matrix, its column 1, tr, did, the public key, t0 modulo 2^32 and the candidates. -/
def shownWords (g : group.Group) : List ℕ :=
  [g.a.k.val, g.a.l.val] ++ (List.range g.a.k.val).flatMap (fun r => cells (·.val) ((g.a.rows.val[r]!).val.take g.a.l.val)) ++
    cells (·.val) g.a1.val ++ nats g.tr.val ++ nats g.did.val ++ nats g.pk.val ++
    cells (fun c : I32 => (c.val % 2 ^ 32).toNat) g.low.val ++ nats g.moves.val
/-- The test passes just if the matrix fits its room and the sum over these words, from 1, is the seal. -/
def ShownReads : Prop := ∀ g : group.Group, g.a1.length ≤ 2 ^ 10 → g.low.length ≤ 2 ^ 10 →
  g.sound ⦃ (· = true ↔ g.a.k.val ≤ 8 ∧ g.a.l.val ≤ 7 ∧ (shownWords g).foldl addWord 1 = g.seal.val) ⦄
end Refine.RimeEarned
