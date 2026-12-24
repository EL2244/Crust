import Aggregate.Trees.Statement.Form
open Aggregate.Iop.KeyLists

/-!
# The game at depth 0 and the table of an inner proof

A win at depth 0 is a wrap of one inner proof whose tuple the trapdoor does not decode. This file says what such a
proof lacks: a true count, or a good table on the registered rows of its shard. It also states controls.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.KeyLists (Lst half)
open Common (Bytes)

/-- Shard `u` of a list, with `H` places. The key `absent` fills the places past the list. -/
def shardOf (T : Table) (l : Lst) (absent : Bytes) (H u : ℕ) : Decode.Shard :=
  ⟨min H (l.length - u * H), fun i => key l (u * H + i), absent, fun i => KeyLists.half ((pairs T l).getD (u * H + i) 0) 0,
    fun i => KeyLists.half ((pairs T l).getD (u * H + i) 0) 4096⟩
/-- The blocks of the 16 spare slots that the digest words show. -/
def blocks (d : ℕ → ℕ) (k x : ℕ) : BitVec 64 := (Fidelity.Top.clearAt k x).elim 0 fun a => .ofNat 64 (d a)

/-- **A good table decodes.** Let the rows `R` be those of shard `u` of a registered list, let the inner proof have a good
table on them for its bitmap, the message and its digest words, and let its count be true. Then no trapdoor refutes
the tuple of its wrap. -/
def GoodTable : Prop := ∀ F J f b (h : (scheme F J f b).Held) (o : Sub) (y : InnerRun) absent R table, ∀ c ∈ sizes, ∀ u,
  let signers := setAt (numbers y.bitmap) 0 (2 ^ c.ln / 64)
  let leaf : Decode.InnerStmt := ⟨R, signers, fun _ => o.msg, blocks (numbers y.run.clear)⟩
  Taken h.table o.list → Decode.Derived Built.expand (shardOf h.table o.list absent (2 ^ c.ln) u) leaf → leaf.Good table →
    y.run.s = 16 + #signers → ¬ (run F J f b h o).refutes ((parts f.entries).tuple (c, u) y)

/-- **Controls on tuples.** Under each trapdoor the empty tuple is decodable, and a false count is not. A tuple with a
true count can fail: by its phase, and by digits that are not valid at the planted index. -/
def TupleControls : Prop :=
  (∀ K M star valid, Decodable (trapdoor K M star valid) ⟨∅, 0, 0, phase K 0⟩ ∧
    ∀ d, ¬ Decodable (trapdoor K M star valid) ⟨∅, 1, 1, phase K d⟩) ∧
  (∀ M star valid, ∃ d, ¬ Decodable (trapdoor 0 M star valid) ⟨∅, 0, 0, phase 0 d⟩) ∧
  ∀ K M d, ¬ Decodable (trapdoor K M (some 0) ⊥) ⟨{0}, 1, 1, phase K d⟩
/-- **Controls on the premises of the descent.** A losing move exists. Errors of 1 meet the premises on folds and on
extraction, where the bound says nothing. For a cost that counts work, no theorem meets them at smaller errors. -/
def PremiseControls : Prop := ∀ F J f b, (∃ lose : Play f, ¬ (shape f).rel lose.2.1) ∧
  ∀ h ext j, FoldSound (players (run F J f b) (fun _ => ()) h) 1 j ∧ Witnessed F J f b (fun _ => ()) ext 1 0 j

end Aggregate.Tree
