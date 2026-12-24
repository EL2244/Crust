import Aggregate.Flat3.Statement.Transcript

/-! # The game of chained rounds and Merkle trees on this transcript -/

noncomputable section
namespace Aggregate.Flat3
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (Nw cut)
variable [F : Frame]

/-- How the game reads one system from the words `l` of the keys and the first message `m`: the trees, the steps, the
check, the place of the keys' hash in `m`, the tables near a committed word, and which tables are witnesses. The first
message may hold a second root, of tree 0, whose rows the witnesses may depend on. -/
structure Reader where
  plan : Words Nw → Plan
  steps : List Step
  check : Words Nw → Words Nw → Iop F.Row Unit
  kd : Words Nw → ℕ
  near : Words Nw → Tab K → Set (Tab K)
  wit : Words Nw → Words Nw → (Index → Words Nw) → Tab K → Prop
  first : ℕ := 1
  other : Words Nw → ℕ := 0

/-- The index of a tree among the first `n`, and the table that a word of rows shows. -/
def level (n : ℕ) (t : Compile.Tree) : Option ℕ := (List.range n).find? fun i => F.tree i = t
omit F in
@[inherit_doc level]
def tabOf (rows : Index → Words Nw) : Tab K := fun x t => Fields.word ((rows (leaf x)).at t)

/-- The root of tree 1 ends the first message, and each later root opens its message. Each round has the error `ε`. -/
def Reader.reading (c : Reader) (ε : ℚ) : Reading Srt (Fin 8192 → Word) F.Row :=
  let p := c.plan (cut [])
  { q l m := readQ 8192 208 (c.check l m) c.steps
    items m _ j := m.at j
    number := F.tree
    row i r := F.row i r.1
    lines := List.replicate (rounds c.steps) ε
    commits t := (level p.trees t).map fun i => .ofNat _ (p.round i)
    depth t := (level p.trees t).elim 0 fun i => .ofNat _ (p.depth i)
    rowLen m t := (level p.trees t).elim 0 (c.plan m).width
    root i m t j := m.at ((if i = 0 then if t = 1 then m.1.length - F.hw else c.other m else 0) + j)
    kd m j := m.at (c.kd m + j)
    wit _ _ _ := True
    ext _ _ _ := none }

/-- The game for a table of systems. Extraction succeeds if a table near the word of tree 1 is a witness. -/
def game (ε : ℚ) (R : Cls → Option Reader) : Game Srt where
  dig := dig
  cv := cv
  stream := stream
  len r := r.1.length
  fill := cut []
  V b := (R b).elim (idle ((Reader.reading ⟨fun _ => ⟨0, 0, 0, 0, 0⟩, [], fun _ _ => .done none, 0, ⊥, ⊥, 0, 0⟩ 0).V (cut [])))
    fun c => { (c.reading ε).V (cut []) with
      finds l m := ∃ a ∈ c.near m.msg (tabOf (m.words 1)), c.wit l m.msg (m.words 0) a
      wit _ _ _ := True
      witnessed _ _ _ := ⟨none, trivial⟩ }

/-- The error of a round, 512 bits in a chaining value, the bits of a digest, and bounds on rounds and positions. -/
def numsOf (ε : ℚ) (R n : ℕ) : Chains.NumsFR := ⟨ε, 1 / 2 ^ 512, 1 / 2 ^ (64 * F.hw), 2, R, n⟩

end Aggregate.Flat3
