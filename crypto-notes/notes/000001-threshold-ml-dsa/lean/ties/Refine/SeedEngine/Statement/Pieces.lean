import Refine.SeedEngine.Statement.Long
/-! # The pieces of the held seeds

Section 1 of specs/frazil.md, and the calls of pieces.rs. Held sets are named by their place a in the rising list. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Common (Bytes)
open Refine.Mldsa (read)

/-- The key and the bytes of the stream release of seed number a under a name. -/
def pieceKey (k : keys.Keys) (nm : Bytes) (a : ℕ) : Bytes :=
  kappa (keyList k.seeds)[a]! .Release (bytes k.«name».val) (nats k.sets.val)[a]! nm
def pieceTape (aes : Cipher) (k : keys.Keys) (nm : Bytes) (a : ℕ) : Tape := longTape aes k.terms.long (pieceKey k nm a)
/-- Runs of blocks (first block, count), one after another, their blocks, and bytes as words of eight bytes. -/
def runBytes (t : Tape) (runs : List (ℕ × ℕ)) : Bytes := runs.flatMap fun r => read t (16 * r.1) (16 * r.2)
def blocksIn (runs : List (ℕ × ℕ)) : ℕ := (runs.map (·.2)).sum
def wordsOf (b : Bytes) : List ℕ := (List.range (b.length / 8)).map fun i => number ((b.drop (8 * i)).take 8)
def runsOf (v : List (Usize × Usize)) : List (ℕ × ℕ) := v.map fun r => (r.1.val, r.2.val)
/-- Runs end under block 2^56 and have under 2^50 blocks in all. -/
def Short (runs : List (ℕ × ℕ)) : Prop := (∀ r ∈ runs, r.1 + r.2 < 2 ^ 56) ∧ blocksIn runs < 2 ^ 50

/-- p holds the streams of all seeds of k under the name. -/
structure Opens (p : pieces.Pieces) (k : keys.Keys) (nm : Bytes) : Prop where
  long : p.long = k.terms.long
  sets : p.sets = k.sets
  streams : p.streams.val.map (bytes ·.val) = (List.range k.sets.val.length).map (pieceKey k nm)
  reader : Reads p.reader k.terms.long
/-- fix has named these runs. -/
structure Fixes (p : pieces.Pieces) (runs : List (ℕ × ℕ)) : Prop where
  listed : runsOf p.runs.val = runs ∧ Short runs
  numbers : p.numbers.val.map (bytes ·.val) = runs.flatMap fun r => (List.range' r.1 r.2).map (le 16)
  blocks : p.blocks.val.length = blocksIn runs

/-- **The calls of pieces.rs** hand out the blocks and the spares of these streams, on keys with no seal. Guarding.Unread carries this to sealed keys. -/
def HandsPieces : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ k, Fit k →
  (∀ nm : Array U8 64#usize, pieces.Pieces.new k nm ⦃ p => Opens p k (bytes nm.val) ⦄) ∧
  ∀ p nm, Opens p k nm → pieces.Pieces.impl.sets p ⦃ r => r.val = k.sets.val ⦄ ∧
    (∀ runs : Slice (Usize × Usize), Short (runsOf runs.val) → pieces.Pieces.fix p runs ⦃ p' => Opens p' k nm ∧ Fixes p' (runsOf runs.val) ⦄) ∧
    ∀ a : Usize, a.val < k.sets.val.length →
      (∀ (runs : Slice (Usize × Usize)) (out : alloc.vec.Vec U64), Short (runsOf runs.val) → 2 * blocksIn (runsOf runs.val) ≤ out.val.length →
        pieces.Pieces.read p a runs out ⦃ p' r => Opens p' k nm ∧ nats r.val =
          wordsOf (runBytes (pieceTape aes k nm a.val) (runsOf runs.val)) ++ (nats out.val).drop (2 * blocksIn (runsOf runs.val)) ⦄) ∧
      (∀ runs, Fixes p runs → pieces.Pieces.fill p a ⦃ p' => Opens p' k nm ∧ Fixes p' runs ∧
        pieces.Pieces.filled p' ⦃ b => bytes b.val = runBytes (pieceTape aes k nm a.val) runs ⦄ ⦄) ∧
      ∀ s : Usize, pieces.Pieces.spare p a s ⦃ x => x.val = spare aes k.terms.long (pieceKey k nm a.val) false s.val ⦄ ∧
        ∀ bound, pieces.Pieces.spare_under p a s bound ⦃ x => x.val = spareUnder aes k.terms.long (pieceKey k nm a.val) s.val bound.val ⦄

end Refine.SeedEngine
