import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Nibbles
import Aggregate.Inner.Statement.Opening
import Aggregate.Outer.Proof.Reading.Count
import Aggregate.Outer.Statement.WordReading
import Aggregate.Outer.Statement.Words
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Reader

/-!
# Flat Moraine at category 3: parameters and interfaces

Apart from the rounds over the two primes and the positions of queries, coins come from the field `E4` of 2^256 elements. Each round errs with at most 2^-203.
-/

noncomputable section
namespace Aggregate.Flat3
open Classical Aggregate.Circuit.Rounds Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E4)

/-- A system: log2 of the slots, the slot bits in a row, the slots that hold the error of a rounded digest, the code of
the table, the levels of the opening and the grinding bits of its boundaries. -/
structure Sys where
  (n lo spare rate queries agree mp : ℕ)
  levels : List Open.Level
  pow : List ℕ

/-- The four systems by byte. The check reads no agreement and no list parameter. The first agreement fixes the
extractor's list. -/
def systems : List (ℕ × Sys) := [
  (134, ⟨6, 0, 10, 8, 46, 132088, 64, [⟨4, 10, 37, 16423, 149⟩], [20, 19]⟩),
  (136, ⟨8, 2, 10, 7, 52, 373619, 64, [⟨4, 9, 41, 46466, 170⟩, ⟨3, 12, 31, 16460, 76⟩], [22, 19, 18]⟩),
  (138, ⟨10, 3, 10, 7, 52, 747243, 64, [⟨4, 11, 33, 186997, 56⟩, ⟨4, 14, 26, 33215, 32⟩], [22, 22, 22]⟩),
  (170, ⟨10, 3, 0, 7, 52, 747243, 64, [⟨4, 11, 33, 186997, 56⟩, ⟨4, 14, 26, 33215, 32⟩], [22, 22, 22]⟩)]

namespace Sys
variable (y : Sys)
/-- log2 of the link rows. -/
def r : ℕ := y.n / 2 + 2
/-- The code of the table. -/
def group : Inner.Group := ⟨y.n - y.lo, y.lo + 13, y.rate, y.agree⟩
/-- The columns that hold the slots of `s` signers. -/
def cols (s : ℕ) : ℕ := (s + y.spare + 2 ^ y.lo - 1) / 2 ^ y.lo
/-- Word `i` of slot `j`. -/
def slot (a : Tab K) (j i : ℕ) : W :=
  if i < 2 ^ 13 then BitVec.ofNat 64 (wordNat β (a (j / 2 ^ y.lo) (j % 2 ^ y.lo + 2 ^ y.lo * i))) else 0
/-- The tables near the committed word `f`. -/
def near (s : ℕ) (f : Tab K) : Set (Tab K) := Inner.listAt cm y.group (Finset.range (y.cols s)) f
end Sys

/-- The error of each round. -/
abbrev κ : ENNReal := ENNReal.ofReal (1 / 2 ^ 203 : ℚ)

/-- What differs between the suites on this transcript: the words of a digest, the number of each tree, and how a row
is read. -/
class Frame where
  hw : ℕ
  small : hw ≤ 8
  Row : Type
  tree : ℕ → Compile.Tree
  apart : ∀ {i j}, i < 241 → j < 241 → tree i = tree j → i = j
  row : ℕ → List Word → Row
/-- Digests have six words. A row of the first tree holds words, and a row of a later tree holds elements of four words. -/
instance (priority := low) whole : Frame where
  hw := 6
  small := by norm_num
  Row := ℕ → E4
  tree := treeOf
  apart := treeOf_inj
  row i r j := if i = 0 then algebraMap K E4 (Fields.word (r.getD j 0)) else e4 fun k => r.getD (4 * j + k) 0

/-- The check `q` takes exactly the steps `ss` on each path that it does not refuse. -/
def FollowsQ [F : Frame] {Row S : Type} : Iop Row S → List Step → Prop
  | .done none, _ => True
  | .done (some _), ss => ss = []
  | .read _ _ _ k, ss => ∀ rows, FollowsQ (k rows) ss
  | .send M k, .msg (M := M') d :: ss => M' = M ∧ Function.Surjective d.run ∧ ∀ m, FollowsQ (k m) ss
  | .commit _ M k, .msg (M := M') d :: ss => M' = M ∧ Function.Surjective d.run ∧ F.hw ≤ d.w ∧ ∀ m, FollowsQ (k m) ss
  | .chal C μ k, .draw (C := C') d :: ss => (∃ h : C' = C,
      (PMF.uniformOfFintype (Fin d.w → Word)).map (fun v => cast h (d.run v)) = μ) ∧ ∀ c, FollowsQ (k c) ss
  | _, _ => False

/-- The count of trees, and for each tree its depth, the words of a row, the most rows that are read, and the round whose message holds its
root. The root of a later tree opens its message. -/
structure Plan where
  trees : ℕ
  (depth width queries round : ℕ → ℕ)

/-- From round `r` on, with `c` trees committed and `o` trees opened, the check commits and opens its trees in turn. -/
def Plan.Keeps {Row S : Type} (p : Plan) : Iop Row S → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _ => True
  | .send _ k, r, c, o => ∀ m, p.Keeps (k m) r c o
  | .commit i _ k, r, c, o => i = c ∧ i < p.trees ∧ p.round i = r ∧ ∀ m, p.Keeps (k m) r (c + 1) o
  | .chal _ _ k, r, c, o => ∀ x, p.Keeps (k x) (r + 1) c o
  | .read i t xs k, r, c, o => i = o ∧ i < c ∧ t ≤ p.queries i ∧ (∀ h, xs h < 2 ^ p.depth i) ∧
      ∀ rows, p.Keeps (k rows) r c (o + 1)

/-- An element of `E4` as four words. -/
abbrev el : Decode E4 := map quad e4

end Aggregate.Flat3
