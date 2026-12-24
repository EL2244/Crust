import Aggregate.Unregistered.Statement.Inner.Pinned
/-! # Used words of a slot

This module states facts on the slot of the form for unregistered keys (sections 4 and 5 of specs/unregistered-keys.md). It names the words that the block
circuit and the signature circuit use. It states that these words lie in the
committed columns of the oracle O1, and that setting all other columns to zero keeps the circuits' checks, the
condition on public words and copies, the plane block and the coefficients of the matrix and of t1. -/

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Zerocheck (St keccakF RC)
open Aggregate.Circuit.Rounds.Shake (toState ofState pad101 shake256 shake256Bits)
open Aggregate.Circuit.Unregistered.KOk (blockL)
open Aggregate.Iop.Inner.Any (cols₁ inSlot linkBase linkLen)

namespace Aggregate.Circuit.Unregistered.Use

/-- The number of the word that a term reads. It is the first argument of both `rot` and `spread`. -/
def wordOf : Term → ℕ
  | .rot j _ _ => j
  | .spread j _ _ => j

/-- The circuit `c` reads word `j`: some expression has a term on that word, whatever the term's mask. The expression is
one of the six of a generic row, or an input lane of a call of the permutation. -/
def Reads (c : CCirc) (j : ℕ) : Prop :=
  ∃ e, ((∃ g ∈ c.genRows, e ∈ [g.a1, g.b1, g.c1, g.a2, g.b2, g.c2]) ∨ ∃ u ∈ c.units, ∃ l, e = u.input l) ∧
    ∃ t ∈ e.terms, wordOf t = j

/-- Word `j` holds a lane of the state after some round of a call of the permutation in `c`. For the call `u`, lane `l` <
25 after round `r` is word `l` * 2^`c.tl` + `u.t0` + `r`, where `r` is below the count of round constants of `u`. -/
def Writes (c : CCirc) (j : ℕ) : Prop := ∃ u ∈ c.units, ∃ r < u.rc.length, ∃ l < 25, j = l * 2 ^ c.tl + (u.t0 + r)

/-- The circuit `c` uses word `j`: it reads the word, or the word holds a lane of one of its states. -/
def Uses (c : CCirc) (j : ℕ) : Prop := Reads c j ∨ Writes c j

/-- The ranges of words allowed to the block circuit, in its own numbering by lane and step. They are all words below (23,
127), steps 0 to 119 of lane 24, and the words from (28, 0) to (30, 115). They also hold steps 120 to 124 of lane 30
(the inputs rho and D) and steps 0 to 91 of lane 31 (the output). -/
def BlockUsed (j : ℕ) : Prop :=
  j < word 23 127 ∨ (word 24 0 ≤ j ∧ j < word 24 120) ∨ (word 28 0 ≤ j ∧ j < word 30 116) ∨
    (word 30 120 ≤ j ∧ j < word 30 125) ∨ (word 31 0 ≤ j ∧ j < word 31 92)

/-- The ranges of words allowed to the signature circuit, in its own numbering. They are the words 0 to 6,408, the words
6,416 to 6,988, and the plane block, words 7,168 to 8,191. -/
def SigUsed (j : ℕ) : Prop := j < 6409 ∨ (6416 ≤ j ∧ j < 6989) ∨ (7168 ≤ j ∧ j < 8192)

/-- The words `x` of the plane block that the signature circuit may use, with 16 words to a block. They are the blocks 29
+ 6 k and 30 + 6 k for k < 6, block 62, and words 0 to 7 of block 63, which hold mu in this form. -/
def InL (x : ℕ) : Prop := (∃ k < 6, x / 16 = 29 + 6 * k ∨ x / 16 = 30 + 6 * k) ∨ (992 ≤ x ∧ x < 1016)

/-- Word `j` of a slot lies in a committed column of the oracle O1. A column has 2^10 words of each slot, and `cols₁`
lists the committed columns. -/
def Committed (j : ℕ) : Prop := j / 2 ^ 10 ∈ cols₁

/-- It claims, with no hypothesis, that four sets of words of a slot are committed. The first is every word that
`fullCirc` uses, and the second is the 1,024 words of the plane block. The third is the words at the public addresses
`pubAt` and at both addresses of each pair in `copies`. The fourth is, for each link `q`, the 2^(`linkLen q`) words
from `linkBase q` on. -/
def CommittedStmt : Prop :=
  (∀ j, Uses fullCirc j → Committed j) ∧ (∀ x < 1024, Committed (sigWord (7168 + x))) ∧
  (∀ a ∈ pubAt ++ copies.map (·.1) ++ copies.map (·.2), Committed (wordAt a)) ∧
  ∀ q, ∀ j < 2 ^ linkLen q, Committed (linkBase q + j)

/-- The slot `z` with every word outside the committed columns `cols₁` set to zero. The words in these columns keep their
values. -/
def cut (z : ℕ → W) (j : ℕ) : W := if j / 2 ^ 10 ∈ cols₁ then z j else 0

/-- It claims, for every slot `z` and with no hypothesis, that `cut z` can stand for `z`. The checks of `fullCirc` and of
`inSlot s i`, for all `s` and `i`, hold on `cut z` exactly if they hold on `z`. The same is true of `Holds row`, the
condition on the public words and the copies, for every `row`. The 1,024 words of the plane block are equal in both.
So are the coefficients `aCoef` of the matrix and `t1Coef` of t1, for `k` < 6, `p` < 5 and `u` < 256. -/
def CutStmt : Prop :=
  ∀ z : ℕ → W, (fullCirc.check (cut z) ↔ fullCirc.check z) ∧
    (∀ s i, (inSlot s i).check (cut z) ↔ (inSlot s i).check z) ∧ (∀ row, Holds row (cut z) ↔ Holds row z) ∧
    (∀ x < 1024, blockL (cut z) x = blockL z x) ∧
    ∀ k < 6, ∀ u < 256, (∀ p < 5, aCoef (cut z) k p u = aCoef z k p u) ∧ t1Coef (cut z) k u = t1Coef z k u

end Aggregate.Circuit.Unregistered.Use
