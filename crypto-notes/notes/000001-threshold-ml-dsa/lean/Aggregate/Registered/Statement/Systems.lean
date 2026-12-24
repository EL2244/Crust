import Aggregate.Flat3.Statement.Levels
import Aggregate.Registered.Statement.Boolean
import Aggregate.Registered.Statement.Field
import Aggregate.Registered.Statement.Opening
open Aggregate.Iop.Fields Aggregate.Iop.Inner

/-! # The registered form: systems, tables and the opening of a system -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Flat (cat)
open Aggregate.Flat3 (codes starts boundaryGrinds Plan)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E4)

/-- The sizes of a class: log2 of the slots and of the long rows, the bits of a long sum, the queries to the list and
their nonce, the slot bits in a row of the first table, the codes of both tables, the levels of the opening and the
nonces of its boundaries. The check reads no agreement or list parameter. The agreement of the first code fixes the
extractor's list. -/
structure Sys where
  (n r top tq gr lo : ℕ)
  (first second : Code)
  levels : List Level
  pow : List ℕ

/-- The classes at category 3 and at category 1. -/
def classes3 : List Sys := [
  ⟨6, 4, 68, 17, 17, 0, ⟨13, 7, 53, 93401, 64⟩, ⟨10, 10, 37, 33008, 64⟩,
    [⟨5, 10, 37, 16413, 183⟩], [19, 19]⟩,
  ⟨8, 5, 70, 21, 15, 2, ⟨15, 6, 61, 264188, 64⟩, ⟨13, 8, 46, 132088, 64⟩,
    [⟨4, 8, 46, 65670, 232⟩, ⟨4, 12, 31, 16442, 91⟩], [21, 20, 18]⟩,
  ⟨10, 6, 70, 26, 22, 3, ⟨16, 7, 52, 747243, 64⟩, ⟨14, 8, 46, 264184, 64⟩,
    [⟨5, 10, 37, 131777, 91⟩, ⟨4, 13, 28, 23329, 57⟩], [22, 19, 22]⟩,
  ⟨12, 7, 71, 36, 24, 6, ⟨19, 5, 72, 2988989, 64⟩, ⟨16, 8, 45, 1056760, 64⟩,
    [⟨5, 8, 45, 526560, 115⟩, ⟨4, 12, 30, 132496, 45⟩, ⟨3, 15, 24, 47302, 22⟩], [24, 24, 24, 24]⟩,
  ⟨14, 9, 71, 60, 24, 8, ⟨21, 5, 72, 11955963, 64⟩, ⟨18, 7, 52, 2988986, 64⟩,
    [⟨5, 8, 45, 2111708, 72⟩, ⟨4, 11, 33, 374824, 45⟩, ⟨4, 15, 24, 95315, 17⟩], [24, 24, 23, 24]⟩]
@[inherit_doc classes3]
def classes1 : List Sys := [
  ⟨6, 4, 68, 11, 22, 0, ⟨13, 7, 35, 93401, 64⟩, ⟨11, 9, 27, 46692, 64⟩,
    [⟨4, 9, 27, 23260, 115⟩, ⟨3, 12, 21, 8232, 57⟩], [21, 21, 17]⟩,
  ⟨8, 5, 70, 14, 17, 2, ⟨15, 6, 40, 264188, 64⟩, ⟨13, 8, 30, 132088, 64⟩,
    [⟨4, 9, 27, 93315, 72⟩, ⟨4, 12, 21, 16534, 45⟩], [23, 21, 17]⟩,
  ⟨10, 6, 70, 17, 24, 4, ⟨17, 6, 40, 1056764, 64⟩, ⟨15, 9, 27, 752036, 35⟩,
    [⟨4, 9, 27, 374836, 45⟩, ⟨4, 12, 20, 66674, 28⟩, ⟨3, 14, 18, 16691, 22⟩], [23, 21, 23, 17]⟩,
  ⟨12, 7, 71, 24, 23, 6, ⟨19, 6, 39, 4231750, 56⟩, ⟨17, 7, 34, 1496145, 56⟩,
    [⟨5, 8, 30, 528879, 57⟩, ⟨4, 12, 20, 134019, 22⟩, ⟨4, 14, 17, 16691, 22⟩], [26, 23, 23, 24]⟩,
  ⟨14, 9, 71, 39, 26, 7, ⟨20, 6, 39, 8481811, 45⟩, ⟨18, 7, 34, 2998769, 45⟩,
    [⟨5, 9, 26, 1509380, 28⟩, ⟨4, 12, 20, 269822, 17⟩, ⟨4, 15, 16, 48353, 11⟩], [26, 26, 23, 24]⟩]

/-- A category: the field of the coins with its words and generator, the words of a digest, the error of a round in
bits, the classes, the byte to which a class adds its `n`, the nonce of the first ring draw, and what the nonce of the bases
lacks to the bits of a long sum. -/
structure Coins (E : Type) where
  d : ℕ
  limbs : (Fin d → Word) ≃ E
  Y : E
  (hw bits : ℕ)
  classes : List Sys
  (byte g₂ less : ℕ)
@[inherit_doc Coins]
def three : Coins E4 := ⟨4, Reader.e4, Y, 6, 203, classes3, 208, 11, 52⟩
@[inherit_doc Coins]
def one : Coins E3 := ⟨3, e3, AdjoinRoot.root mod3, 4, 142, classes1, 134, 0, 49⟩
instance : Fact (three.hw ≤ 8) := ⟨by decide⟩
instance : Fact (one.hw ≤ 8) := ⟨by decide⟩

namespace Sys
variable (y : Sys)
/-- The two tables. -/
def t₁ : Table := ⟨y.n - y.lo, y.first⟩
@[inherit_doc t₁]
def t₂ : Table := ⟨y.n + 9 - y.second.n, y.second⟩
/-- The columns that hold `s` slots. -/
def cols (s : ℕ) : ℕ := (s + 2 ^ y.lo - 1) / 2 ^ y.lo
/-- Word `i` of slot `j` in the first table, and word `i` of entry `x` in the second. -/
def slot (a : Tab K) (j i : ℕ) : W :=
  if i < 2 ^ 13 then BitVec.ofNat 64 (wordNat β (a (j / 2 ^ y.lo) (j % 2 ^ y.lo + 2 ^ y.lo * i))) else 0
@[inherit_doc slot]
def entry (c : Tab K) (x i : ℕ) : W := BitVec.ofNat 64 (wordNat β (c (i + 8 * (x / 2 ^ y.second.n)) (x % 2 ^ y.second.n)))
/-- The tables near the committed words, for `s` slots in use. -/
def near₁ (s : ℕ) (f : Tab K) : Set (Tab K) := Inner.listAt cm y.t₁.group (range (y.cols s)) f
@[inherit_doc near₁]
def near₂ (f : Tab K) : Set (Tab K) := Inner.listAt cm y.t₂.group (range (2 ^ y.t₂.kappa)) f

variable {E : Type} [Field E] [Algebra K E] [Fintype E]
/-- A claim on the second table, with points on entries and on words and a weight for each bit. -/
def claim (entry word bit : ℕ → E) (v : E) : Claim E :=
  ⟨eqv y.t₂.kappa (cat 3 word (drop y.second.n entry)), bit, entry, v⟩
/-- The sample `v` at `p` is true of the second table. -/
def Sampled₂ (p : ℕ → E) (v : E) (c : ℕ → ℕ → W) : Prop := ∑ x ∈ range (2 ^ (y.n + 6)), ∑ i ∈ range 8,
  eqv (y.n + 6) p x * eqv 3 (drop (y.n + 6) p) i * algebraMap K E (Fields.word (c x i).toNat) = v
/-- The opening, on the trees 1 and 2, for `s` slots, the claim `c` on the first table, and the sample and two more
claims on the second. -/
def opening (s : ℕ) (c : PointClaim E) (p : ℕ → E) (v : E) (k r : OnEntries E) : Iop (ℕ → E) Unit :=
  openingOf cm β y.t₁ y.t₂ (range (y.cols s)) 1 2 3 y.levels y.pow c
    ![y.claim p (drop (y.n + 6) p) (fun b => algebraMap K E (Fields.word (2 ^ b))) v,
      y.claim k.entry k.word (eqv 6 k.bit) k.val, y.claim r.entry r.word (eqv 6 r.bit) r.val]
/-- The rounds before the first level is committed, and the grinding values of the opening. -/
def lead : ℕ := 1 + y.t₁.kappa + (y.n + 15) + (1 + y.t₂.kappa)
@[inherit_doc lead]
def openGrinds : List ℕ := List.replicate y.lead 0 ++ boundaryGrinds y.pow y.levels (y.first.n + 1)
/-- The codes of the trees from tree 1 on. -/
def treeCodes : List Code := y.first :: y.second :: (codes { y.first with n := y.first.n + 1 } y.levels).tail
/-- The words of a row of tree `i`, for elements of `d` words. The first level leaves out the columns that are zero. -/
def width (d s i : ℕ) : ℕ :=
  if i = 1 then y.cols s else if i = 2 then 2 ^ y.t₂.kappa else y.levels[i - 3]?.elim 0 fun lv =>
    d * if i = 3 then 2 ^ (lv.fold - 1) + 2 ^ (y.second.n + lv.fold - (y.first.n + 1)) else 2 ^ lv.fold
/-- The plan `p` has the trees of the opening, which starts in round `r₀`. -/
def Planned (p : Plan) (r₀ : ℕ) : Prop := p.trees = 3 + y.levels.length ∧
  (∀ j c, y.treeCodes[j]? = some c → p.depth (1 + j) = c.n + c.rate ∧ p.queries (1 + j) = c.queries) ∧
  ∀ j a, (starts (r₀ + y.lead) y.levels)[j]? = some a → p.round (3 + j) = a
end Sys

namespace Coins
variable {E : Type} (c : Coins E)
/-- Elements, lists and roots as words. -/
abbrev el : Decode E := elemOf c.limbs
@[inherit_doc el]
abbrev list (n : ℕ) : Decode (Fin n → E) := listOf c.limbs n
@[inherit_doc el]
abbrev root : Decode Unit := WordReading.map (Decode.pi c.hw Decode.word) fun _ => ()
/-- The systems by byte, each with whether its digest is rounded. -/
def systems : List (ℕ × Sys × Bool) := c.classes.flatMap fun y => [(c.byte + y.n, y, true), (c.byte + y.n + 32, y, false)]
/-- The error of a round. -/
def κ : ℚ := 1 / 2 ^ c.bits
/-- The steps of the opening. -/
def openSteps (y : Sys) : List Step := openingSteps c.el c.list c.root y.t₁ y.t₂ y.levels
/-- The words of the link, which the verifier absorbs: the first word, log2 of the length, the value and the point. -/
def absorbed (n : ℕ) (l : Link E) : List Word :=
  7168 :: 10 :: (l.val :: (List.range n).map l.pl).flatMap fun e => List.ofFn (c.limbs.symm e)

variable [Field E] [Algebra K E] [Fintype E]
/-- What the proofs read of a category: the generator, the lines of the opening, and the lines that the sizes of the
lists enter, namely both samples and the zerocheck. -/
def Ok : Prop := LinearIndependent K ![1, c.Y] ∧ ∀ y ∈ c.classes, let Q := Fintype.card E
  OpeningOk Q c.κ y.t₁ y.t₂ y.levels y.pow ∧ y.first.n = y.lo + 13 ∧ y.lo ≤ y.n ∧ y.second.n ≤ y.n + 6 ∧ y.n ≤ 14 ∧
    (y.first.L.choose 2 * (y.n + 19) : ℕ) / (Q : ℚ) ≤ c.κ ∧ (y.second.L.choose 2 * (y.n + 15) : ℕ) / (Q : ℚ) ≤ c.κ ∧
    (y.first.L * 127 : ℕ) / (Q : ℚ) ≤ c.κ
end Coins

end Aggregate.Registered
