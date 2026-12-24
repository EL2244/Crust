import Graupel.Trace.Statement.Block
/-! # The program of a block as a list of calls: witnesses and controls

The controls show that a list with a changed key, level, scalar, order of inputs or count of calls does not unfold to the
program, and that a run caps the listed forms. They show what the unfolding leaves open, that one changed number moves
the digest, and that some other list shares the digest. Both parts of `Tested` can be met, and both are needed. -/
namespace Graupel.Trace
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Slots hiding Line

/-! ## The list -/
/-- No list that unfolds to the program does so with c' in the place of c. -/
def Tells (c c' : Line) : Prop := ∀ a b, Reads (a ++ c :: b) → ¬ Reads (a ++ c' :: b)
/-- The keys rs 4 and dealt 2 have one map. -/
def OtherKey : Prop := (Name.rs 4).shape.1 = (Name.dealt 2).shape.1 ∧
  ∀ n x l s e, Tells ⟨n, .apply x (.rs 4), l, s, e⟩ ⟨n, .apply x (.dealt 2), l, s, e⟩
def OtherLevel : Prop := ∀ n x d l l' s e, l ≠ l' → Tells ⟨n, .rescale x d, l, s, e⟩ ⟨n, .rescale x d, l', s, e⟩
def OtherScalar : Prop := ∀ n x k0 l s e,
  Tells ⟨n, .lin [(x, .scalar 4 1)] k0, l, s, e⟩ ⟨n, .lin [(x, .scalar 4 (1 + 769 ^ 3))] k0, l, s, e⟩
def Swapped : Prop := ∀ n x y a b k0 l s e, x ≠ y → Tells ⟨n, .lin [(x, a), (y, b)] k0, l, s, e⟩ ⟨n, .lin [(y, a), (x, b)] k0, l, s, e⟩
def Missing : Prop := ∀ l, Reads l → ∀ i < l.length, ¬ Reads (l.eraseIdx i)
/-- A run caps the level and the count of special primes of an image. -/
def Capped : Prop := ∀ l, Reads l → Numbered 0 l → Fitted l → ∀ c ∈ l, ∀ x n, c.call = .apply x n →
  c.level ≤ n.shape.2.1 ∧ c.special ≤ n.shape.2.2.1
/-- The unfolding does not fix the counts of special primes, and the rule does: the list with all counts 0 unfolds to the
program and breaks the rule. -/
def Uncounted : Prop := let l := lines.map fun c => { c with special := 0 }; Reads l ∧ ¬ Counted l
/-- The unfolding does not fix the names of constants: two names with different numbers stand for one element. -/
def Renamed : Prop := (Constant.diagonal 15 15).element = (Constant.diagonal 23 15).element ∧
  (Constant.diagonal 15 15).code ≠ (Constant.diagonal 23 15).code
/-- The line with the key dealt 2 in the place of rs 4. -/
def Line.slipped (c : Line) : Line := match c.call with
  | .apply x (.made 6) => { c with call := .apply x (.dealt 2) } | _ => c
/-- The list with this slip at all 34 places has another digest. -/
def Slipped : Prop := digest ((lines.map Line.slipped).map Line.code) ≠ digest (lines.map Line.code)
/-- The digest alone does not fix a list: some list with the length and the digest of lines does not unfold to the program. -/
def Shared : Prop := ∃ l : List Line, l.length = 1619 ∧ digest (l.map Line.code) = digest (lines.map Line.code) ∧ ¬ Reads l
/-- A change of one number below the modulus moves the digest. -/
def Moved : Prop := ∀ before after a b x y, x ≠ y → x < 2 ^ 127 - 1 → y < 2 ^ 127 - 1 →
  digest (before ++ (a ++ x :: b) :: after) ≠ digest (before ++ (a ++ y :: b) :: after)

/-! ## The constants -/
/-- Some elements are tested for all constants and blocks at once. -/
def Met : Prop := ∃ pick, Tested .univ pick
/-- With no test, Taken fails: no choice that fits has the element 1 for the scalar 0. -/
def Untested : Prop := ∀ α (C : Short), C.Fits → (Constant.scalar 1 0).element ⟨C, α⟩ ≠ 1
/-- With no rule on alike constants, Taken fails: 0 and 769 pass the tests of two names for one plaintext. -/
def Unlike : Prop := ∀ α, let c := Constant.plain 1 (.spots []); let d := Constant.plain 1 (.marks [] 0)
  c.Meets α 0 ∧ d.Meets α 769 ∧ ∀ C, ¬ (c.element ⟨C, α⟩ = 0 ∧ d.element ⟨C, α⟩ = 769)
/-- A short element passes the test for a scalar, and it fails the test for the next number. -/
def Sample : Prop := ∀ α, (Constant.scalar 1 284991778028).Meets α (five ![-18, -19, -18, -19]) ∧
  ¬ (Constant.scalar 1 284991778029).Meets α (five ![-18, -19, -18, -19])

def Witnesses : Prop := (OtherKey ∧ OtherLevel ∧ OtherScalar ∧ Swapped ∧ Missing) ∧ (Capped ∧ Uncounted ∧ Renamed) ∧
  (Moved ∧ Slipped ∧ Shared) ∧ Met ∧ Untested ∧ Unlike ∧ Sample
end Graupel.Trace
