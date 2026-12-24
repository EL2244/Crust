import Refine.Yedoma.Statement.Basics
import ExactSeeds.Statement.Lines
/-! # Codes and the rows that they form

Sections 1 (the table of codes) and 3 of specs/yedoma.md. A code joins the words of dealers into lines.
With a circulant code of size M, the n lanes hold
n / M groups, and lane i (n / M) + g is line i of group g. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open Common (q)

/-- x₁ + X^shift ∏ (1 ± X^e) (x₂ + X^third x₃), where true marks a minus sign. -/
structure Circle where (size shift : ℕ) (third : Option ℕ) (factors : List (ℕ × Bool))
  deriving DecidableEq
inductive Code | leaders (f : ℕ) | circulant (c : Circle)
  deriving DecidableEq

namespace Code
/-- The code for f corrupt parties among m preparers. -/
def of (f m : ℕ) : Option Code :=
  if 1 ≤ f ∧ f ≤ 3 then some (leaders f) else match f with
  | 4 => some (circulant ⟨9, 8, none, [(6, false), (2, false)]⟩)
  | 5 => some (circulant ⟨11, 1, none, [(1, false), (1, false), (3, false)]⟩)
  | 6 => some (circulant ⟨13, 2, none, [(1, false), (1, false), (3, false)]⟩)
  | 7 => some (circulant ⟨15, 2, some 3, [(1, false), (2, true)]⟩)
  | 8 => some (circulant (if m < 25 then ⟨17, 15, some 16, [(4, true), (6, true)]⟩ else ⟨25, 23, none, [(5, false), (18, true), (6, true)]⟩))
  | 12 => some (circulant ⟨25, 15, some 10, [(23, false), (16, false), (22, false)]⟩)
  | _ => none
/-- The four codes of specs/exact-robust.md that this table lacks. The calls below serve them too. -/
def further : List Code := [circulant ⟨11, 5, none, [(1, false), (1, false), (7, false)]⟩, circulant ⟨13, 2, none, [(4, false), (9, false), (6, false)]⟩,
  circulant ⟨21, 8, none, [(1, true), (5, true), (9, false)]⟩, circulant ⟨23, 13, none, [(21, true), (17, true), (13, false)]⟩]
def Known (k : Code) : Prop := (∃ f m, of f m = some k) ∨ k ∈ further
/-- The words and the lines of a group, the leaders of a line, and the dealers of a group. -/
def words : Code → ℕ | leaders f => f + 1 | circulant c => 2 + c.third.isSome.toNat
def lines : Code → ℕ | leaders _ => 1 | circulant c => c.size
def leadersOf : Code → ℕ | leaders f => f | circulant _ => 0
def dealers : Code → ℕ | leaders f => f | circulant c => c.size

/-- Line i takes the value of line i - e, in a circle of size lines on n lanes. -/
def turn {α : Type} (size n e : ℕ) (x : ℕ → α) (l : ℕ) : α := x ((l + n - n / size * (e % size)) % n)
/-- The rows on n lanes, from the values x w of word w. -/
def row {R : Type} [CommRing R] (n : ℕ) (x : ℕ → ℕ → R) : Code → ℕ → R
  | leaders f => ∑ w ∈ Finset.range (f + 1), x w
  | circulant c => x 0 + turn c.size n c.shift (c.factors.foldl (fun u e => if e.2 then u - turn c.size n e.1 u else u + turn c.size n e.1 u)
      (x 1 + c.third.elim 0 (turn c.size n · (x 2))))
/-- The greatest value of the chain on words of width digits, and what its complements add. -/
def chain (width : ℕ) (c : Circle) : ℕ × ℕ :=
  c.factors.foldl (fun x e => let full := 2 ^ x.1.size - 1; if e.2 then (x.1 + full, full) else (2 * x.1, 2 * x.2))
    ((2 ^ width - 1) * 2 ^ c.third.isSome.toNat, 0)
/-- The same for a line. -/
def top (width : ℕ) : Code → ℕ | leaders f => (f + 1) * (2 ^ width - 1) | circulant c => 2 ^ width - 1 + (chain width c).1
def offset (width : ℕ) : Code → ℕ | leaders _ => 0 | circulant c => (chain width c).2
/-- The constant that the fold of a nonce adds. -/
def gap : Code → ℕ | leaders f => 8192 + f | circulant _ => 8191
def nonceConstant (k : Code) : ℕ := (k.offset 23 + k.gap) % q
def roundingConstant (k : Code) : ℕ := k.offset 23 % q
def shortConstant (k : Code) : ℕ := (k.offset 10 + 3) % 1021
def keyConstant (k : Code) : ℕ := (k.offset 23 + (8191 + q - 2 ^ 20)) % q
def lastWord (k : Code) (r : ℕ) : ℕ := if k = leaders 1 then r + 8191 else r
/-- The rows modulo m, from the residues under the words. -/
def mix (k : Code) (words : List (List ℕ)) (m : ℕ) : List ℕ :=
  let n := words.headI.length
  (List.range n).map fun l => (k.row n (fun w i => ((words.getD w []).getD i 0 : ZMod m)) l).val
end Code
def maskConstant : profile.Kind → ℕ | .Low => 513 | _ => 511

/-- The value of the code reads as k. -/
def IsCode : profile.Code → Code → Prop
  | .Leaders f, k => k = .leaders f.val
  | .Circulant c, k => c.count.val ≤ 3 ∧
      k = .circulant ⟨c.size.val, c.shift.val, c.third.map (·.val), (c.factors.val.take c.count.val).map fun e => (e.1.val, e.2)⟩

/-- **The calls on codes**, with the constants of the circuits. -/
def OnCodes : Prop := (∀ f m : Usize, profile.Code.of f m ⦃ o => Option.Rel IsCode o (Code.of f.val m.val) ⦄) ∧
  (∀ kind, lines.mask_constant kind ⦃ r => r.val = maskConstant kind ⦄) ∧ ∀ c k, IsCode c k → k.Known →
    profile.Code.words c ⦃ r => r.val = k.words ⦄ ∧ profile.Code.lines c ⦃ r => r.val = k.lines ⦄ ∧
    profile.Code.leaders c ⦃ r => r.val = k.leadersOf ⦄ ∧ profile.Code.dealers c ⦃ r => r.val = k.dealers ⦄ ∧
    lines.nonce_constant c ⦃ r => r.val = k.nonceConstant ⦄ ∧ lines.rounding_constant c ⦃ r => r.val = k.roundingConstant ⦄ ∧
    lines.short_constant c ⦃ r => r.val = k.shortConstant ⦄ ∧ lines.key_constant c ⦃ r => r.val = k.keyConstant ⦄ ∧
    ∀ x : U32, x.val < q → lines.last_word c x ⦃ r => r.val = k.lastWord x.val ⦄

/-- **mix forms the rows**, on words of n residues under a modulus below 2^30, where the lines of a group divide n. -/
def Mixes : Prop := ∀ c k, IsCode c k → k.Known → ∀ (words : Slice (zeroize.Zeroizing (alloc.vec.Vec U32))) (m : U32) (n : ℕ),
  0 < m.val → m.val < 2 ^ 30 → n < lanes → k.lines ∣ n → words.val.length = k.words →
  (∀ x ∈ words.val, x.val.val.length = n ∧ ∀ a ∈ x.val.val, a.val < m.val) →
  lines.mix c words m ⦃ r => nats r.val = k.mix (words.val.map fun x => nats x.val.val) m.val ⦄

open _root_.ExactSeeds.Lines in
/-- **The rows are those of the model's circulant code**, and four of the codes are those whose rank the model proves. The codes for
f = 5, 6 and 7 have no rank here, and the rows of leaders no tie. Word 0 is the column none, and words 1 and 2 are the columns some 0 and some 1. -/
def RowsOfModel : Prop :=
  (∀ (c : Circle) [NeZero c.size] (groups : ℕ) (x : ℕ → ℕ → ℤ) (i : ZMod c.size) (g : ℕ), g < groups →
    let turns : List ℕ := 0 :: c.third.toList
    (Code.circulant c).row (c.size * groups) x (i.val * groups + g) =
      ∑ d : Option (Fin turns.length) × ZMod c.size,
        (circulant (c.shift : ZMod c.size) (c.factors.map fun e => ((e.1 : ZMod c.size), if e.2 then -1 else 1))
          fun u : Fin turns.length => (turns[u] : ZMod c.size)).E i d * x (d.1.elim 0 (·.val + 1)) (d.2.val * groups + g)) ∧
  code9 = circulant 8 [(6, 1), (2, 1)] ![0] ∧ Code.of 4 9 = some (.circulant ⟨9, 8, none, [(6, false), (2, false)]⟩) ∧
  code17 = circulant 15 [(4, -1), (6, -1)] ![0, 16] ∧ Code.of 8 17 = some (.circulant ⟨17, 15, some 16, [(4, true), (6, true)]⟩) ∧
  code25 = circulant 23 [(5, 1), (18, -1), (6, -1)] ![0] ∧
    Code.of 8 25 = some (.circulant ⟨25, 23, none, [(5, false), (18, true), (6, true)]⟩) ∧
  code25' = circulant 15 [(23, 1), (16, 1), (22, 1)] ![0, 10] ∧
    Code.of 12 25 = some (.circulant ⟨25, 15, some 10, [(23, false), (16, false), (22, false)]⟩)

end Refine.Yedoma
