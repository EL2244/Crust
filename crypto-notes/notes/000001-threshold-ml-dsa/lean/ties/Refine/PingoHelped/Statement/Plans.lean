import Refine.PingoHelped.Statement.Rows
import Refine.Pingo.Statement.Keys
/-! # Rows with their keys, the head of a description, and the lists that follow from it

Sections 3 and 4 of specs/glaze-helped.md, the rule on named sets and turns of section 5, and test (A2) of section 6. A set of parties is a number with one bit for
each member. The head also serves helpers ahead and
dealt masks, so their rows stand here too. Their derived columns are those of params::derive, so half and theta on dealt masks are not
those of specs/glaze-helped-dealt.md. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Rust Classical
open Common (Bytes)
open _root_.Pingo
open Refine.Pingo (lex P take need orElse many)
open List (range)

/-- A row with the numbers of its key. The kind is 0 on a ramp, 1 on teams and 2 on a triangle. An estimate holds the size of its groups,
the variances of a noise and the weights. -/
structure Line where
  (base : Coin.Row) (kind : ℕ) (stock : Bool) (piece : ℕ × ℕ) (estimates : List (ℕ × (ℕ × ℕ) × List ℕ)) (cell : ℕ) (dealt : Bool)
  deriving DecidableEq

/-- Table 2 of specs/glaze-helped.md beside its Table 1. -/
def online : List Line := List.zipWith (fun r k => ⟨r, k.1, k.2.1, k.2.2.1, k.2.2.2, 10, false⟩) rows [
  (0, false, (198298641, 8322213), [(2, (224716716, 9430928), [356553, 133444])]),
  (2, false, (54358180, 2281309), []), (2, true, (0, 0), []),
  (0, false, (182480410, 7658352), [(2, (464599364, 19498341), [217641, 64269])]),
  (2, false, (54358180, 2281309), []), (2, true, (0, 0), []),
  (0, false, (251569657, 10557895), [(2, (1484521892, 62302526), [77583, 28739]), (3, (1301878408, 54637331), [72595, 11905, 16898])]),
  (0, false, (20906156, 877392), [(2, (66153905, 2776353), [297691, 145132])]),
  (0, false, (10871636, 456262), []), (2, false, (54358180, 2281309), []), (2, true, (0, 0), []),
  (0, false, (11746803, 492991), [(2, (42437432, 1781018), [298289, 147796])]),
  (2, false, (54358180, 2281309), []), (0, false, (7765455, 325902), []), (2, false, (54358180, 2281309), []), (2, true, (0, 0), []),
  (0, false, (6039798, 253479), []), (1, false, (27179090, 1140655), []), (1, false, (18119394, 760437), []),
  (1, false, (13589545, 570328), [])]
/-- The rows that serve helpers ahead. -/
def aheadLines : List Line := [
  ⟨⟨.ramp, 11, 11, 5, 6, 122500, 21750, 1024, 238, 16, 619632, 880, 3095, 5888, 17859653331208333576, 17140809515552066649, 53⟩, 0, false,
    (324735767, 13628535), [(2, (1739461755, 73001862), [75852, 25292]), (4, (2242274919, 94103962), [42491, 3363, 3084, 3735])], 10, false⟩,
  ⟨⟨.ramp, 9, 13, 4, 5, 120000, 21500, 966, 205, 15, 584536, 758, 2974, 5888, 15893804803302472621, 16694294726176865979, 52⟩, 0, false,
    (608811615, 25550652), [(3, (7892807713, 331245945), [17257, 4530, 3713]), (7, (5897862513, 247521936), [15443, 970, 337, 254, 802])], 10, false⟩,
  ⟨⟨.ramp, 13, 13, 6, 7, 123500, 22350, 1120, 281, 17, 677723, 1038, 3254, 6144, 21365339465334443020, 17879882077370928689, 54⟩, 0, false,
    (385290779, 16169913), [(2, (3418042349, 143448658), [42580, 14738]), (3, (8023267345, 336721085), [14774, 2805, 2913]),
      (5, (3967059965, 166489870), [24121, 1038, 644, 757, 1256])], 10, false⟩,
  ⟨⟨.family, 17, 17, 8, 9, 122500, 22250, 973, 278, 17, 588772, 1027, 3243, 6144, 16124997085224662465, 16748187951837720493, 56⟩, 2, false,
    (54358180, 2281309), [], 10, false⟩,
  ⟨⟨.family, 17, 17, 8, 9, 115000, 24250, 1294, 368, 19, 783012, 1360, 3576, 6400, 28519518175496850923, 19219439168165478022, 56⟩, 2, true,
    (0, 0), [], 10, false⟩] ++ online.filter fun l => l.base.active = l.base.f + 1
/-- The rows on dealt masks. -/
def dealtLines : List Line := [
  ⟨⟨.ramp, 25, 25, 12, 25, 115000, 22250, 463, 222, 15, 280166, 820, 3036, 5888, 3651204916878004114, 12821895978680575003, 60⟩, 0, false,
    (4181399, 175486), [], 10, true⟩,
  ⟨⟨.ramp, 25, 25, 12, 25, 120000, 21250, 430, 206, 15, 260197, 761, 2977, 5888, 3149270160418987123, 12567837002471508950, 60⟩, 0, false,
    (4181399, 175486), [], 11, true⟩]

namespace Line
variable (l : Line)
/-- The count of sets that a description lists. -/
def count : ℕ := if l.kind = 0 then 0 else if l.kind = 1 then l.base.active else l.base.f
/-- L, the least common multiple of the counts of a piece's holders in an active set, and the scale D. -/
def lcm : ℕ := if l.kind = 0 then (range (min (l.base.N + 1 - l.base.active) l.base.active)).foldl (fun a k => a.lcm (k + 1)) 1
  else if l.kind = 1 then 1 else 2
def scale : ℕ := if l.stock then l.lcm else 1024 * l.lcm
/-- The 9 numbers of the row and the 34 of the key. -/
def numbers : List ℕ := let r := l.base
  [r.T, r.N, r.f, r.active, r.dev1, r.dev2, r.B4, r.level2, r.nE, l.piece.1, l.piece.2, 0, 0] ++ (range 3).flatMap fun s =>
    let e := l.estimates.getD s (0, (0, 0), []); [e.1, e.2.1.1, e.2.1.2] ++ (range 7).map (e.2.2.getD · 0)
end Line

def members (G : ℕ) : List ℕ := (range 64).filter G.testBit
def size (G : ℕ) : ℕ := (members G).length
/-- A list of parties as a set. -/
def setOf (l : List ℕ) : ℕ := l.foldl (fun G p => G ||| 2 ^ p) 0

/-- What the head of a description fixes. forms is zero with helpers online, and receivers is zero on masks from seeds. -/
structure Plan where
  (line : Line) (approvers : ℕ) (closed : Bool) (lists : List ℕ) (receivers forms : ℕ)
namespace Plan
variable (x : Plan)
abbrev row : Coin.Row := x.line.base
def all : ℕ := 2 ^ x.row.N - 1
/-- Each holder stands in just one list, and the lists have their count and sizes. -/
def Parted : Prop := x.lists.length = x.line.count ∧ (∀ G ∈ x.lists, G ≠ 0) ∧ x.lists.Pairwise (· &&& · = 0) ∧
  (x.lists ≠ [] → x.lists.foldl (· ||| ·) 0 = x.all) ∧ (x.line.kind = 2 → x.lists.map size = .replicate (x.row.f - 1) 2 ++ [3])
/-- (G0) (a) to (d) with helpers online. -/
def Online : Prop := x.line ∈ online ∧ x.forms = 0 ∧ x.receivers = 0 ∧ x.row.f < x.approvers ∧ x.approvers ≤ x.row.N ∧ x.Parted ∧
  (x.closed → x.approvers ≤ x.row.T ∧ x.row.T < x.row.N)
def Ahead : Prop := x.line ∈ aheadLines ∧ 1 ≤ x.forms ∧ x.forms ≤ 3 ∧ x.receivers = 0 ∧ x.approvers = 0 ∧ x.Parted ∧ x.closed = false
def Dealt : Prop := x.line ∈ dealtLines ∧ x.forms = 0 ∧ 1 ≤ x.receivers ∧ x.receivers ≤ 6 ∧ x.row.f < x.approvers ∧ x.approvers ≤ x.row.N ∧
  x.lists = [] ∧ x.closed = false
def Valid : Prop := x.Online ∨ x.Ahead ∨ x.Dealt
/-- The 354 bytes before the lists. -/
def fixed : Bytes := [if x.forms = 0 then 4 else 5, if x.forms ≠ 0 then x.forms else if x.line.dealt then 2 else if x.closed then 129 else 1,
  x.line.kind, x.line.stock.toNat].flatMap (le 1) ++ [x.approvers, x.receivers, x.line.cell].flatMap (le 2) ++ x.line.numbers.flatMap (le 8)
def head : Bytes := x.fixed ++ x.lists.flatMap (le 8)

/-- A pool has one named active set, and then one turn. -/
def named : Bool := x.forms ≠ 0 ∨ x.line.kind ≠ 0
def turns : ℕ := if x.named ∨ x.row.active = x.row.T then 1 else x.row.T
def IsOpen : Prop := x.row.T < x.row.N ∧ x.closed = false
/-- (A2). -/
def Approving (V S : ℕ) : Prop := V &&& (if x.IsOpen then x.all else S) = V ∧ size V = x.approvers
def CanBeActive (A : ℕ) : Prop := A &&& x.all = A ∧ size A = x.row.active ∧
  ∀ m < x.lists.length, size (A &&& x.lists[m]!) = if x.line.kind = 2 ∧ m + 1 = x.lists.length then 2 else 1

/-- g', the level g, and the holders of each seed. -/
def widest : ℕ := if x.line.kind = 0 then x.row.N - x.row.active + 1 else if x.line.kind = 1 then (x.lists.map size).foldl max 0 else 2
def level : ℕ := max x.widest (if x.line.dealt then x.receivers + 1 else x.row.T - x.row.f)
def seeded : List ℕ := lex (range x.row.N) x.level
def dealer (H : ℕ) : ℕ := (members H)[x.seeded.idxOf H % x.level]!
/-- The holders of each piece, and its carrier. -/
def holders : List ℕ := if x.line.kind = 0 then lex (range x.row.N) x.widest else if x.line.kind = 1 then x.lists
  else x.lists.dropLast ++ lex (members x.lists.getLast!) 2
def pieces : List (ℕ × ℕ) := x.holders.mapIdx fun m G => (G, (members G)[if x.line.kind = 0 then m % x.widest else 0]!)
/-- The sets for the key check of party i: on a ramp all with i, and else i with the least member of each other list, on a triangle
with the next corner, or with each other corner if i is one. -/
def rests (i : ℕ) : List ℕ := if x.line.kind = 0 then (lex (range x.row.N) x.row.active).filter (·.testBit i) else
  let A := setOf (x.lists.map fun G => if G.testBit i then i else (members G)[0]!)
  if x.line.kind = 1 then [A] else let o := (members x.lists.getLast!).filter (¬ A.testBit ·)
    (o.take (if x.lists.getLast!.testBit i then 2 else 1)).map (A ||| 2 ^ ·)
end Plan

/-- Reads a head. The 354 bytes must be those of a listed row, and the plan must pass (G0) (a) to (d). -/
def planned : P Plan := do
  let h ← take 354
  let field (i n : ℕ) := number ((h.drop i).take n)
  let forms := if field 0 1 = 5 then field 1 1 else 0
  let all : List Plan := (if forms = 0 then online.map (⟨·, field 4 2, decide (128 ≤ field 1 1), [], 0, 0⟩) else
    aheadLines.map (⟨·, 0, false, [], 0, forms⟩)) ++ dealtLines.map (⟨·, field 4 2, false, [], field 6 2, 0⟩)
  let x ← orElse .Refused (all.find? (·.fixed = h))
  let sets ← take (8 * x.line.count)
  let x := { x with lists := (range x.line.count).map fun m => number ((sets.drop (8 * m)).take 8) }
  need x.Valid .Refused
  pure x

end Refine.PingoHelped
