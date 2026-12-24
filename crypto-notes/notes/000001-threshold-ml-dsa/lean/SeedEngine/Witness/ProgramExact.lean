import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.PlainRules

/-! # A sum place that a tie makes exact

Round 1 keeps the square of a drawn residue, and round 2 opens its cube. In round 3 each holder adds a number in three bits of
its own to a wire whose coefficient reads the cube, and sends whole terms. One tie says that these numbers, the wire and the
reply meet their equation. Its gap is the shown sum less the reply, plus the numbers of the corrupt holders. -/
noncomputable section
namespace SeedEngine.Witness.Exact
open Finset Function Classical Setting Sizes Proof.Plain

/-- The places. -/
inductive Place
  | square
  | cube
  | total

instance : Fintype Place := Fintype.ofEquiv _ (proxy_equiv% Place)

/-- The sources in a stream: pieces of two residues, and of three bits for each holder. -/
abbrev Src (N : ℕ) := ZMod q × ZMod q × (Fin N → Fin 3 → ZMod 2)

/-- The names. A stream holds the sources and a piece of the one mask, and a request is named by its salts. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Place
  Claim := Empty
  Tie := Unit
  Num := Unit
  Digit := Fin 3
  sort _ := .res
  claimSort _ := .res
  Car _ := Empty
  Las _ := Empty
  Out _ := Unit
  Stream := Src N × ZMod q
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Src N × (Place → ZMod q)
  Name := Fin N → Digest

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

/-- The layout of the streams. -/
def layout : (G Z).Layout := ⟨Src Z.N, Prod.fst, .refl _⟩

/-- The residue that is squared and cubed. -/
def root : (G Z).Wire Z.res := .drawn 0 fun t => ⟨t.1.1, trivial⟩
/-- The residue under the sum. -/
def base : (G Z).Wire Z.res := .drawn 0 fun t => ⟨t.1.2.1, trivial⟩
/-- Bit `i` of holder `j`. -/
def digit (j : Fin Z.N) (i : Fin 3) : (G Z).Wire (G Z).bits := .known 0 j fun t => ⟨Z.bit.up (t.1.2.2 j i), Z.bit.up_mem _⟩
/-- The kept square, as mask plus reply. -/
def square : (G Z).Wire Z.res := .held (G := G Z) .square 0 none Prod.snd
/-- The wire of the sum: the second residue times the opened cube. -/
def scaled : (G Z).Wire Z.res := (base Z).map fun e => .times Z.res ⟨e .cube, trivial⟩
/-- The side of the tie: the reply of the sum less its wire. -/
def side : (G Z).Wire Z.res :=
  (Wire.public' (G := G Z) (k := Z.res) 0 fun e => ⟨e .total, trivial⟩).add
    ((base Z).map fun e => .times Z.res ⟨-e .cube, trivial⟩)

/-- The number of `j`, from the streams `t` that it holds. -/
def count (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ℕ :=
  number (fun i : Fin 3 => 2 ^ i.val) fun i => ∑ U, ((t U).map fun a => a.1.2.2 j i).getD 0 ≠ 0

/-- The roles of the places. -/
def role : (p : Place) → (G Z).Role Z.res
  | .square => .kept univ ⟨[(root Z, root Z)], []⟩
  | .cube => .opened univ ⟨[(root Z, square Z)], []⟩ .bare
  | .total => .sum univ (fun j o _ _ => (count Z j o.t : ZMod q)) [scaled Z] id false

/-- The rounds. -/
def round : Place → ℕ
  | .square => 1
  | .cube => 2
  | .total => 3

/-- The one output is the kept square. -/
def out : (s : Row4) → Unit → Option ((G Z).Output (Z.kind s))
  | .res, _ => some ⟨square Z, none, ∅⟩
  | _, _ => none

/-- The program without the positions of its leaves. -/
def core : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := round, role := role Z, mask := fun _ => Prod.snd, depth := 7, out := out Z
    dealers := univ, numbers := fun _ => univ, weight := fun _ _ i => 2 ^ i.val, bit := fun j _ i => digit Z j i
    factor := 1, side := fun _ => side Z, tied := 3 }

/-- The program. -/
def program : (G Z).Program := { core Z with leafAt := leaves (core Z) }

/-- Each list of salts names a request. -/
def parse (x : Fin Z.N → Digest) : Option (G Z).Request := some ⟨program Z, x, fun _ c => c.elim⟩

/-- The gap: the numbers of the corrupt holders, plus the shown sum, less the reply. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) (_ : (G Z).Ties) : ZMod q :=
  ∑ j ∈ Z.corrupt, (count Z j fun U => if j ∈ U.1 then none else t U : ZMod q) + shown .total - e .total

/-- The matching. -/
def matching (P : (G Z).Program) : (G Z).Matching := P.natural (layout Z) (gap Z)

theorem framed : Framed (program Z) := ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The program keeps, opens and sums. -/
theorem roles : (∃ φ, (program Z).role .square = .kept univ φ ∧ φ.prods.length = 1) ∧ (program Z).Opens .cube .bare ∧
    ∃ term w, (program Z).role .total = .sum univ term [w] id false :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, _, _, rfl⟩

/-- It has a link, in which all holders are dealers. -/
theorem linked : (program Z).Linked ∧ (program Z).dealers = univ := ⟨univ_nonempty, rfl⟩

/-- It is not sealed. -/
theorem not_sealed : ¬ (program Z).Sealed := fun h => h .cube

end SeedEngine.Witness.Exact
