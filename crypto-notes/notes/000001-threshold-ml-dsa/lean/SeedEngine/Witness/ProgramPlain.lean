import SeedEngine.Witness.ProgramSetting

/-! # Two plain programs

The first program holds inputs, a kept product of bits, a bare open place, a sum place with a cut and a note, a loose tag on a
lasting wire, an own claim, a tie with its link, and outputs with addresses. The second carries two of these outputs. Party 0
owns the inputs and is the dealer, and party 1 gets the tag. Neither program reads the corrupt set or `C⁺`. -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting

/-- The places. -/
inductive Place
  | digit (i : Fin 23)
  | bit
  | product
  | gate
  | shown
  | total
  | void
  | tag

instance : Fintype Place := Fintype.ofEquiv _ (proxy_equiv% Place)

/-- The kind of values at each place. -/
@[reducible] def sort : Place → Row4
  | .total => .res
  | .tag => .tag
  | _ => .bit

/-- The pieces of sources in one stream: four bits, two residues, a residue for each holder and the key of a tag. -/
structure Src (N : ℕ) where
  (u v r r' : ZMod 2)
  (R ρ : ZMod q)
  y : Fin N → ZMod q
  κ : FieldF

set_option synthInstance.maxSize 4096 in
instance (N : ℕ) : Fintype (Src N) := Fintype.ofEquiv _ (proxy_equiv% Src N)
instance (N : ℕ) : Nonempty (Src N) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

variable (Z : Sizes)

/-- A value for each place. -/
abbrev Vector := (p : Place) → (Z.kind (sort p)).V

/-- The names. A stream holds the sources and a position for each place. A request names the salts, and for the second program
the name and the last digest of the batch that made the carried wires. -/
@[reducible] def names : Names where
  Place := Place
  Claim := Unit
  Tie := Unit
  Num := Unit
  Digit := Fin 23
  sort := sort
  claimSort _ := .bit
  Car _ := Bool
  Las _ := Unit
  Out _ := Bool
  Stream := Src Z.N × Vector Z
  Priv := ZMod 2
  Entry := ZMod q
  Read := ZMod q
  Tag := Bool
  Rest := (Src Z.N × Vector Z) × Vector Z
  Name := (Fin Z.N → Digest) × Option (Digest × Digest)

/-- The setting. -/
abbrev G := Z.setting (names Z)

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

variable {Z}

/-- A drawn value. -/
def drawn (k : Kind (Fin Z.N) (Fin 1)) (g : Src Z.N → k.V) : (G Z).Wire k := .drawn 0 fun t => ⟨k.up (g t.1), k.up_mem _⟩

/-- A value known to `j`. -/
def known (k : Kind (Fin Z.N) (Fin 1)) (j : Fin Z.N) (g : Src Z.N → k.V) : (G Z).Wire k :=
  .known 0 j fun t => ⟨k.up (g t.1), k.up_mem _⟩

/-- The wire `μ + e` of a place. -/
def held (p : Place) (owner : Option (Fin Z.N)) : (G Z).Wire (Z.kind (sort p)) := .held (G := G Z) p 0 owner fun t => t.2 p

/-- The sum of the pieces that a party holds. -/
def pieces {V : Type} [AddCommMonoid V] (g : Src Z.N → V) (t : (G Z).Sets → Option (G Z).Stream) : V :=
  ∑ U, ((t U).map fun a => g a.1).getD 0

/-- The cut of a residue to its top ten bits. -/
def cut (v : ZMod q) : ZMod q := (v.val / 2 ^ 13 * 2 ^ 13 : ℕ)

variable (Z)

/-- The places of the first program. -/
def firstRole : (p : Place) → (G Z).Role (Z.kind (sort p))
  | .digit i => .input 0 fun o _ => (((Modulus.large 9).preimage (pieces (·.R) o.t) i).toNat : ZMod 2)
  | .bit => .input 0 fun o _ => o.priv
  | .product => .input 0 fun o _ => pieces (·.u) o.t * pieces (·.v) o.t
  | .gate => .kept univ ⟨[(held .bit (some 0), drawn Z.bit (·.r))], []⟩
  | .shown => .opened univ ⟨[], [held .gate none, drawn Z.bit (·.r')]⟩ .bare
  | .total => .sum univ (fun j o _ y => pieces (·.y j) o.t + y) [drawn Z.res (·.ρ)] cut true
  | .void => .note 0 fun _ _ d => if ZMod.val (n := q) (d .total) < 2 ^ 13 then 1 else 0
  | .tag => .loose univ ⟨[(known Z.tag 1 (·.κ), (Wire.last (G := G Z) .res ()).map fun _ => Z.resToTag)], []⟩ (some 1)

/-- The outputs of the first program: two bits with addresses, the mask of the tag and its key. -/
def firstOut : (s : Row4) → Bool → Option ((G Z).Output (Z.kind s))
  | .bit, false => some ⟨held .gate none, some false, ∅⟩
  | .bit, true => some ⟨held .bit (some 0), some true, {0}⟩
  | .tag, false => some ⟨.mask 0 none fun t => t.2 .tag, none, ∅⟩
  | .tag, true => some ⟨known Z.tag 1 (·.κ), none, {1}⟩
  | _, _ => none

/-- The first program, without its trees. -/
def core : (G Z).Program :=
  { Z.empty (names Z) with
    round := fun | .gate => 2 | .shown => 3 | _ => 1
    role := firstRole Z
    mask := fun p t => t.2 p
    depth := 5
    test := fun _ e => e .void = (0 : ZMod 2)
    claim := fun _ => some (0, ⟨[(known Z.bit 0 (·.u), known Z.bit 0 (·.v))], [held .product (some 0)]⟩)
    needs := fun s _ => s = .res
    out := firstOut Z
    early := fun j => pieces (·.y j)
    late := fun _ => pieces (·.R)
    dealers := {0}
    numbers := fun _ => {()}
    weight := fun _ _ => gammaWeight
    bit := fun _ _ i => held (.digit i) (some 0)
    factor := 1
    side := fun _ => known Z.res 0 (·.R)
    blocks := fun | .more _ => [] | _ => List.replicate 6 8 }

/-- The first program. -/
def first : (G Z).Program := { core Z with leafAt := Sizes.leaves (core Z) }

/-- The places of the second program. -/
def secondRole : (p : Place) → (G Z).Role (Z.kind (sort p))
  | .bit => .input 0 fun o _ => Z.bit.pr ((o.vals .bit true).getD 0)
  | .gate => .kept univ ⟨[(Wire.carry (G := G Z) 0 .bit false, Wire.carry (G := G Z) 0 .bit true)], []⟩
  | _ => .idle

/-- The second program, for the name of the batch that made the carried wires. -/
def second (rid : Digest) : (G Z).Program :=
  { Z.empty (names Z) with
    round := fun | .bit | .gate => 1 | _ => 0
    role := secondRole Z
    mask := fun p t => t.2 p
    claim := fun _ => some (0, ⟨[], [held .bit (some 0), Wire.carry (G := G Z) 0 .bit true]⟩)
    reads := fun | .bit, b => some ⟨rid, b, 0, if b then {0} else ∅⟩ | _, _ => none
    out := fun | .bit, false => some ⟨held .gate none, none, ∅⟩ | _, _ => none }

/-- The public rule from names to requests. -/
def parse : (names Z).Name → Option (G Z).Request
  | (salt, none) => some ⟨first Z, salt, fun _ b => (0, b)⟩
  | (salt, some (rid, g)) => some ⟨second Z rid, salt, fun _ b => (g, b)⟩

variable {Z}

/-- The sources of a stream, with the positions that serve no mask. -/
def layout (P : (G Z).Program) : (G Z).Layout where
  Src := Src Z.N × Vector Z
  src t := (t.1, fun p => if P.Masked p then 0 else t.2 p)
  pack := .refl _

/-- The gap is zero if the dealer is outside `C⁺`, and else it reads known streams only. -/
def gap (P : (G Z).Program) (t : (G Z).Sets → Option (G Z).Stream) (x : (G Z).Vals) (e _shown : (G Z).Replies) : (G Z).PerTie :=
  if 0 ∈ Z.plus.1 then P.gap ⟨fun U => (t U).getD (Classical.arbitrary _), x, 0, 0⟩ e else 0

/-- The natural matching. -/
def matching (P : (G Z).Program) : (G Z).Matching := P.natural (layout P) (gap P)

end SeedEngine.Witness.Pair
