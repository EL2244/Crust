import SeedEngine.Witness.ProgramSetting

/-! # A program with a lifted bit modulo 16

A value `ϱ` modulo 16 is drawn, and `ϑ = ϱ² + ϱ` opens at a fixed place with the public test *even*. The parity of `ϱ` masks the
kept product of two drawn bits. With the even root `ϱ₀` of `ϑ` and the reply `e`, the lifted wire is
`e + (1 - 2e)(ϱ - ϱ₀)/(-1 - 2ϱ₀)`. It is an output, and a loose place reads it. A bare place opens the kept bit plus a drawn bit, so
the program is not sealed. -/
noncomputable section
namespace SeedEngine.Witness.Lifted
open Finset Function Classical Setting

/-- The places. -/
inductive Place
  | square
  | gate
  | shown
  | tag

instance : Fintype Place := Fintype.ofEquiv _ (proxy_equiv% Place)

/-- The kind of values at each place. -/
@[reducible] def sort : Place → Row4
  | .square | .tag => .word
  | _ => .bit

/-- A stream holds a piece of `ϱ`, of the loose mask, and of three bits. -/
abbrev Strand := ZMod 16 × ZMod 16 × (Fin 3 → ZMod 2)

/-- The names. A request is named by its salts. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Place
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort := sort
  claimSort _ := .bit
  Car _ := Empty
  Las _ := Empty
  Out _ := Bool
  Stream := Strand
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := ZMod 16 × (Fin 3 → ZMod 2)
  Name := Fin N → Digest

/-- The parity. -/
def par : ZMod 16 →+* ZMod 2 := ZMod.castHom (by norm_num) _

/-- The even root of an even value: `(ϑ - ϑ²)² + (ϑ - ϑ²) = ϑ` modulo 16. -/
def root (θ : ZMod 16) : ZMod 16 := θ - θ ^ 2

/-- The factor `(1 - 2e)/(-1 - 2ϱ₀)`. The cube of a unit modulo 16 is its inverse. -/
def slope (e : ZMod 2) (θ : ZMod 16) : ZMod 16 := (1 - 2 * e.val) * (-1 - 2 * root θ) ^ 3

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

/-- A value modulo 16, in its ring. -/
def word (v : ZMod 16) : Z.word.W := ⟨Z.word.up v, Z.word.up_mem v⟩

/-- The pieces of masks. That of the kept place is the parity of the piece of `ϱ`. -/
def mask : (p : Place) → Strand → (Z.kind (sort p)).V
  | .gate, t => par t.1
  | .tag, t => t.2.1
  | _, _ => 0

/-- The value `ϱ`. -/
def rho : (G Z).Wire Z.word := .drawn 0 fun t => word Z t.1
/-- A drawn bit. -/
def bit (i : Fin 3) : (G Z).Wire Z.bit := .drawn 0 fun t => ⟨Z.bit.up (t.2.2 i), Z.bit.up_mem _⟩
/-- The kept bit, as mask plus reply. -/
def gate : (G Z).Wire Z.bit := .held (G := G Z) .gate 0 none (mask Z .gate)
/-- The lifted wire. -/
def lifted : (G Z).Wire Z.word :=
  ((rho Z).map fun e => .times Z.word (word Z (slope (e .gate) (e .square)))).add (Wire.public' (G := G Z) (k := Z.word) 0
    fun e => word Z (ZMod.val (n := 2) (e .gate) - slope (e .gate) (e .square) * root (e .square)))

/-- The roles. -/
def role : (p : Place) → (G Z).Role (Z.kind (sort p))
  | .square => .opened univ ⟨[(rho Z, rho Z)], [rho Z]⟩ .fixed
  | .gate => .kept univ ⟨[(bit Z 0, bit Z 1)], []⟩
  | .shown => .opened univ ⟨[], [gate Z, bit Z 2]⟩ .bare
  | .tag => .loose univ ⟨[], [lifted Z]⟩ none

/-- The outputs: the lifted wire and the loose mask. -/
def out : (s : Row4) → Bool → Option ((G Z).Output (Z.kind s))
  | .word, false => some ⟨lifted Z, some (), ∅⟩
  | .word, true => some ⟨.mask 0 none (mask Z .tag), none, ∅⟩
  | _, _ => none

/-- The program. -/
def program : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := fun | .square | .gate => 1 | _ => 2
    role := role Z
    mask := mask Z
    depth := 2
    test := fun _ e => par (e .square) = 0
    out := out Z }

/-- Each list of salts names the program. -/
def parse (salt : Fin Z.N → Digest) : Option (G Z).Request := some ⟨program Z, salt, fun _ c => c.elim⟩

/-- The sum of the pieces `g` over all sets. -/
def total {V : Type} [AddCommMonoid V] (g : Strand → V) (t : (G Z).Sets → Strand) : V := ∑ U, g (t U)

/-- The matching. The hidden piece of `ϱ` is written as the pair `(ϱ² + ϱ, ϱ mod 2)`. -/
def matching : (G Z).Matching where
  piece t
    | .gate => par (total Z (·.1) t)
    | .tag => (t Z.plus).2.1
    | _ => 0
  rest t := (total Z (·.1) t ^ 2 + total Z (·.1) t, (t Z.plus).2.2)
  rank
    | .tag => 1
    | _ => 0
  gap _ _ _ _ := 0

end SeedEngine.Witness.Lifted
