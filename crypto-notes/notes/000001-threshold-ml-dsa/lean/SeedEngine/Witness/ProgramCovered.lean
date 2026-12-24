import SeedEngine.Witness.ProgramSetting

/-! # A sealed program with a covered place

Each holder knows a bit and inputs it, with the own claim that the input is this bit. An open place shows the sum of all
inputs, and a kept place holds the product of two of them. Each holder may read its bit after a first pass. The open place is
covered. For a holder outside `C⁺`, it is matched to the mask of the input of this holder, and the input to the bit. -/
noncomputable section
namespace SeedEngine.Witness.Covered
open Finset Function Classical Setting

/-- The places: an input of each holder, the sum of the inputs, and a product. -/
inductive Seat (N : ℕ)
  | input (p : Fin N)
  | total
  | product

instance (N : ℕ) : Fintype (Seat N) := Fintype.ofEquiv _ (proxy_equiv% Seat N)

/-- A stream holds a piece of the bit of each holder, of the mask of each input, and of the mask of the product. -/
abbrev Strand (N : ℕ) := (Fin N → ZMod 2) × (Fin N → ZMod 2) × ZMod 2

/-- The names. All values are bits, and a request is named by its salts. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Seat N
  Claim := Fin N
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort _ := .bit
  claimSort _ := .bit
  Car _ := Empty
  Las _ := Empty
  Out _ := Option (Fin N)
  Stream := Strand N
  Priv := Unit
  Entry := Unit
  Read := ZMod 2
  Tag := Unit
  Rest := (Fin N → ZMod 2) × (Seat N → ZMod 2)
  Name := Fin N → Digest

variable (Z : Sizes)

/-- The setting. -/
abbrev setting : Setting := Z.setting (names Z.N)

instance : (setting Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (setting Z).plus = Z.plus := rfl

/-- The pieces of masks. -/
def mask : Seat Z.N → Strand Z.N → ZMod 2
  | .input p, t => t.2.1 p
  | .total, _ => 0
  | .product, t => t.2.2

/-- The bit of `p`, as `p` computes it from its streams. -/
def own (p : Fin Z.N) (t : (setting Z).Sets → Option (Strand Z.N)) : ZMod 2 := ∑ U, ((t U).map fun a => a.1 p).getD 0

/-- The bit of `p`, as a wire known to `p`. -/
def source (p : Fin Z.N) : (setting Z).Wire Z.bit := .known 0 p fun t => ⟨Z.bit.up (t.1 p), Z.bit.up_mem _⟩

/-- The wire of the input of `p`. -/
def given (p : Fin Z.N) : (setting Z).Wire Z.bit := .held (G := setting Z) (.input p) 0 (some p) (mask Z (.input p))

/-- The wire of the product. -/
def both : (setting Z).Wire Z.bit := .held (G := setting Z) .product 0 none (mask Z .product)

/-- The roles. -/
def role : Seat Z.N → (setting Z).Role Z.bit
  | .input p => .input p fun o _ => own Z p o.t
  | .total => .opened univ ⟨[], univ.toList.map (given Z)⟩ .covered
  | .product => .kept univ ⟨[(given Z 0, given Z 1)], []⟩

/-- The outputs: each input, known to its owner, and the product. -/
def out : (s : Row4) → Option (Fin Z.N) → Option ((setting Z).Output (Z.kind s))
  | .bit, some p => some ⟨given Z p, none, {p}⟩
  | .bit, none => some ⟨both Z, some (), ∅⟩
  | _, _ => none

/-- The program. -/
def program : (setting Z).Program :=
  { Z.empty (names Z.N) with
    round := fun | .input _ => 1 | _ => 2
    role := role Z
    mask := mask Z
    depth := 2
    claim := fun p => some (p, ⟨[], [given Z p, source Z p]⟩)
    out := out Z
    late := own Z }

/-- Each list of salts names the program. -/
def parse (salt : Fin Z.N → Digest) : Option (setting Z).Request := some ⟨program Z, salt, fun _ c => c.elim⟩

/-- The sources in a stream are the pieces of the bits. -/
def layout : (setting Z).Layout := ⟨Fin Z.N → ZMod 2, Prod.fst, .refl _⟩

theorem exists_outside : ∃ p, p ∉ Z.plus.1 := by
  by_contra h
  have : Z.plus.1 = univ := eq_univ_of_forall fun p => by_contra fun hp => h ⟨p, hp⟩
  have c := Z.plus.2
  rw [this, card_univ, Fintype.card_fin] at c
  have := Z.many
  omega

/-- A holder outside `C⁺`. -/
def star : Fin Z.N := (exists_outside Z).choose

/-- The matching. The sum takes the mask of the input of the chosen holder, and this input takes its bit. The order is: the other
inputs, the sum, the input of the chosen holder, the product. -/
def matching : (setting Z).Matching where
  piece t
    | .input p => if p = star Z then (t Z.plus).1 p else (t Z.plus).2.1 p
    | .total => (t Z.plus).2.1 (star Z)
    | .product => (t Z.plus).2.2
  rest t := (update (t Z.plus).1 (star Z) 0, fun
    | .input p => if p ∈ Z.plus.1 then (t Z.plus).2.1 p else 0
    | _ => 0)
  rank
    | .input p => if p = star Z then 2 else 0
    | .total => 1
    | .product => 3
  gap _ _ _ _ := 0

end SeedEngine.Witness.Covered
