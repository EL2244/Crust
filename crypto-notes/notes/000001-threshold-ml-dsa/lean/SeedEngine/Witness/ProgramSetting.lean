import SeedEngine.Witness.ProgramRings

/-! # A setting at the sizes in use, and a frame for programs

The setting has nine sums, digests of 64 bytes, MACs of 32 bytes, trees of ten layers and six levels. The frame gives a program
the layout of its link and its check. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting

/-- The four kinds of values. -/
inductive Row4
  | bit
  | res
  | tag
  | word

instance : Fintype Row4 := Fintype.ofEquiv _ (proxy_equiv% Row4)

/-- The names and streams of some programs. -/
structure Names where
  (Place Claim Tie Num Digit : Type)
  [places : Fintype Place] [claims : Fintype Claim] [ties : Fintype Tie] [nums : Fintype Num] [digits : Fintype Digit]
  sort : Place → Row4
  claimSort : Claim → Row4
  (Car Las Out : Row4 → Type)
  [cars : ∀ s, Fintype (Car s)] [lass : ∀ s, Fintype (Las s)] [outs : ∀ s, Fintype (Out s)]
  Stream : Type
  [stream : Fintype Stream] [stream' : Nonempty Stream]
  (Priv Entry Read Tag Rest Name : Type)
  [read : Inhabited Read]
  Tail : Type := Unit
  [tail : Fintype Tail] [tail' : Nonempty Tail]

attribute [instance] Names.places Names.claims Names.ties Names.nums Names.digits Names.cars Names.lass Names.outs Names.stream
  Names.stream' Names.read Names.tail Names.tail'

/-- Digests of 64 bytes. -/
abbrev Digest := Fin 512 → ZMod 2

namespace Sizes
variable (Z : Sizes)

/-- The kinds. -/
@[reducible] def kind : Row4 → Kind (Fin Z.N) (Fin 1)
  | .bit => Z.bit
  | .res => Z.res
  | .tag => Z.tag
  | .word => Z.word

variable (n : Names)

/-- The setting. -/
@[reducible] def setting : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin 1
  base := 0
  S := Row4
  kind := Z.kind
  Mod := Unit
  modulus _ := .large 9
  R := Unit
  K := Z.ringK
  F _ := Z.ringF
  more _ := Z.ringR
  E := FieldE
  ptsE := Z.spotsE.points
  slotE := Z.spotsE.slots.a
  isSlotE := Z.spotsE.slots.slot
  prE := prE
  prE_one := prE_one
  ptsQ _ := Z.spotsQ.points
  slotQ _ := Z.spotsQ.slots.a
  isSlotQ _ := Z.spotsQ.slots.slot
  embE := intoK
  embQ _ := algebraMap (ZMod q) FieldF
  θ _ t := basisF (t.castLE (by norm_num))
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := 10
  top := 6
  Place := n.Place
  Claim := n.Claim
  Tie _ := n.Tie
  Num := n.Num
  Digit := n.Digit
  sort := n.sort
  claimSort := n.claimSort
  Car := n.Car
  Las := n.Las
  Out := n.Out
  lasSlot _ _ := 0
  Stream := n.Stream
  Priv := n.Priv
  Entry := n.Entry
  Read := n.Read
  Tag := n.Tag
  Rest := n.Rest
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := n.Name
  Str := ℕ
  A := n.Place ⊕ n.Claim ⊕ Bool ⊕ Bool × Fin Z.N
  B := Fin (parts 10)
  Tail := n.Tail

instance : (Z.setting n).Chosen := ⟨Z.plus⟩

theorem bits_eq : (Z.setting n).bits = Z.bit := rfl
theorem residue_eq : (Z.setting n).residue () = Z.res := rfl

/-- Each kind is checked in one ring. -/
def ways : (s : Row4) → (c : (Z.setting n).Rg) → Option ((Z.kind s).Into ((Z.setting n).ring c))
  | .bit, .two => some Z.bitInto
  | .res, .odd _ => some Z.resInto
  | .tag, .odd _ => some Z.tagInto
  | .word, .more _ => some Z.wordInto
  | _, _ => none

/-- Distinct pairs for the rows. -/
def pairs : (Z.setting n).Line → (Z.setting n).A × Option (Z.setting n).B
  | .place p => (.inl p, none)
  | .claim c => (.inr (.inl c), none)
  | .coin b => (.inr (.inr (.inl b)), none)
  | .layer j i => (.inr (.inr (.inr (false, j))), some i)
  | .leaves j => (.inr (.inr (.inr (true, j))), none)

instance : Fintype (Z.setting n).Leaf := Fintype.ofEquiv _ (proxy_equiv% (Z.setting n).Leaf)

/-- Positions for the leaves, which are distinct if they fit a tree of ten layers. -/
def position : (Z.setting n).Leaf → List.Vector Bool 10 := epsilon Injective

/-- A program with no place, claim, tie or output. All holders are preparers, and each ring folds six times by eight. -/
def empty : (Z.setting n).Program where
  preparers := univ
  targets := univ
  round := 0
  role _ := .idle
  mask := 0
  maskSlot := 0
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim _ := none
  reads _ _ := none
  needs _ _ := False
  out _ _ := none
  early _ _ := default
  late _ _ := default
  dealers := ∅
  numbers _ := ∅
  weight := 0
  bit _ _ _ := .public' 0 0
  factor := 0
  side _ := .public' 0 0
  tied := 1
  layers _ := 10
  leafAt _ _ := none
  wide := univ
  narrow := univ
  into := Z.ways n
  lines := univ.toList
  pair := Z.pairs n
  scale _ := 1
  blocks _ := List.replicate 6 8
  layout _ _ i := some i

variable {Z n}

/-- The leaves that a dealer uses, at their positions. -/
def leaves (P : (Z.setting n).Program) (j : Fin Z.N) (x : List Bool) : Option (Z.setting n).Leaf :=
  if h : ∃ l, P.Uses j l ∧ (Z.position n l).toList = x then some h.choose else none

/-- The program keeps the layout of `empty`, and its trees hold the leaves in use. -/
structure Framed (P : (Z.setting n).Program) : Prop where
  preparers : P.preparers = univ
  targets : P.targets = univ
  layers : P.layers = fun _ => 10
  leafAt : P.Linked → P.leafAt = leaves P
  wide : P.wide = univ
  narrow : P.narrow = univ
  into : P.into = Z.ways n
  lines : P.lines = univ.toList
  pair : P.pair = Z.pairs n
  scale : P.scale = fun _ => 1
  layout : P.layout = fun _ _ i => some i

/-- A profile in which all strings below the number of messages are replies and all rings have rows. -/
def profile (parse : n.Name → Option (Z.setting n).Request) (width : ℕ) : (Z.setting n).Profile where
  parse := parse
  read _ _ i := if h : i < Fintype.card (Z.setting n).Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := width

end Sizes
end SeedEngine.Witness
