import SeedEngine.Specified.Witness.SizeSetting
import SeedEngine.Witness.PackedSetting
import SeedEngine.Witness.ProgramBundled

/-! # A second instance at the sizes of the specification: the setting and the program

Up to 31 holders work on one slot with a check by folds, or on two or more slots with no folds and with keys for covers. In each slot holders 0 and 1 input a
residue modulo `q`. A kept place takes their product, and an open place shows this product times a drawn value plus another. On two or more slots kept and
open places travel in bundles under covers. Holder 0 also inputs two bits and claims that their product is zero. After the round of the weights holder 1 gets a
private reply in the field of `q¹¹` elements: its key times the sum of the first product and a lasting wire, less a mask. The products, this mask and the key
are outputs. Each holder deals a number of ten drawn bits, whose sum is tied to a sum place modulo `q`. Holder 0 inputs the bits of a residue modulo 1021 that it knows
and ties them to this residue. A further sum place adds entries that the holders form from their drawn bits. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Setting SeedEngine.Witness SeedEngine.Proof.Plain
open SeedEngine.Witness.Short (pair)
open Size (Page)

/-- Holders, slots, the corrupt set, the set `C⁺` and the anchors. Each anchor with one more holder has a key for covers. With folds there is one slot and
no anchor. With no folds there are two or more slots and more than `3f` holders, and each set of all but `f` holders holds an anchor. -/
structure Terms where
  (N f κ : ℕ)
  one : 1 ≤ f
  [pos : NeZero κ]
  spare : 2 * f + κ ≤ N
  cap : κ ≤ f + 1
  few : N ≤ 31
  corrupt : Finset (Fin N)
  plus : Sets (Fin N) f
  within : corrupt ⊆ plus.1
  anchors : Finset (Finset (Fin N))
  size : ∀ O ∈ anchors, #O = κ
  small : #anchors ≤ 2 ^ 10
  fold : Bool
  folded : fold = true → κ = 1 ∧ anchors = ∅
  flat : fold = false → 2 ≤ κ ∧ 3 * f < N ∧ ∀ A : Finset (Fin N), N ≤ #A + f → ∃ O ∈ anchors, O ⊆ A

attribute [instance] Terms.pos

/-- The kinds of values: bits, residues modulo `q`, and whole values of their field. -/
inductive Row
  | bit
  | res
  | whole

instance : Fintype Row := Fintype.ofEquiv _ (proxy_equiv% Row)

/-- The places: the sum for the tie modulo `q`, the sum of entries, the bits for the tie modulo 1021, the two bits of the claim, inputs of residues, kept and open
products, and the private reply. -/
inductive Place (κ : ℕ)
  | sum
  | entered
  | digit (i : Fin 10)
  | flag (b : Bool)
  | input (b : Bool) (s : Fin κ)
  | kept (s : Fin κ)
  | opened (s : Fin κ)
  | tag

instance (κ : ℕ) : Fintype (Place κ) := Fintype.ofEquiv _ (proxy_equiv% Place κ)

/-- The kind of a place. -/
@[reducible] def Place.sort {κ : ℕ} : Place κ → Row
  | .digit _ | .flag _ => .bit
  | .tag => .whole
  | _ => .res

/-- The residues modulo `q` at `true`, and modulo 1021 at `false`. -/
abbrev Res (m : Bool) := ZMod (pair.modulus m).p

instance (m : Bool) : Fact (pair.modulus m).p.Prime := ⟨(pair.ok m).prime⟩
instance (m : Bool) : NeZero (pair.degree m) := pair.pos m

/-- The check field of a modulus. -/
abbrev Over (m : Bool) := GaloisField (pair.modulus m).p (pair.degree m)

variable (Z : Terms)

/-- The same numbers, with the sets for covers. -/
@[reducible] def Terms.wide : Wide where
  N := Z.N
  f := Z.f
  κ := Z.κ
  one := Z.one
  room := by have := Z.few; have := Z.spare; omega
  corrupt := Z.corrupt
  plus := Z.plus
  within := Z.within
  family := {B | ∃ O ∈ Z.anchors, ∃ j ∉ O, B = insert j O}

/-- Points and slots modulo each prime. -/
def spots (m : Bool) : Spots (Fin Z.N) (Fin Z.κ) (Res m) := primeSpots _ Z.N Z.κ (by
  have := Z.few; have := Z.spare
  cases m
  exacts [show _ ≤ 1021 by omega, show _ ≤ 8380417 by omega])

/-- The residues of a modulus. -/
@[reducible] def res (m : Bool) : Kind (Fin Z.N) (Fin Z.κ) where
  V := Res m
  P := Res m
  pts := (spots Z m).points
  slot := (spots Z m).slots.a
  isSlot := (spots Z m).slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- The elements of its check field. -/
@[reducible] def whole (m : Bool) : Kind (Fin Z.N) (Fin Z.κ) where
  V := Over m
  P := Over m
  pts := ((spots Z m).map (algebraMap _ (Over m))).points
  slot := ((spots Z m).map (algebraMap _ (Over m))).slots.a
  isSlot := ((spots Z m).map (algebraMap _ (Over m))).slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- Bits. -/
@[reducible] def bit : Kind (Fin Z.N) (Fin Z.κ) where
  V := ZMod 2
  P := FieldE
  pts := Z.wide.spotsE.points
  slot := Z.wide.spotsE.slots.a
  isSlot := Z.wide.spotsE.slots.slot
  W := (ZMod.castHom (dvd_refl 2) FieldE).range
  pr := Sizes.prE
  up := ZMod.castHom (dvd_refl 2) FieldE
  up_mem v := ⟨v, rfl⟩
  pr_up v := by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl
    exacts [by simp, by simpa using Sizes.prE_one]

/-- The kinds. -/
@[reducible] def kind : Row → Kind (Fin Z.N) (Fin Z.κ)
  | .bit => bit Z
  | .res => res Z true
  | .whole => whole Z true

/-- The sources in a stream: ten bits for each holder, two residues for each slot, the residue modulo 1021, and the key. -/
abbrev Src := (Fin Z.N → Fin 10 → ZMod 2) × (Fin Z.κ × Bool → Res true) × Res false × Over true
/-- The masks: in each slot one for the product and one for each input, those of twelve bits, and one for the private reply. -/
abbrev Masks := (Option Bool × Fin Z.κ → Res true) × (Fin 10 ⊕ Bool → ZMod 2) × Over true
/-- Private values: a residue for each slot, and two bits. -/
abbrev Priv := (Fin Z.κ → Res true) × (Bool → ZMod 2)

/-- The setting. A request is named by its salts. -/
@[reducible] def G : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin Z.κ
  base := 0
  S := Row
  kind := kind Z
  Mod := pair.Mod
  modulus := pair.modulus
  R := Empty
  K := Z.wide.ringK
  F m := Z.wide.check ((spots Z m).map (algebraMap _ (GaloisField (pair.modulus m).p (pair.degree m)))) (by
    rw [residues_galoisField]
    exact le_trans (by have := pair.room m; omega) (Nat.le_self_pow (NeZero.ne _) _))
  more := Empty.elim
  E := FieldE
  ptsE := Z.wide.spotsE.points
  slotE := Z.wide.spotsE.slots.a
  isSlotE := Z.wide.spotsE.slots.slot
  prE := Sizes.prE
  prE_one := Sizes.prE_one
  ptsQ m := (spots Z m).points
  slotQ m := (spots Z m).slots.a
  isSlotQ m := (spots Z m).slots.slot
  embE := intoK
  embQ m := algebraMap _ (GaloisField (pair.modulus m).p (pair.degree m))
  θ m t := basisP _ (pair.degree m) (Fin.castLE (pair.sums m) t)
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := 11
  top := 6
  Place := Place Z.κ
  Claim := Unit
  Num := Bool
  Digit := Fin 10
  Tie _ := Unit
  sort := Place.sort
  claimSort _ := .bit
  Car _ := Empty
  Las _ := Unit
  Out _ := Fin Z.κ ⊕ Bool
  lasSlot _ _ := 0
  Stream := Src Z × Masks Z
  Priv := Priv Z
  Entry := Res true
  Read := Fin 10 → ZMod 2
  Tag := Fin Z.κ ⊕ Bool
  Rest := Src Z × ((p : Place Z.κ) → (kind Z p.sort).V)
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := Fin Z.N → Digest
  Str := ℕ
  A := Place Z.κ ⊕ Unit ⊕ Bool ⊕ Fin Z.N × Fin (parts 11) ⊕ Fin Z.N
  B := Empty
  Bundle := Bool
  carrier _ := ⟨Res true, (spots Z true).points, (spots Z true).slots⟩
  family := Z.wide.family
  Tail := Fin 2 → Fin (2 ^ 13) → Page

instance : (G Z).Chosen := ⟨Z.plus⟩

instance : Fintype (G Z).Leaf := Fintype.ofEquiv _ (SeedEngine.Proof.Game.Errors.leafEquiv (G := G Z))

theorem Terms.slots_le : Z.κ ≤ 11 := by have := Z.few; have := Z.spare; have := Z.cap; omega
theorem Terms.many : 2 * Z.f + 1 ≤ Z.N := by have := Z.spare; have := NeZero.pos Z.κ; omega

theorem card_place : Fintype.card (Place Z.κ) = 15 + 4 * Z.κ := by
  rw [← Fintype.card_congr (proxy_equiv% Place Z.κ)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, Fintype.card_unit, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  omega

/-- The leaves fit a tree of eleven layers. -/
theorem leaves_fit : Nonempty ((G Z).Leaf ↪ List.Vector Bool 11) := by
  refine Embedding.nonempty_of_card_le ?_
  rw [← Fintype.card_congr (SeedEngine.Proof.Game.Errors.leafEquiv (G := G Z))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, card_vector,
    Fintype.card_bool, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
  exact (by decide : 2 * 10 + (∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).nbits +
    ∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).kbits) ≤ 2 ^ 11)

theorem ok : (G Z).Ok :=
  ⟨Z.one, Z.within, Field.toIsField FieldK, inferInstanceAs (CharP FieldK 2), linkGenerator.choose_spec, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, basisP_free pair, pair.ok⟩

theorem paired : (G Z).Paired 256 := by
  have odd (m : pair.Mod) : residues ((G Z).F m).Λ = (pair.modulus m).p ^ pair.degree m := residues_galoisField _ _
  refine ⟨residues_galoisField 2 256, ⟨true, false, ⟨rfl, odd true⟩, ⟨.inr rfl, odd false⟩, fun m => ?_⟩, rfl, ?_, ?_⟩
  · cases m
    exacts [.inr rfl, .inl rfl]
  · exact (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun (α := Fin 256) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])

/-! ## The program -/

/-- Holder 0 and holder 1. -/
def owner (b : Bool) : Fin Z.N := ⟨b.toNat, by have := Z.many; have := Z.one; have := b.toNat_le; omega⟩

/-- The piece of the mask of a place. -/
def mask : (p : Place Z.κ) → (G Z).Stream → (kind Z p.sort).V
  | .input b s, t => t.2.1 (some b, s)
  | .kept s, t => t.2.1 (none, s)
  | .digit i, t => t.2.2.1 (.inl i)
  | .flag b, t => t.2.2.1 (.inr b)
  | .tag, t => t.2.2.2
  | _, _ => 0

/-- Drawn bit `i` of holder `j`. -/
def digit (j : Fin Z.N) (i : Fin 10) : (G Z).Wire (bit Z) := .known 0 j fun t => ⟨(bit Z).up (t.1.1 j i), (bit Z).up_mem _⟩
/-- A drawn residue. -/
def drawn (s : Fin Z.κ) (b : Bool) : (G Z).Wire (res Z true) := .drawn s fun t => ⟨t.1.2.1 (s, b), trivial⟩
/-- The residue modulo 1021, which holder 0 knows. -/
def short : (G Z).Wire (res Z false) := .known 0 (owner Z false) fun t => ⟨t.1.2.2.1, trivial⟩
/-- The key, which holder 1 knows. -/
def key : (G Z).Wire (whole Z true) := .known 0 (owner Z true) fun t => ⟨t.1.2.2.2, trivial⟩
/-- An input of a residue, as mask plus reply. -/
def given (b : Bool) (s : Fin Z.κ) : (G Z).Wire (res Z true) := .held (G := G Z) (.input b s) s (some (owner Z b)) (mask Z (.input b s))
/-- An input bit of the residue modulo 1021. -/
def spelt (i : Fin 10) : (G Z).Wire (bit Z) := .held (G := G Z) (.digit i) 0 (some (owner Z false)) (mask Z (.digit i))
/-- A bit of the claim. -/
def flag (b : Bool) : (G Z).Wire (bit Z) := .held (G := G Z) (.flag b) 0 (some (owner Z false)) (mask Z (.flag b))
/-- A kept product, as mask plus reply. -/
def product (s : Fin Z.κ) : (G Z).Wire (res Z true) := .held (G := G Z) (.kept s) s none (mask Z (.kept s))
/-- A residue as a whole value. -/
def lift (m : Bool) : (res Z m).Map (whole Z m) := mapOfHom (algebraMap (Res m) (Over m)) (fun _ => rfl) (fun _ => rfl) fun _ _ => trivial
/-- The first product plus the lasting wire, as a whole value. -/
def tagged : (G Z).Wire (whole Z true) := ((product Z 0).add (Wire.last (G := G Z) .res ())).map fun _ => lift Z true
/-- The sides of the ties: the reply of the sum modulo `q`, and the residue modulo 1021. -/
def side : (m : Bool) → (G Z).Wire (res Z m)
  | true => .public' 0 fun e => ⟨e .sum, trivial⟩
  | false => short Z
/-- The bits of the two numbers. -/
def bits (j : Fin Z.N) : Bool → Fin 10 → (G Z).Wire (bit Z)
  | true => digit Z j
  | false => spelt Z

/-- The sum of the pieces in the streams `t` of the sets without `j`. -/
def pieces {V : Type} [AddCommMonoid V] (g : (G Z).Stream → V) (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : V :=
  ∑ U, if j ∈ U.1 then 0 else ((t U).map g).getD 0
/-- The drawn bits of `j`. -/
def bitsOf (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) (i : Fin 10) : ZMod 2 := pieces Z (·.1.1 j i) j t
/-- The number that ten bits form. -/
def worth (b : Fin 10 → ZMod 2) : ℕ := number (fun i : Fin 10 => 2 ^ i.val) fun i => b i ≠ 0

/-- The roles. -/
def role : (p : Place Z.κ) → (G Z).Role (kind Z p.sort)
  | .sum => .sum univ (fun j o _ _ => (worth (bitsOf Z j o.t) : Res true)) [] id true
  | .entered => .sum univ (fun _ _ _ y => y) [] id true
  | .digit i => .input (owner Z false) fun o _ => (((pieces Z (·.1.2.2.1) (owner Z false) o.t).val.testBit i).toNat : ZMod 2)
  | .flag b => .input (owner Z false) fun o _ => o.priv.2 b
  | .input b s => .input (owner Z b) fun o _ => o.priv.1 s
  | .kept s => .kept univ ⟨[(given Z false s, given Z true s)], []⟩
  | .opened s => .opened univ ⟨[(product Z s, drawn Z s false)], [drawn Z s true]⟩ .bare
  | .tag => .loose univ ⟨[(key Z, tagged Z)], []⟩ (some (owner Z true))

/-- The outputs: the products, the mask of the private reply and its key. Each has an address. -/
def out : (k : Row) → Fin Z.κ ⊕ Bool → Option ((G Z).Output (kind Z k))
  | .res, .inl s => some ⟨product Z s, some (.inl s), ∅⟩
  | .whole, .inr false => some ⟨.mask 0 none (mask Z .tag), some (.inr false), ∅⟩
  | .whole, .inr true => some ⟨key Z, some (.inr true), {owner Z true}⟩
  | _, _ => none

theorem bit_exact : (bit Z).Exact := by
  rintro _ ⟨v, rfl⟩ h
  rw [show v = 0 from ((bit Z).pr_up v).symm.trans h, map_zero]

/-- The way of residues into the field of their modulus. -/
def embed (m : Bool) : (res Z m).Into ((G Z).F m) :=
  ⟨(G Z).embQ m, fun _ => rfl, fun _ => rfl, 1, fun w _ => by
    rw [one_mul]; exact map_eq_zero_iff _ (algebraMap (Res m) (Over m)).injective⟩

/-- Bits are checked in `K`, and residues modulo `q` in their field. -/
def ways : (k : Row) → (c : (G Z).Rg) → Option ((kind Z k).Into ((G Z).ring c))
  | .bit, .two => some ⟨intoK, fun _ => rfl, fun _ => rfl, 1, fun w hw => by
      rw [one_mul, map_eq_zero_iff _ intoK.injective]
      exact ⟨fun e => by rw [e, map_zero], bit_exact Z w hw⟩⟩
  | .res, .odd true => some (embed Z true)
  | _, _ => none

/-- All holders run the sums modulo `q`, and holder 0 runs those modulo 1021 too. -/
def under (j : Fin Z.N) (m : Bool) : Prop := m = true ∨ j = owner Z false

/-- The leaves of a dealer. -/
def uses (j : Fin Z.N) : (G Z).Leaf → Prop
  | .num l _ => under Z j l
  | .nu t _ | .quot t _ => under Z j t.1

/-- One weight for each row. -/
def pairs : (G Z).Line → (G Z).A × Option (G Z).B
  | .place p => (.inl p, none)
  | .claim c => (.inr (.inl c), none)
  | .coin b => (.inr (.inr (.inl b)), none)
  | .layer j i => (.inr (.inr (.inr (.inl (j, i)))), none)
  | .leaves j => (.inr (.inr (.inr (.inr j))), none)

variable (cs : ℕ → (G Z).Coins × (G Z).Tail → (G Z).Coins) (ex : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion)

/-- The program before its places are packed, for a way to read coins and expansions. With folds, `K` and the field of `q` fold. -/
def core : (G Z).Program where
  preparers := univ
  targets := univ
  round | .kept _ => 2 | .opened _ => 3 | .tag => 6 | _ => 1
  role := role Z
  mask := mask Z
  maskSlot | .input _ s | .kept s | .opened s => s | _ => 0
  depth := 5
  tail := 1
  test _ _ := True
  allowed j x := j = owner Z false → x.2 false * x.2 true = 0
  claim _ := some (owner Z false, ⟨[(flag Z false, flag Z true)], []⟩)
  reads _ c := c.elim
  needs k _ := k = .res
  out := out Z
  early := bitsOf Z
  late := bitsOf Z
  dealers := univ
  numbers j := {l | under Z j l}
  weight _ _ i := 2 ^ i.val
  bit := bits Z
  factor _ l ι _ := if l = ι.1 then 1 else 0
  side ι := side Z ι.1
  tied := 1
  layers _ := 11
  leafAt j x := if h : ∃ l, uses Z j l ∧ ((leaves_fit Z).some l).toList = x then some h.choose else none
  order _ _ := 0
  wide := univ
  narrow := univ
  into := ways Z
  lines := univ.toList
  pair := pairs Z
  scale _ := 1
  blocks c := if Z.fold = true ∧ c ≠ .odd false then List.replicate 6 8 else []
  layout _ _ i := some i
  coins := cs
  expand := ex
  under := under Z

/-- The kept places form one bundle and the open places another. -/
def lanes : Place Z.κ → Option Bool
  | .kept _ => some false
  | .opened _ => some true
  | _ => none
/-- With folds no place is packed. -/
def bundle (p : Place Z.κ) : Option Bool := if Z.fold = true then none else lanes Z p

/-- A slot of a bundle holds one residue. -/
def pack : (p : Place Z.κ) → (b : Bool) → (kind Z p.sort).Pack ((G Z).carrier b)
  | .kept _, _ | .opened _, _ => ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
  | _, _ => default

/-- The program with its bundles. -/
def packed : (G Z).Program := bundled (core Z cs ex) (bundle Z) (pack Z)

/-- Each list of salts names a request, and all strings below the number of messages are replies. Verdict tests all three rings. -/
def rules : (G Z).Profile where
  parse x := some ⟨packed Z cs ex, x, fun _ c => c.elim⟩
  read _ _ i := if h : i < Fintype.card (G Z).Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := {c | c ≠ .odd false}
  width := Z.N

/-- The sources of a stream. -/
def layout : (G Z).Layout := ⟨Src Z, Prod.fst, .refl _⟩

/-- The gaps. Modulo `q` it is the numbers of the corrupt holders, plus the shown sum, less the reply. Modulo 1021 it is zero if holder 0 lies outside `C⁺`, and else the
number on its bits less its residue. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) : (G Z).PerTie
  | ⟨true, _⟩ => ∑ j ∈ Z.corrupt, (worth (bitsOf Z j t) : Res true) + shown .sum - e .sum
  | ⟨false, _⟩ => if owner Z false ∈ Z.plus.1 then
      (worth fun i => pieces Z (mask Z (.digit i)) (owner Z false) t + e (.digit i) : Res false) - pieces Z (·.1.2.2.1) (owner Z false) t else 0

/-- The matching. -/
def matching (P : (G Z).Program) : (G Z).Matching := P.natural (layout Z) (gap Z)

/-- An honest plan, for the private values `x` and a lasting wire with the value `v` and the points `y`. The entry of a holder is the number
that its drawn bits form. -/
def planOf (x : Fin Z.N → Priv Z) (v : Res true) (y : Fin Z.N → Res true) (known : (G Z).Table) (j₀ : Fin Z.N) : (G Z).Plan where
  prog := packed Z cs ex
  known := known
  lasting | .res, _ => some (v, y) | _, _ => none
  priv := x
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ b := (worth b : Res true)
  entry _ _ _ := 0
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := j₀
  back | .kept _, _, y | .opened _, _, y => y | _, _, _ => 0

/-- The two bits of holder 0 have the product zero, and the points of the lasting wire share its value with degree `f`. -/
def Sound (x : Fin Z.N → Priv Z) (v : Res true) (y : Fin Z.N → Res true) : Prop :=
  (x (owner Z false)).2 false * (x (owner Z false)).2 true = 0 ∧ (spots Z true).points.Shares ((spots Z true).slots.a 0) Set.univ Z.f y v

end SeedEngine.Specified.Witness.Rich
