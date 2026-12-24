import SeedEngine.Witness.ProgramFrame
import SeedEngine.Witness.Packs
import SeedEngine.Statement.Figures

/-! # A setting with slots at the sizes in use

Holders and slots number at most 256. Bits have points in the field of 256 elements, values modulo 16 in the Galois ring of degree
8, and residues modulo `q`. The check rings have `2²⁵⁶`, `2²⁵⁶` and `q¹¹` residues. Eight bits, eight values modulo 16 or one
residue share a slot of a bundle. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting

/-- The number of holders, the cap `f` on corrupt holders, the number of slots, the corrupt set, the set `C⁺` of `f` holders and the sets with a key for covers. -/
structure Wide where
  N : ℕ
  f : ℕ
  κ : ℕ
  one : 1 ≤ f
  [pos : NeZero κ]
  room : N + κ ≤ 256
  corrupt : Finset (Fin N)
  plus : Sets (Fin N) f
  within : corrupt ⊆ plus.1
  family : Finset (Finset (Fin N))

attribute [instance] Wide.pos

/-- The three kinds of values. -/
inductive Row3
  | bit
  | word
  | res

instance : Fintype Row3 := Fintype.ofEquiv _ (proxy_equiv% Row3)

/-- The number of values that share a slot. -/
@[reducible] def Row3.lanes : Row3 → ℕ
  | .res => 1
  | _ => 8

namespace Wide
variable (Z : Wide)

/-- Points and slots in the field of 256 elements. -/
def spotsE : Spots (Fin Z.N) (Fin Z.κ) FieldE :=
  (exists_spots FieldE (by rw [GaloisField.card 2 8 (by norm_num)]; simpa using Z.room) (0 : Fin Z.κ)).choose
/-- Their lifts. -/
def spotsR : Spots (Fin Z.N) (Fin Z.κ) small.R := Z.spotsE.lift small
/-- Points and slots modulo `q`. -/
def spotsQ : Spots (Fin Z.N) (Fin Z.κ) (ZMod q) := primeSpots q Z.N Z.κ (Z.room.trans (by norm_num))

/-- A check ring from points, slots and fifteen nodes. -/
@[reducible] def check {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (s : Spots (Fin Z.N) (Fin Z.κ) Λ) (h : 15 ≤ residues Λ) :
    CheckRing (Fin Z.N) (Fin Z.κ) :=
  ⟨Λ, s.points, s.slots.a, s.slots.slot, (exists_nodes Λ h).choose, (exists_nodes Λ h).choose_spec.1⟩

@[reducible] def ringK := Z.check (Z.spotsE.map intoK) (by rw [residues_galoisField]; norm_num)
@[reducible] def ringF := Z.check (Z.spotsQ.map (algebraMap _ FieldF)) (by rw [residues_galoisField]; norm_num)
@[reducible] def ringR := Z.check (Z.spotsR.map intoLarge) (by rw [large.residues_eq]; norm_num)

/-- The kinds. -/
def kind : Row3 → Kind (Fin Z.N) (Fin Z.κ)
  | .bit => bits Z.spotsE
  | .word => words small le_rfl Z.spotsR
  | .res => whole Z.spotsQ

/-- The rings of messages. -/
def carrier : Row3 → Carrier (Fin Z.N) (Fin Z.κ)
  | .bit => ⟨FieldE, Z.spotsE.points, Z.spotsE.slots⟩
  | .word => ⟨Reduced small 4, (Z.spotsR.map (Ideal.Quotient.mk _)).points, (Z.spotsR.map (Ideal.Quotient.mk _)).slots⟩
  | .res => ⟨ZMod q, Z.spotsQ.points, Z.spotsQ.slots⟩

theorem exists_ways (s : Row3) : ∃ (a : Fin s.lanes → (Z.kind s).Pack (Z.carrier s)) (back : Fin s.lanes → (Z.carrier s).T → (Z.kind s).V),
    ∀ (τ : Fin s.lanes → (Z.kind s).V) b, back b (∑ c, (a c).map ((Z.kind s).up (τ c))) = τ b := by
  cases s
  exacts [bits_pack Z.spotsE, words_pack small le_rfl Z.spotsR, ⟨fun _ => ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩,
    fun _ y => y, fun τ b => (Fintype.sum_unique _).trans (congrArg τ (Subsingleton.elim _ _))⟩]

/-- The way of each lane into its bundle. -/
def way (s : Row3) : Fin s.lanes → (Z.kind s).Pack (Z.carrier s) := (Z.exists_ways s).choose
/-- The way back. -/
def back (s : Row3) : Fin s.lanes → (Z.carrier s).T → (Z.kind s).V := (Z.exists_ways s).choose_spec.choose

theorem back_way (s : Row3) (τ : Fin s.lanes → (Z.kind s).V) (b) : Z.back s b (∑ c, (Z.way s c).map ((Z.kind s).up (τ c))) = τ b :=
  (Z.exists_ways s).choose_spec.choose_spec τ b

theorem exact (s : Row3) : (Z.kind s).Exact := by
  cases s with
  | bit =>
    rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((bits Z.spotsE).pr_up v).symm.trans h]
    exact map_zero _
  | word =>
    intro (w : small.R) hw h
    have : (2 : small.R) ^ (4 - 4) * w = 0 := (words_zero small le_rfl Z.spotsR w hw).2 h
    rwa [Nat.sub_self, pow_zero, one_mul] at this
  | res => exact fun _ _ h => h

/-- A kind, a slot and a lane. -/
abbrev Cell := (s : Row3) × Fin Z.κ × Fin s.lanes
/-- Each cell has a place in each of two rounds. -/
abbrev Place := Z.Cell × Bool
/-- Pieces of three drawn values for each cell. -/
abbrev Src := (x : Z.Cell) → Fin 3 → (Z.kind x.1).V

instance : Nonempty (Z.Src × ((x : Z.Cell) → (Z.kind x.1).V)) := ⟨0⟩

/-- The setting. A stream holds the sources and a piece of a mask for each cell. A bundle is named by a kind and a round. -/
@[reducible] def setting : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin Z.κ
  base := 0
  S := Row3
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
  prE := Sizes.prE
  prE_one := Sizes.prE_one
  ptsQ _ := Z.spotsQ.points
  slotQ _ := Z.spotsQ.slots.a
  isSlotQ _ := Z.spotsQ.slots.slot
  embE := intoK
  embQ _ := algebraMap (ZMod q) FieldF
  θ _ t := basisF (t.castLE (by norm_num))
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := 0
  top := 5
  Place := Z.Place
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort p := p.1.1
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out s := Fin Z.κ × Fin s.lanes
  lasSlot _ := Empty.elim
  Stream := Z.Src × ((x : Z.Cell) → (Z.kind x.1).V)
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Z.Src × ((p : Z.Place) → (Z.kind p.1.1).V)
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := Fin Z.N → Digest
  Str := ℕ
  A := Option Z.Place
  B := Unit
  Bundle := Row3 × Bool
  carrier b := Z.carrier b.1
  family := Z.family

instance : Z.setting.Chosen := ⟨Z.plus⟩

theorem setting_ok : Z.setting.Ok where
  one := Z.one
  within := Z.within
  field := Field.toIsField FieldK
  char := inferInstanceAs (CharP FieldK 2)
  order := linkGenerator.choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits 9
  free _ d h := by
    have li := basisF.linearIndependent.comp (Fin.castLE (by norm_num : 9 ≤ 11)) (Fin.castLE_injective _)
    refine funext (Fintype.linearIndependent_iff.1 li d (Eq.trans (sum_congr rfl fun t _ => ?_) h))
    rw [Algebra.smul_def, mul_comm]
    rfl

theorem sized : Z.setting.Sized 256 := by
  refine ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, residues_galoisField q 11⟩, fun _ => rfl⟩, rfl, ?_, ?_⟩ <;>
    refine Nat.card_eq_fintype_card.symm.trans ?_
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem rings (S) : Z.setting.Rings 256 S := ⟨.inl rfl, fun _ _ => ⟨large.residues_eq, fun _ _ => rfl⟩⟩

/-- An embedding of a kind into a check ring, with the factor 1. -/
def embed (s : Row3) (c : CheckRing (Fin Z.N) (Fin Z.κ)) (φ : (Z.kind s).P →+* c.Λ) (inj : Injective φ)
    (point : ∀ j, φ ((Z.kind s).pts.x j) = c.pts.x j) (slot : ∀ t, φ ((Z.kind s).slot t) = c.slot t) : (Z.kind s).Into c :=
  ⟨φ, point, slot, 1, fun w hw => by
    rw [one_mul, map_eq_zero_iff φ inj]
    exact ⟨fun e => by rw [e, map_zero], Z.exact s w hw⟩⟩

/-- Each kind is checked in one ring. -/
def ways : (s : Row3) → (c : Z.setting.Rg) → Option ((Z.kind s).Into (Z.setting.ring c))
  | .bit, .two => some (Z.embed .bit Z.ringK intoK intoK.injective (fun _ => rfl) fun _ => rfl)
  | .word, .more _ => some (Z.embed .word Z.ringR intoLarge intoLarge_injective (fun _ => rfl) fun _ => rfl)
  | .res, .odd _ => some (Z.embed .res Z.ringF (algebraMap (ZMod q) FieldF) (algebraMap (ZMod q) FieldF).injective (fun _ => rfl) fun _ => rfl)
  | _, _ => none

end Wide
end SeedEngine.Witness
