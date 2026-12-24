import SeedEngine.Witness.PackedSetting
import SeedEngine.Witness.ProgramPaired
import SeedEngine.Witness.ProgramBundled
/-! # A setting with slots, two moduli and bundles

Holders and slots number at most 256. Bits have points in the field of 256 elements, and eight bits share a slot of a bundle.
Residues modulo `q` and modulo 1021 have holder `j` at `j + 1` and slot `s` at `-s`, counted from 0. A bundle is named by a ring, a round and an index.
Among 25 holders with eight corrupt and nine slots, the keys for covers come from two groups of 12 and 13 holders. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness
open Finset Function Classical Module
open SeedEngine SeedEngine.Witness

section Base
variable (Z : Wide)
theorem room (m : both.Mod) : Z.N + Z.κ ≤ (both.modulus m).p := by
  have := Z.room
  cases m
  exacts [show _ ≤ 1021 by omega, show _ ≤ 8380417 by omega]
/-- Points and slots modulo each prime. -/
def spots (m : both.Mod) : Spots (Fin Z.N) (Fin Z.κ) (ZMod (both.modulus m).p) := primeSpots _ Z.N Z.κ (room Z m)
/-- The rings of messages: the field of bits, and the residues of each modulus. -/
@[reducible] def carrier : Option both.Mod → Carrier (Fin Z.N) (Fin Z.κ)
  | none => ⟨FieldE, Z.spotsE.points, Z.spotsE.slots⟩
  | some m => ⟨ZMod (both.modulus m).p, (spots Z m).points, (spots Z m).slots⟩

/-- The setting, with trees of `deep` layers, `top` levels, bundles for `rounds` rounds with `width` indices, and inputs `Name`. A design fills in
the names of places. -/
@[reducible] def base (deep top rounds width : ℕ) (Name : Type) : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin Z.κ
  base := 0
  S := Empty
  kind := nofun
  Mod := both.Mod
  modulus := both.modulus
  R := Empty
  K := Z.ringK
  F m := Z.check ((spots Z m).map (algebraMap _ (GaloisField (both.modulus m).p (both.degree m)))) (by
    rw [residues_galoisField]
    exact le_trans (by have := both.room m; omega) (Nat.le_self_pow (NeZero.ne _) _))
  more := Empty.elim
  E := FieldE
  ptsE := Z.spotsE.points
  slotE := Z.spotsE.slots.a
  isSlotE := Z.spotsE.slots.slot
  prE := Sizes.prE
  prE_one := Sizes.prE_one
  ptsQ m := (spots Z m).points
  slotQ m := (spots Z m).slots.a
  isSlotQ m := (spots Z m).slots.slot
  embE := intoK
  embQ m := algebraMap _ (GaloisField (both.modulus m).p (both.degree m))
  θ m t := basisP _ (both.degree m) (Fin.castLE (both.sums m) t)
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := deep
  top := top
  Place := Empty
  Claim := Empty
  Num := Empty
  Digit := Empty
  Tie _ := Empty
  sort := Empty.elim
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  lasSlot _ := Empty.elim
  Stream := Unit
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := Name
  Str := ℕ
  A := Fin (2 ^ 32)
  B := Unit
  Bundle := Option both.Mod × Fin rounds × Fin width
  carrier b := carrier Z b.1
  family := Z.family

variable (deep top rounds width : ℕ) (Name : Type)
instance : (base Z deep top rounds width Name).Chosen := ⟨Z.plus⟩
theorem base_ok : (base Z deep top rounds width Name).Ok :=
  ⟨Z.one, Z.within, Field.toIsField FieldK, inferInstanceAs (CharP FieldK 2), linkGenerator.choose_spec, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, basisP_free both, both.ok⟩
theorem base_paired : (base Z deep top rounds width Name).Paired 256 := by
  have odd (m : both.Mod) : residues ((base Z deep top rounds width Name).F m).Λ = (both.modulus m).p ^ both.degree m :=
    residues_galoisField _ _
  refine ⟨residues_galoisField 2 256, ⟨true, false, ⟨rfl, odd true⟩, ⟨.inl rfl, odd false⟩, fun m => ?_⟩, rfl, ?_, ?_⟩
  · cases m
    exacts [.inr rfl, .inl rfl]
  · exact (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun (α := Fin 256) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])

/-! ## Ways into bundles and back -/

/-- A basis of the field of bits. -/
def basisE : Basis (Fin 8) (ZMod 2) FieldE := finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (by decide))
def lane (c : ℕ) : Fin 8 := ⟨c % 8, Nat.mod_lt _ (by decide)⟩
/-- A bit travels on an element of the basis. -/
def wayBits : (t : Option both.Mod) → ℕ → (base Z deep top rounds width Name).bits.Pack (carrier Z t)
  | none, c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) (by
      rintro _ ⟨v, rfl⟩ h
      rw [show v = 0 from ((base Z deep top rounds width Name).bits.pr_up v).symm.trans h, map_zero, map_zero]) (basisE (lane c))
  | some _, _ => default
def backBits : (t : Option both.Mod) → ℕ → (carrier Z t).T →+ ZMod 2
  | none, c => (basisE.coord (lane c)).toAddMonoidHom
  | some _, _ => 0
theorem back_wayBits {c c' : ℕ} (h : c < 8) (h' : c' < 8) (v : ZMod 2) : backBits Z none c
    ((wayBits Z deep top rounds width Name none c').map ((base Z deep top rounds width Name).bits.up v)) = if c = c' then v else 0 := by
  have e : basisE (lane c') * ZMod.castHom (dvd_refl 2) FieldE v = v • basisE (lane c') := by
    rw [mul_comm, Algebra.smul_def]
    exact congrArg (· * _) (RingHom.congr_fun (RingHom.ext_zmod _ _) v)
  show basisE.coord (lane c) (basisE (lane c') * ZMod.castHom (dvd_refl 2) FieldE v) = _
  rw [e, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  simp only [lane, Fin.mk.injEq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h', eq_comm]
/-- A residue travels as it is. -/
def wayResidue : (m : both.Mod) → (t : Option both.Mod) → ((base Z deep top rounds width Name).residue m).Pack (carrier Z t)
  | true, some true | false, some false => ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
  | _, _ => default
def backResidue : (m : both.Mod) → (t : Option both.Mod) → (carrier Z t).T →+ ZMod (both.modulus m).p
  | true, some true | false, some false => .id _
  | _, _ => 0
/-- The bundle of a ring with a round and an index. -/
def bundleName (t : Option both.Mod) (r i : ℕ) : Option (Option both.Mod × Fin rounds × Fin width) :=
  if h : r < rounds ∧ i < width then some (t, ⟨r, h.1⟩, ⟨i, h.2⟩) else none
variable {rounds width}
theorem bundleName_some {t r i b} (h : bundleName rounds width t r i = some b) : b.1 = t ∧ b.2.1.val = r ∧ b.2.2.val = i := by
  unfold bundleName at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl⟩
theorem bundleName_ne {t r i} (hr : r < rounds) (hi : i < width) : bundleName rounds width t r i ≠ none :=
  (dif_pos ⟨hr, hi⟩).trans_ne nofun
end Base

/-! ## 25 holders, eight corrupt, nine slots -/

/-- A corrupt set within a set of eight. -/
structure Eight where (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (within : C ⊆ plus.1)
/-- The sets of ten holders with nine members in one of the two groups. -/
def covers : Finset (Finset (Fin 25)) := {B | #B = 10 ∧ ∃ O ⊆ B, #O = 9 ∧ (O ⊆ Iio 12 ∨ Disjoint O (Iio 12))}
@[reducible] def Eight.wide (κ : Eight) : Wide := ⟨25, 8, 9, by decide, by decide, κ.C, κ.plus, κ.within, covers⟩
theorem mem_covers (B : Finset (Fin 25)) : B ∈ covers ↔ #B = 10 ∧ ∃ O ⊆ B, #O = 9 ∧ (O ⊆ Iio 12 ∨ Disjoint O (Iio 12)) :=
  mem_filter.trans (and_iff_right (mem_univ _))
end ExactSeeds.SlotBatch.Witness
