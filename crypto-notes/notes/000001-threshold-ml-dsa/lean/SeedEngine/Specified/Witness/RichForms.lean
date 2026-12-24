import SeedEngine.Specified.Witness.RichStreams
import SeedEngine.Specified.Witness.SizeForms

/-! # The second instance: labels by use, in both forms

The label of a seed under a name has three parts, for sources, masks and blinds. With Keccak `F` gives a key of pages at each part. With AES it
gives 64 bytes, and the first 32 are the key of a cipher in counter mode. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common Setting SeedEngine.Witness
open Keyed (Parts Counter expanded)
open GyreHelped.Links (Key)
open Size (unif_any Block Blocks blockCount counters half half_even)

variable {Z : Terms} (L : Long Z) (U : Type)

/-- The number of parts of a label. -/
@[reducible] def Long.uses : L.streaming.short.Label → ℕ
  | .inl (.seed ..) => 3
  | _ => 1
/-- The answer at a part, where `U` stands for one long stream. -/
@[reducible] def Long.Part : L.streaming.short.Label → Type
  | .inl (.seed ..) | .inr (_, true) => U
  | l => L.streaming.short.Ans l

theorem Long.uses_le (l) : L.uses l ≤ 3 := by
  rcases l with (_ | _ | _ | _ | _) | _ <;> simp

variable [Fintype U] [Nonempty U]

instance Long.partFin : (l : L.streaming.short.Label) → Fintype (L.Part U l)
  | .inl (.seed ..) | .inr (_, true) => ‹Fintype U›
  | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr (_, false) => Keying.fin _ _
instance Long.partSome : (l : L.streaming.short.Label) → Nonempty (L.Part U l)
  | .inl (.seed ..) | .inr (_, true) => ‹Nonempty U›
  | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr (_, false) => Keying.some _ _

/-- The parts of all labels under all names of set-ups. -/
@[reducible] def Long.split (e : ∀ n, (Fin n → U) ≃ (Fin (L.reach n).keys → Digest) × L.Plain n) (P : Setup.Setting) :
    Parts (P.Dg × L.streaming.short.Label) fun z => L.streaming.short.Ans z.2 where
  B := (P.Dg × L.streaming.short.Label) × Fin 3
  Z b := L.Part U b.1.2
  count z := L.uses z.2
  part z i := (z, i.castLE (L.uses_le _))
  apart := by
    rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain ⟨rfl, k⟩ := Prod.mk.inj h
    exact congrArg _ (Fin.castLE_injective _ k)
  join
    | (_, .inl (.seed ..)) => e 3
    | (_, .inr (_, true)) => e 1
    | (_, .inl (.join ..)) | (_, .inl (.pad ..)) | (_, .inl (.verdict ..)) | (_, .inl (.cover ..)) | (_, .inr (_, false)) =>
      Equiv.funUnique (Fin 1) _

variable (Z) (P : Setup.Setting)

/-- The parts with Keccak: a long stream has a key of 64 bytes. -/
abbrev keccakParts := (paged Z).split Digest (fun _ => (Equiv.prodUnique _ _).symm) P

/-- **The form with Keccak,** for any function on parts. -/
def keccakForm (F₀ : Key → (b : (keccakParts Z P).B) → (keccakParts Z P).Z b) : Form (keccak Z) P where
  π := keccakParts Z P
  Y₀ := (keccakParts Z P).Z
  F₀ := F₀
  gen _ := id
  long _ := False
  Blk := Unit
  κ := Unit
  enc _ := 1
  counter := ⟨fun l => l.2.elim, fun l => l.2.elim, fun l => l.2.elim⟩
  parts := 3
  blocks := 0
  seeds _ _ := False.elim
  count _ := Long.uses_le ..
  len l := l.2.elim
  plain _ _ := PMF.map_id _
  cipher l := l.2.elim

/-- The parts with AES. -/
abbrev aesParts := (blocked Z).split Blocks (fun _ => (Equiv.uniqueProd _ _).symm) P

/-- The labels of long streams under seeds. -/
def Ciphered : (aes Z).short.Label → Prop
  | .inl (.seed ..) | .inr (.inl _, true) => True
  | _ => False
/-- What `F` gives at a part: 64 bytes for such a stream. -/
@[reducible] def Given : (aes Z).short.Label → Type
  | .inl (.seed ..) | .inr (.inl _, true) => Digest
  | l => (blocked Z).Part Blocks l

instance givenFin : (l : (aes Z).short.Label) → Fintype (Given Z l)
  | .inl (.seed ..) | .inr (.inl _, true) => (inferInstance : Fintype Digest)
  | .inl (.join a b c) => (blocked Z).partFin Blocks (.inl (.join a b c))
  | .inl (.pad a b c) => (blocked Z).partFin Blocks (.inl (.pad a b c))
  | .inl (.verdict a b c) => (blocked Z).partFin Blocks (.inl (.verdict a b c))
  | .inl (.cover a b c) => (blocked Z).partFin Blocks (.inl (.cover a b c))
  | .inr (.inl a, false) => (blocked Z).partFin Blocks (.inr (.inl a, false))
  | .inr (.inr a, b) => (blocked Z).partFin Blocks (.inr (.inr a, b))
instance givenSome : (l : (aes Z).short.Label) → Nonempty (Given Z l)
  | .inl (.seed ..) | .inr (.inl _, true) => (inferInstance : Nonempty Digest)
  | .inl (.join a b c) => (blocked Z).partSome Blocks (.inl (.join a b c))
  | .inl (.pad a b c) => (blocked Z).partSome Blocks (.inl (.pad a b c))
  | .inl (.verdict a b c) => (blocked Z).partSome Blocks (.inl (.verdict a b c))
  | .inl (.cover a b c) => (blocked Z).partSome Blocks (.inl (.cover a b c))
  | .inr (.inl a, false) => (blocked Z).partSome Blocks (.inr (.inl a, false))
  | .inr (.inr a, b) => (blocked Z).partSome Blocks (.inr (.inr a, b))

variable (enc : Key → Equiv.Perm Block)

/-- Counter mode at these labels, and the identity at all others. -/
def stretch : (l : (aes Z).short.Label) → Given Z l → (blocked Z).Part Blocks l
  | .inl (.seed ..) | .inr (.inl _, true) => fun d i => enc (half d) (counters i)
  | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr (.inl _, false) | .inr (.inr _, _) => id
/-- Their streams are lists of blocks. -/
def blocksAt : (l : (aes Z).short.Label) → Ciphered Z l → Blocks ≃ (blocked Z).Part Blocks l
  | .inl (.seed ..), _ | .inr (.inl _, true), _ => .refl _
  | .inl (.join ..), h | .inl (.pad ..), h | .inl (.verdict ..), h | .inl (.cover ..), h | .inr (.inl _, false), h | .inr (.inr _, _), h => h.elim

/-- **The form with AES,** for any cipher on blocks of 16 bytes with keys of 32 bytes, and any function on parts. -/
def aesForm (F₀ : Key → (b : (aesParts Z P).B) → Given Z b.1.2) : Form (aes Z) P where
  π := aesParts Z P
  Y₀ b := Given Z b.1.2
  F₀ := F₀
  gen b := stretch Z enc b.1.2
  long b := Ciphered Z b.1.2
  Blk := Block
  κ := Key
  enc := enc
  counter := ⟨fun _ => blockCount, fun _ => counters, fun l => blocksAt Z _ l.2⟩
  parts := 3
  blocks := blockCount
  seeds := by
    rintro ⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩ i h <;> first | exact ⟨_, rfl⟩ | exact False.elim h
  count _ := Long.uses_le ..
  len _ := le_rfl
  plain := by
    rintro ⟨⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩, i⟩ h <;> first | exact absurd trivial h | exact (PMF.map_id _).trans unif_any
  cipher := by
    have k : (unif Digest).map (fun d i => enc (half d) (counters i)) = (unif Key).map fun k i => enc k (counters i) := by
      rw [← half_even, PMF.map_comp]; rfl
    rintro ⟨⟨⟨n, (_ | _ | _ | _ | _) | ⟨_ | _, _ | _⟩⟩, i⟩, h⟩ <;> first | exact False.elim h | exact k

end SeedEngine.Specified.Witness.Rich
