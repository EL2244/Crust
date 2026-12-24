import SpongeEnd.TiedDef
import Sponge.FiveKeccak
import SpongeJoin.LawA
import SpongeProg.Near
import Sponge.FullMarksA
/-! The ties hold. -/
namespace Threshold.Moulin.Perm
open Sponge
theorem hashes : Hashes := ⟨sponge_keccak, fun π _ _ j h => Lang.Marks.five_short π h j⟩
theorem kem_back : KemBack := fun O seed m h => by
  have a := Kem.Ora.length_secret (O := O) seed; have b := Kem.Ora.length_ek (O := O) seed
  have c := Kem.Ora.length_H (O := O) (Kem.Ora.keyGen O seed).1
  have e1 : ((Kem.Ora.keyGen O seed).2.drop 1536).take 1568 = (Kem.Ora.keyGen O seed).1 := by
    rw [Kem.Ora.dk_eq]; simp only [List.append_assoc]; rw [List.drop_left' a, List.take_left' b]
  have e2 : ((Kem.Ora.keyGen O seed).2.drop 3104).take 32 = Kem.Ora.H O (Kem.Ora.keyGen O seed).1 := by
    rw [Kem.Ora.dk_eq, List.append_assoc, List.drop_left' (by rw [List.length_append, a, b]), List.take_left' c]
  rw [Kem.Ora.encaps_eq] at h ⊢
  rw [Kem.Ora.decaps_parts]
  simp only [h, e1, e2, if_true]
attribute [local irreducible] KemO.keyGen KemO.encaps KemO.decaps Kem.Ora.keyGen Kem.Ora.encaps Kem.Ora.decaps Kem.keyGen Kem.encaps Kem.decaps Gives
theorem tied : KemTied := fun seed ek m dk c => ⟨(Kem.Ora.keyGen_gives _ seed).unique (Five.keyGen_keccak seed),
  fun h => (Kem.Ora.encaps_gives _ ek m).unique (Five.encaps_keccak h m), (Kem.Ora.decaps_gives _ dk c).unique (Five.decaps_keccak dk c)⟩
theorem named_in {p : XQ} (h : Ora.JPt p ∨ Ora.TPt p) : p ∈ points := h.elim Ora.JPt.mem Ora.TPt.mem
theorem kem_inside : KemInside := fun _ _ h _ _ _ _ _ =>
  have k := fun p (m : Ora.JPt p ∨ Ora.TPt p) => h p (named_in m)
  ⟨Ora.keyGen_near k, Ora.encaps_near k, Ora.decaps_near k⟩
end Threshold.Moulin.Perm
