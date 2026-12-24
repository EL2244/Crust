import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Witness.Met
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Aeneas.Std (Result)

def rec0 (R : Bytes) : Saved := ⟨List.replicate 64 0, R, 2, 0, 0, [], 0, List.replicate (64 * committeeSize R) 0⟩

def bad : Program three where
  σ _ := Bytes × Bool
  start _ _ _ roster _ _ := .ok (some (roster, false))
  call _ _ _ s := .ok (.word true, (s.1, true))
  disk g s := fun _ => if s.2 then some ((rec0 s.1).bytes g) else none

def j1 : Party three := ⟨1, by decide⟩
def j2 : Party three := ⟨2, by decide⟩
def hdr : Bytes := [three.threshold 0, (three.members 0).card, Up.most (three.params 0) + 65].map (.ofNat 256)
def corrupt : Bytes := List.replicate 1568 1
def committeeOf (pk : Party three → Bytes) : Bytes := hdr ++ (corrupt ++ (pk j1 ++ (pk j2 ++ List.replicate 96 0)))

theorem hdr_length : hdr.length = 3 := by simp [hdr]
theorem corrupt_length : corrupt.length = 1568 := List.length_replicate ..
theorem pk_length (d : Dig) : (kit.K.gen d).1.length = 1568 := by
  show (List.ofFn d ++ List.replicate 1504 (0 : Fin 256)).length = 1568
  rw [List.length_append, List.length_ofFn, List.length_replicate]
theorem corrupt_ne (d : Dig) : corrupt ≠ (kit.K.gen d).1 := fun h => by
  have := congrArg (·[64]?) h
  simp only [corrupt] at this
  change (List.replicate 1568 (1 : Fin 256))[64]? = (List.ofFn d ++ List.replicate 1504 (0 : Fin 256))[64]? at this
  rw [List.getElem?_replicate, List.getElem?_append_right (by rw [List.length_ofFn]), List.getElem?_replicate,
    List.length_ofFn] at this
  simp at this
theorem pk_inj {d e : Dig} (h : (kit.K.gen d).1 = (kit.K.gen e).1) : d = e := by
  change List.ofFn d ++ List.replicate 1504 (0 : Fin 256) = List.ofFn e ++ List.replicate 1504 0 at h
  exact List.ofFn_injective (List.append_inj h (by rw [List.length_ofFn, List.length_ofFn])).1

theorem fits_committee (g : Tables) (s : Party three → Dig) (hs : s j1 ≠ s j2) :
    World.Fits kit ({ pk := fun j => (kit.K.gen (s j)).1, seeds := s } : World bad g) 0 (committeeOf fun j => (kit.K.gen (s j)).1) := by
  set pk : Party three → Bytes := fun j => (kit.K.gen (s j)).1 with hpk
  have hc : (three.members 0).card = 3 := by rw [three_on, if_pos rfl, card_univ, Fintype.card_fin]; rfl
  have hp : ∀ j, (pk j).length = 1568 := fun j => pk_length (s j)
  have k0 : ((committeeOf pk).drop (3 + 1568 * 0)).take 1568 = corrupt := by
    rw [Nat.mul_zero, Nat.add_zero, committeeOf, List.drop_left' hdr_length, List.take_left' corrupt_length]
  have k1 : ((committeeOf pk).drop (3 + 1568 * 1)).take 1568 = pk j1 := by
    rw [committeeOf, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hdr_length, corrupt_length]),
      List.take_left' (hp j1)]
  have k2 : ((committeeOf pk).drop (3 + 1568 * 2)).take 1568 = pk j2 := by
    rw [committeeOf, ← List.append_assoc, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, List.length_append, hdr_length, corrupt_length, hp]),
      List.take_left' (hp j2)]
  refine ⟨?_, ?_, ?_, fun x hx => absurd hx List.not_mem_nil, ?_⟩
  · rw [committeeOf, List.take_left' hdr_length]; rfl
  · simp only [committeeOf, List.length_append, hdr_length, corrupt_length, hp, List.length_replicate, hc]
  · rw [hc, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [k0, k1, k2]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨corrupt_ne _, corrupt_ne _, List.not_mem_nil⟩
    · rw [List.mem_singleton]
      exact fun h => hs (pk_inj h)
  · rintro ⟨v, hv⟩ -
    have hv3 : v < 3 := hv
    interval_cases v
    · rw [if_pos (show (⟨0, hv⟩ : Party three) ∈ three.corrupt from mem_singleton.2 rfl)]
      intro i
      show ((committeeOf pk).drop (3 + 1568 * 0)).take 1568 ≠ pk i
      rw [k0]
      exact corrupt_ne _
    · rw [if_neg (show (⟨1, hv⟩ : Party three) ∉ three.corrupt from fun h => absurd (congrArg Fin.val (mem_singleton.1 h)) (by simp))]
      exact k1
    · rw [if_neg (show (⟨2, hv⟩ : Party three) ∉ three.corrupt from fun h => absurd (congrArg Fin.val (mem_singleton.1 h)) (by simp))]
      exact k2

end Refine.MoulinMajorityFull.Witness
