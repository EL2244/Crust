import Refine.Flat.Statement.Object
import Refine.Aggregate.Proof.Frames
import Refine.Aggregate.Proof.ListsParts
/-! # An object with given signers and parts -/
noncomputable section
namespace Refine.Flat.Witness
open Aeneas Aeneas.Std Classical Common Finset Aggregate.Iop Aggregate.Reader Refine.Aggregate
open Refine.Aggregate.Lists (bytesOf_wordsOf)

theorem wordsOf_bytesOf (ws : List Word) : wordsOf (bytesOf ws) = ws := by
  obtain ⟨h1, h2⟩ := bytesOf_wordsOf ws.length (bytesOf ws) (by simp)
  exact bytesOf_inj h2 h1
theorem wordsOf_append {a b : Bytes} {k l : ℕ} (ha : a.length = 8 * k) (hb : b.length = 8 * l) :
    wordsOf (a ++ b) = wordsOf a ++ wordsOf b := by
  rw [← wordsOf_bytesOf (wordsOf a ++ wordsOf b), bytesOf, List.flatMap_append, ← bytesOf, ← bytesOf, (bytesOf_wordsOf k a ha).1, (bytesOf_wordsOf l b hb).1]

/-- The words of the bitmap of s. -/
def bitmap (nk : ℕ) (s : Finset ℕ) : List Word :=
  (List.range (mapWords nk)).map fun a => (BitVec.ofBoolListLE (List.ofFn fun b : Fin 64 => decide (64 * a + b.val ∈ s))).toFin.cast (by simp)
theorem bitmap_length (nk s) : (bitmap nk s).length = mapWords nk := by simp [bitmap]
/-- The bitmap of s, the bytes c, and the words w. -/
def objectOf (nk : ℕ) (s : Finset ℕ) (c : Bytes) (w : List Word) : Bytes := bytesOf (bitmap nk s) ++ (c ++ bytesOf w)

variable {nk k : ℕ} {s : Finset ℕ} {c : Bytes} {w : List Word} (hc : c.length = 8 * k)
include hc
theorem object_length : (objectOf nk s c w).length = 8 * (mapWords nk + k + w.length) := by
  simp [objectOf, bitmap_length, hc]; omega
theorem object_words : wordsOf (objectOf nk s c w) = bitmap nk s ++ (wordsOf c ++ w) := by
  rw [objectOf, wordsOf_append (k := mapWords nk) (l := k + w.length) (by simp [bitmap_length]) (by simp [hc]; omega),
    wordsOf_append hc (bytesOf_length w), wordsOf_bytesOf, wordsOf_bytesOf]
theorem isSet_object {i : ℕ} (hi : i < 64 * mapWords nk) : IsSet (objectOf nk s c w) i ↔ i ∈ s := by
  have h1 : i / 64 < mapWords nk := by omega
  rw [IsSet, object_words hc, List.getD_append _ _ _ _ (by rwa [bitmap_length]), bitmap,
    List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map, List.getElem_range]
  show (BitVec.ofBoolListLE _).getLsbD _ = true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ (by norm_num)), List.getElem_ofFn]
  simp [Nat.div_add_mod]
theorem laid_object (hs : s ⊆ range nk) : Laid nk (objectOf nk s c w) :=
  ⟨by rw [object_length hc]; omega, by rw [object_length hc]; omega,
    fun i h1 h2 h => absurd (mem_range.1 (hs ((isSet_object hc h2).1 h))) (by omega)⟩
theorem signers_object (hs : s ⊆ range nk) : signersOf nk (objectOf nk s c w) = s := by
  ext i
  have (h : i < nk) : i < 64 * mapWords nk := by unfold mapWords; omega
  simp only [signersOf, mem_filter, mem_range]
  exact ⟨fun h => (isSet_object hc (this h.1)).1 h.2,
    fun h => let l := mem_range.1 (hs h); ⟨l, (isSet_object hc (this l)).2 h⟩⟩
theorem body_object : bodyOf nk (objectOf nk s c w) = wordsOf c ++ w := by
  rw [bodyOf, object_words hc, List.drop_left' (bitmap_length ..)]
omit hc

theorem bytes_slice {b : Bytes} (h : b.length ≤ 2 ^ 31) : bytes (slice b).val = b := by
  rw [slice_val, List.take_of_length_le h, bytes, List.map_map]
  exact List.map_id'' (fun x => Fin.ext ((byte_mk _).trans (Nat.mod_eq_of_lt x.2))) b

end Refine.Flat.Witness
