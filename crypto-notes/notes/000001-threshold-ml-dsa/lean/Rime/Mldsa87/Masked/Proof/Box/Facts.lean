import Rime.Mldsa87.Masked.Model.Functions
import Rime.Proof.Functions
namespace Rime.Mldsa87.MaskedForm
open Finset Function
open Common (q Fq Vec)
theorem le_bits (t : ℕ) : 1023 * t < 2 ^ bits t := Nat.lt_size_self _
theorem lt_pow_bits {t : ℕ} (ht : 0 < t) : 1024 ≤ 2 ^ bits t := by have := le_bits t; omega
theorem wrap_val {t : ℕ} (ht : 0 < t) (h : High) (i) : (High.wrap (t := t) h i).val = (h i).val :=
  ZMod.val_natCast_of_lt ((h i).2.trans_le (lt_pow_bits ht))
theorem choose_admissible {hidden t C c m} (h : choose hidden t C c = some m) : admissible (c m) = true :=
  (List.mem_filter.1 (least_spec _ h).1).2
theorem nearest_nodup (off : Vec 8 ℤ) : (nearest off).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)
theorem length_nearest (off : Vec 8 ℤ) : (nearest off).length = 3 := by simp [nearest]
theorem flip_near {near : List (Fin (8 * 256))} (hn : near.Nodup) (off : Vec 8 ℤ) (m : Fin 8) (e : Fin 3)
    (he : e.val < near.length) :
    flip near off m near[e.val] = if m.val.testBit e then (if 0 ≤ off near[e.val] then 1 else -1) else 0 := by
  unfold flip
  congr 1
  refine propext ⟨fun ⟨e', h, h'⟩ => ?_, fun h => ⟨e, h, List.getElem?_eq_getElem he⟩⟩
  obtain ⟨he', h''⟩ := List.getElem?_eq_some_iff.1 h'
  rwa [← show e' = e from Fin.ext (hn.getElem_inj_iff.1 h'')]
theorem flips_injective (off : Vec 8 ℤ) (w : Vec 8 (ZMod 16)) :
    Injective fun (m : Fin 8) (p : Fin (8 * 256)) => w p + (flip (nearest off) off m p : ℤ) := by
  intro m m' h
  have bit : ∀ e : Fin 3, m.val.testBit e = m'.val.testBit e := fun e => by
    have he : e.val < (nearest off).length := by rw [length_nearest]; exact e.2
    have := add_left_cancel (congrFun h (nearest off)[e.val])
    rw [flip_near (nearest_nodup off) off m e he, flip_near (nearest_nodup off) off m' e he] at this
    revert this
    cases m.val.testBit e <;> cases m'.val.testBit e <;> split_ifs <;> simp_all <;> decide
  exact (by decide : ∀ m m' : Fin 8, (∀ e : Fin 3, m.val.testBit e = m'.val.testBit e) → m = m') m m' bit
theorem cells_injective (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) : Injective (cells A hidden W).w1 :=
  flips_injective _ _
end Rime.Mldsa87.MaskedForm
