import Refine.Gyre.Statement.Hash
/-! # What lets cSHAKE256 stand for the game's table

The games take one random function for each label, and four of them give uniform values of the field. That stands for cSHAKE256 only if no two uses share a
customization string, if none is empty, which would give SHAKE256, the hash of FIPS 204, and if the sampler favours no value. -/
namespace Refine.Gyre.Witness
open _root_.Gyre Finset
open Party (Label text)

/-- The strings of the 23 labels and of link seeds are pairwise different bytes, and none is empty. -/
theorem labels : (fun l => text (Hash.label l)).Injective ∧ (∀ l, text (Hash.label l) ≠ text "gyre/link-seed") ∧
    (∀ l, text (Hash.label l) ≠ []) ∧ text "gyre/link-seed" ≠ [] := by
  refine ⟨fun a b => ?_, fun l => ?_, fun l => ?_, by decide +kernel⟩
  · revert a b; decide +kernel
  · revert l; decide +kernel
  · revert l; decide +kernel
/-- Three bytes at the head of a stream. -/
def head (b : Fin 256 × Fin 256 × Fin 256) : ℕ → Fin 256 | 0 => b.1 | 1 => b.2.1 | _ => b.2.2
/-- Triple `i` reads three bytes of its own, and each number below `q` comes from exactly two values of them. So on uniform bytes the triples are independent, and
each one that is kept is uniform in the field. -/
theorem even : (∀ f i, Hash.triple f i = Hash.triple (head (f (3 * i), f (3 * i + 1), f (3 * i + 2))) 0) ∧
    ∀ v < Common.q, #{b | Hash.triple (head b) 0 = v} = 2 := by
  refine ⟨fun _ _ => rfl, fun v h => ?_⟩
  have h : v < 8380417 := h
  refine card_eq_two.2 ⟨(⟨v % 256, by omega⟩, ⟨v / 256 % 256, by omega⟩, ⟨v / 65536, by omega⟩),
    (⟨v % 256, by omega⟩, ⟨v / 256 % 256, by omega⟩, ⟨v / 65536 + 128, by omega⟩), by simp [Prod.ext_iff, Fin.ext_iff], ?_⟩
  ext ⟨⟨a, _⟩, ⟨b, _⟩, ⟨c, _⟩⟩
  simp only [mem_filter, mem_univ, true_and, Hash.triple, head, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
  omega
end Refine.Gyre.Witness
