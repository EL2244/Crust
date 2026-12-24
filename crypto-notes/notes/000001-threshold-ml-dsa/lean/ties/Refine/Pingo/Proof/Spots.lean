import Refine.Pingo.Statement.Spots
import Refine.Pingo.Proof.Plays.Tape
import Refine.Pingo.Proof.Plays.Tapes
import Refine.Pingo.Proof.Plays.Chunks
import Refine.Pingo.Proof.Seeds.Bits
/-! # What a cell reads at its spot -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
variable {Γ : Family}
open _root_.Pingo.Relation (Leaf Later)

theorem onSpot (W : World Γ) (b c) (s t : String → Bytes → Flow) : OnSpot (bitsOf ((if onPair c then t else s) (W.spot b c).1.1 (W.spot b c).1.2))
    (W.spot b c).2.1 (W.spot b c).2.2 c (W.cell b s t c) := by
  have drawn (f : Flow) (a i : ℕ) (h : i = 8 * a) : drawF f a = (Masks.number (bitsOf f) i 255 : ℕ) := by rw [h, Sd.number_drawF]
  rcases c with ⟨pid, n, k, p, l⟩ | (⟨pid, n, i, e⟩ | ⟨pid, n, i, e⟩ | ⟨ct, k, i, e⟩) | (⟨ct, k, i, m⟩ | lst | ⟨vw, i⟩ | ⟨vw, i⟩ | ⟨vw, i⟩) | ⟨ct, p, i⟩ | vw <;>
    simp only [World.spot, World.cell, OnSpot, onPair, Bool.false_eq_true, ↓reduceIte, true_and]
  · exact ⟨by decide, fun j => by rw [World.from256, Pl.kappa_size e]; rfl⟩
  · exact ⟨(by decide +kernel : ∀ e : Leaf, Masks.width (e.size + 43) ≤ 256) e, fun j => by rw [World.from256, (Pl.leaf_size e).1]; rfl⟩
  · exact ⟨(by decide +kernel : ∀ e : Later, Masks.width (e.size + 43) ≤ 256) e, fun j => by rw [World.from256, (Pl.later_size e).1]; rfl⟩
  · rw [element, Pl.late_length]; exact drawn _ _ _ (by ring)
  · exact drawn _ 0 _ rfl
  · exact drawn _ _ _ (by ring)
  · exact drawn _ _ _ (by ring)
  · exact drawn _ _ _ (by ring)
  · rw [Pl.ofFn_read]; exact (Sd.num_bytes _ 32 0).symm
  · intro j
    have e := Sd.num_bytes (t "pingo/mask" (ofFn vw)) 10 (10 * j.val)
    have lt := Sd.num_lt (bitsOf (t "pingo/mask" (ofFn vw))) (8 * (10 * j.val)) (8 * 10)
    simp only [vector, Seeds.vector, Fin.val_ofNat, Nat.zero_add]
    rw [← e, Nat.mod_eq_of_lt lt, show 8 * (10 * j.val) = 80 * j.val by ring]
theorem readsAll : ReadsAll := fun _ W b c => ⟨onSpot W b c, fun r => ⟨fun h U => by
  obtain ⟨t, e⟩ := Pl.read_set (W := W) (b := b) (res := r) U c
  have := onSpot W b c (fun l x => W.K.ofSet l x U) t
  rw [h, if_neg Bool.false_ne_true] at this
  exact e ▸ this, fun h p => by
  obtain ⟨s, e⟩ := Pl.read_pair (W := W) (b := b) (res := r) p _ rfl c
  have := onSpot W b c s fun l x => W.K.ofPair l x p
  rw [h, if_pos rfl] at this
  exact e ▸ this⟩⟩

end Refine.Pingo
