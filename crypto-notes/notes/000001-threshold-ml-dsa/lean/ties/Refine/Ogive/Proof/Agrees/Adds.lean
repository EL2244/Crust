import Refine.Ogive.Statement.Agrees.Stage
import Refine.Ogive.Proof.Stage.Coded
/-! # The parts of Release add up -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)

theorem get_lt {v : List ℕ} (h : ∀ x ∈ v, x < P) (i : ℕ) : v[i]! < P := by
  by_cases c : i < v.length
  · rw [getElem!_pos v i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg v i c]; decide
theorem adds : Adds := by
  intro φ a l k lb h
  simp only [addHalves, if_true]
  have held (p) (hp : p < 3) : respond (((l p).attempts[(l p).stage.places[k]!]!).drawn[1]!).y
      (AllLive.shift ((l p).stage.picks[k]!).c (a p).shares[1]!) 699049 = ledResponse (a ((p + 2) % 3)) (l ((p + 2) % 3)) k := by
    rw [ledResponse, ← (h.held p hp).1, ← (h.held p hp).2, (h.common p hp).2, (h.common _ (Nat.mod_lt _ (by decide))).2]; rfl
  have led (p) : respond (((l p).attempts[(l p).stage.places[k]!]!).drawn[0]!).y
      (AllLive.shift ((l p).stage.picks[k]!).c (a p).shares[0]!) 699049 = ledResponse (a p) (l p) k := rfl
  simp only [coded, led, held 0 (by decide), held 1 (by decide), held 2 (by decide), h.place 0 (by decide), h.place 1 (by decide),
    h.place 2 (by decide), (h.common 1 (by decide)).1, (h.common 2 (by decide)).1, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.reduceAdd, Nat.reduceMod]
  have b0 := get_lt (respond_shape ((l 0).nonce k 0) (AllLive.shift ((l 0).stage.picks[k]!).c (a 0).shares[0]!) 699049).2
  have b1 := get_lt (respond_shape ((l 1).nonce k 0) (AllLive.shift ((l 1).stage.picks[k]!).c (a 1).shares[0]!) 699049).2
  have b2 := get_lt (respond_shape ((l 2).nonce k 0) (AllLive.shift ((l 2).stage.picks[k]!).c (a 2).shares[0]!) 699049).2
  have bR := get_lt (mask_shape (φ.flow .three "blind" [(a 0).common, lb])).2
  change ∀ i, (ledResponse (a 0) (l 0) k)[i]! < P at b0
  change ∀ i, (ledResponse (a 1) (l 1) k)[i]! < P at b1
  change ∀ i, (ledResponse (a 2) (l 2) k)[i]! < P at b2
  generalize ledResponse (a 0) (l 0) k = z₀ at b0 ⊢
  generalize ledResponse (a 1) (l 1) k = z₁ at b1 ⊢
  generalize ledResponse (a 2) (l 2) k = z₂ at b2 ⊢
  generalize mask (φ.flow .three "blind" [(a 0).common, lb]) = R at bR ⊢
  refine List.ext_getElem (by simp [plus]) fun j j1 j2 => ?_
  have hj : j < 1280 := by simpa using j2
  rw [List.getElem_append]
  split
  · rename_i c
    simp only [plus, upTo, List.getElem_zipWith, List.getElem_map, List.getElem_range, subMod]
    have := b0 j; have := b1 j; have := b2 j; have := b2 (j + 640); have := bR j
    unfold P at *
    omega
  · rename_i c
    have c : 640 ≤ j := by simpa [plus] using c
    simp only [plus, upTo, List.getElem_zipWith, List.getElem_map, List.getElem_range, subMod, List.length_zipWith, List.length_map,
      List.length_range, min_self, Nat.sub_add_cancel c]
    have := b0 j; have := b1 j; have := b2 j; have := b1 (j - 640); have := bR (j - 640)
    unfold P at *
    omega
end Refine.Ogive
