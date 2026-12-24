import Refine.GlazeLevers.Proof.Ring.Bilinear
import Refine.GlazeLevers.Proof.Ring.Adjoint
import Refine.GlazeLevers.Proof.Ring.Drawn
import Refine.GlazeLevers.Proof.Ring.Small
/-! # The calls of ring.rs -/
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring

theorem claim : Claim := fun {_ _ _ _} =>
  { forward := fun _ _ h hn hs => forward_eq ▸ forward_list h hn hs
    backward := fun _ _ h hn hs => backward_eq ▸ backward_list h hn hs
    slots := fun x hn => slots_eq ▸ slots_holds x hn
    fromSlots := fun w _ h hn => from_slots_eq ▸ from_slots_holds w h hn
    functional := fun w _ h hn hs => functional_eq ▸ functional_holds w h hn hs
    new := fun store sid c S k hS hk => new_spec S k store sid c hS hk
    inner := fun _ k A _ v hV h hn => spec_mono (inner_pt hV (hn ▸ h.pt)) fun _ hr =>
      GlazeLasting.Ring.Pt.each (g := fun j i => ∑ u ∈ range k, entry k A j u i * v[256 * u + i]!) hr
    bilinear := fun _ _ _ _ _ ps hV h hn hl hp => spec_mono (bilinear_pt ps hV (hn ▸ h.pt) hl hp) fun _ hr => by
      rw [bilinear, show (pairs ps.val).length = ps.length by simp [pairs]]; exact hr.areZ
    adjoint := fun _ _ _ _ _ hV h hn => adjoint_list hV h hn
    top := fun x v bits h hb => top_holds x v bits h hb
    carried := carried_holds }

theorem meaning : Meaning := by
  refine ⟨fun k A t => ?_, fun k A t ps => ?_, fun k A t x ps h p hp h1 h2 i hi => ?_⟩
  · simp only [bilinear, text, each, List.length_map, List.length_range]
    refine List.map_congr_left fun m hm => ?_
    rw [map_range_get _ (by have := List.mem_range.1 hm; omega)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs with c
    · rw [c]; ring
    · ring
  · simp only [bilinear, each, List.length_map]
    refine List.map_congr_left fun m hm => ?_
    have lt : m / 256 < ps.length := by have := List.mem_range.1 hm; omega
    rw [getElem!_pos _ _ (by simpa using lt), getElem!_pos ps _ lt, List.getElem_map]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    split_ifs <;> ring
  · have at' (n j) (g : ℕ → ℕ → ZQ) (hj : j < n) : (each (256 * n) g)[256 * j + i]! = g j i := by
      rw [each, map_range_get _ (by omega), show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega]
    simp only [bilinear, text]
    rw [at' _ _ _ hp, at' _ _ _ h1, at' _ _ _ h2, sum_congr rfl fun u _ => sum_congr rfl fun v hv => by
      rw [h u v i (mem_Ico.1 hv).1 (mem_Ico.1 hv).2 hi], ← square_sum (fun u v => x[256 * u + i]! * x[256 * v + i]!), mul_comm, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rcases le_total u v with d | d
    · rw [min_eq_left d, max_eq_right d]; ring
    · rw [min_eq_right d, max_eq_left d]; ring
end Refine.GlazeLevers.Ring
