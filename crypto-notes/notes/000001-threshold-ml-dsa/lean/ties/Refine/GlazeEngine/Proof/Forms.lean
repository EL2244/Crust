import Refine.GlazeEngine.Statement.Honest
import Refine.MoulinUnaided.Proof.HonestMet
import Glaze.Game.Proof.Engine.Place
/-! # The lattice engine's messages have their form on the layout of a pool -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Refine.MoulinUnaided Refine.MoulinUnaided.Met
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game.OnEngine (Request)
open _root_.Moulin.Engine (Setup Scene)
variable {G : Setup} {r : Request} {D : Scene G} {j : Moulin.Engine.Party G} {σ : Seat}

theorem Sits.length (S : Sits r D j σ) : σ.signers.length = D.T := by
  rw [S.signers.1, List.length_map, Engine.signers, Finset.length_sort]; rfl
theorem Sits.cts (S : Sits r D j σ) : D.L.cts = cts r := by rw [S.layout]; exact if_pos trivial
theorem Sits.count (S : Sits r D j σ) : D.L.pairs.length = r.pairs.length := by rw [S.layout]; simp [Request.layout]
theorem Fits.pairs_pos (h : Fits r) : 0 < r.pairs.length := by
  have := h.1
  rw [Request.length_pairs]
  simp only [Request.groups, Glaze.Game.OnEngine.Kind.units]
  omega
theorem shown_le : (shown r).length ≤ 192 * 16384 := by
  rw [shown, List.length_map, shownSlots]
  exact (List.length_filter_le ..).trans (List.length_product ..).le |>.trans (by rw [List.length_finRange, List.length_finRange])
theorem held_le (i n) : (held r i n).length ≤ 16384 * r.pairs.length := (List.length_filter_le ..).trans List.length_range.le
attribute [local irreducible] shown held in
theorem forms : Forms := fun r G D j σ ps H fits S e => ⟨fun s f hf => by
  have n : ps.signers.length = D.T := e ▸ S.length
  have few := fits.2.2.2
  have fine := shape_fine (D := D) (opened := (shown r).length) (held := (List.range ps.signers.length).map fun i => (held r i ps.signers.length).length)
    (ps := ps) ⟨S.count ▸ few, S.signers.2⟩ (by simp [n]) (fun m hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · have := shown_le (r := r); omega
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
        have := held_le (r := r) i ps.signers.length; omega) s f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := plain_shape s i f hi
  split_ifs at this
  · subst this
    exact ⟨rfl, fine, .inr (.inr ⟨rfl, _, rfl, by rw [S.count]; exact Nat.mul_pos (by norm_num) fits.pairs_pos⟩)⟩
  · exact ⟨this.src, fine, this.route.imp id .inl⟩, fun i => formed H _ _ i _⟩
end Refine.GlazeEngine
