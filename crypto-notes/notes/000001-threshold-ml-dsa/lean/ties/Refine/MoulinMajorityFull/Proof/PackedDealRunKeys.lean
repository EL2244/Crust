import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedDealRunPoly
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem others_partner {t : MoulinMajority.Task G} (ht : Ok t) (b : Bool) {i j : Party G} (hj : j ∈ othersS t b i) :
    j ∈ t.partners i := by
  unfold Task.partners
  rw [if_pos (.inr ht.packed)]
  have h1 : j ∈ holders t b := List.mem_of_mem_filter hj
  have h2 : j ≠ i := by simpa using (List.mem_filter.1 hj).2
  refine (List.mem_erase_of_ne h2).2 (List.mem_append_left _ ?_)
  have := seats_sub b (List.mem_toFinset.2 h1)
  simpa [Task.partyList] using this

theorem keys_draw {H : Here G} {b : Bool} (hk : DealKeys H b) (u : Use) (hu : u ∈ [Use.point b, Use.deal b]) (w : String)
    (hw : w = if u = .point b then "point" else "deal") {j : Party G} (hj : j ∈ H.l.task.partners H.l.party) {g : ℕ}
    (hg : g < 2 ^ 21) :
    (((runStream H.l.task H.runs H.l.party w H.l.party j (dealMore b (Moulin.P == q))).draw Moulin.P g : ℕ) : ZMod Moulin.P) =
      (nth ((H.own.streams j).1 u) g).1 ∧
    (((runStream H.l.task H.runs H.l.party w H.l.party j (dealMore b (q == q))).draw q g : ℕ) : ZMod q) =
      (nth ((H.own.streams j).1 u) g).2 ∧
    (((runStream H.l.task H.runs H.l.party w j H.l.party (dealMore b (Moulin.P == q))).draw Moulin.P g : ℕ) : ZMod Moulin.P) =
      (nth ((H.own.streams j).2 u) g).1 ∧
    (((runStream H.l.task H.runs H.l.party w j H.l.party (dealMore b (q == q))).draw q g : ℕ) : ZMod q) =
      (nth ((H.own.streams j).2 u) g).2 := by
  have e := hk _ hj u hu ⟨g, hg⟩
  have e1 : (Moulin.P == q) = false := by simp
  have e2 : (q == q) = true := by simp
  rw [show nth ((H.own.streams j).1 u) g = (H.own.streams j).1 u ⟨g, hg⟩ from dif_pos hg,
    show nth ((H.own.streams j).2 u) g = (H.own.streams j).2 u ⟨g, hg⟩ from dif_pos hg, e.1, e.2, e1, e2, ← hw]
  exact ⟨rfl, rfl, rfl, rfl⟩
end Refine.MoulinMajorityFull.Packed
