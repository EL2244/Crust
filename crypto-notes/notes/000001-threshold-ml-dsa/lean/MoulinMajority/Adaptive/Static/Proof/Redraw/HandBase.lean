-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.HandBase`.
import MoulinMajority.Adaptive.Static.Proof.AlgPad
import MoulinMajority.Adaptive.Static.Proof.Redraw.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

theorem padOf_neg (s : Finset (Party G)) (π : Table G) (j : Party G) : padOver j s (fun i => ((-π) j i, (-π) i j)) .online =
    -padOver j s (fun i => (π j i, π i j)) .online := by
  simp only [padOver, Pi.neg_apply, nth_neg_fun]
  split_ifs
  · rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  · simp

abbrev handLeast (s : Finset (Party G)) (f : ℕ) : Finset (Party G) := (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset
theorem handLeast_subset (s : Finset (Party G)) (f : ℕ) : handLeast s f ⊆ s \ G.corrupt := fun _ h =>
  (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem handLeast_card {s : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #(s \ G.corrupt)) : #(handLeast s f) = f + 1 := by
  rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
  omega
theorem total_least (s : Finset (Party G)) (f : ℕ) (v : Party G → OutputShares) (x : Output) :
    secretOf s f v x = through G.point (handLeast s f) (v · x) 0 := by
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply]
theorem weights_Z (hG : G.Ok) {ρ : ℕ} {K : Finset (Party G)} (hK : K ⊆ G.members ρ) (hc : G.f ρ + 1 ≤ #K) :
    ∑ a ∈ K, weight G.point K a 0 * vanishing ρ a = 1 :=
  (through_deg ((point_injOn hG ρ).mono hK) (fun a _ => (point_le hG a).2) hc (zAt_deg hG ρ) 0).trans (zAt_zero ρ)
theorem through_Z (hG : G.Ok) {ρ : ℕ} {K : Finset (Party G)} (hK : K ⊆ G.members ρ) (hc : G.f ρ + 1 ≤ #K) {v v' : Party G → Vals}
    {δ : Vals} (h : ∀ j ∈ K, v' j = v j + vanishing ρ j • δ) : through G.point K v' 0 = through G.point K v 0 + δ := by
  rw [through, sum_congr rfl fun j hj => by rw [h j hj, smul_add, smul_smul], sum_add_distrib, ← sum_smul, weights_Z hG hK hc,
    one_smul, through]
theorem total_move (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hc : G.f ρ + 1 ≤ #(s \ G.corrupt)) {v v' : Party G → OutputShares}
    {x : Output} {δ : Vals} (h : ∀ j ∈ s \ G.corrupt, v' j x = v j x + vanishing ρ j • δ) : secretOf s (G.f ρ) v' x = secretOf s (G.f ρ) v x + δ := by
  rw [total_least, total_least]
  exact through_Z hG ((handLeast_subset s _).trans (sdiff_subset.trans hs)) (handLeast_card hc).ge fun j hj => h j (handLeast_subset s _ hj)
theorem cut_total {s : Finset (Party G)} {f : ℕ} {v : Party G → OutputShares} {x : Output} {n : ℕ × ℕ} (h : ∀ j, cut n (v j x) = v j x) :
    cut n (secretOf s f v x) = secretOf s f v x := by
  rw [total_least, through, ← cutL_apply, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, cutL_apply, h]
theorem old_honest (hG : G.Ok) {t : Task G} (ht : t.Ok) : G.f t.committee + 1 ≤ #(t.parties \ G.corrupt) := by
  have := f_bounds hG ht; have := corrupt_le hG ht; have := card_sdiff_add_card_inter t.parties G.corrupt
  simp only [Task.f] at *; omega

namespace Scene
variable (X : Scene G) (ω : Draw G) {j : Party G} (hj : j ∈ X.d.task.honest)
include hj
theorem holds_keys : (X.holds ω j).streams = (X.crew.holds ω.1 j).streams := by rw [holds, if_pos hj]
theorem points_crew (b : Bool) : X.points ω b j = X.P.points X.d.task j (X.crew.holds ω.1 j) b := by
  rw [points, holds, if_pos hj]; rfl
theorem entry_crew (b : Bool) : X.P.entry X.d.task j (X.holds ω j) b = X.P.entry X.d.task j (X.crew.holds ω.1 j) b := by
  rw [holds, if_pos hj]; rfl
theorem curve_crew (b : Bool) : (X.holds ω j).curve X.d.task j b = (X.crew.holds ω.1 j).curve X.d.task j b := by
  rw [holds, if_pos hj]; rfl
end Scene
end MoulinMajority.Adaptive
