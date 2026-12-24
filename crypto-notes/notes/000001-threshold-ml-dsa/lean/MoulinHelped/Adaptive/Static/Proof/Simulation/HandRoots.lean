-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.HandRoots`.
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.AlgFit
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Hand
open Classical Finset Moulin.Proof Common Polynomial
open Common (q unif)
open Common (mean)
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {ι V : Type} [AddCommGroup V] [Module Twin V] {s : Finset ι}

theorem curve_at_zero (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  rw [curve, sum_range_succ']; simp
theorem map_curve' {W : Type} [AddCommGroup W] [Module Twin W] (L : V →ₗ[Twin] W) (F : ℕ) (c : ℕ → V) (e : ℕ) :
    L (curve F c e) = curve F (fun k => L (c k)) e := by simp only [curve, map_sum, map_smul]
theorem curve_add_const (f : ℕ) (c : ℕ → V) (v : V) (e : ℕ) :
    curve f (fun k => c k + if k = 0 then v else 0) e = curve f c e + v := by
  simp only [curve, smul_add, sum_add_distrib]
  rw [sum_range_succ' (fun k => (e : Twin) ^ k • if k = 0 then v else 0)]; simp

def lowest (G : Setup) (s : Finset (Party G)) (f : ℕ) : Finset (Party G) := (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset
theorem least_subset (s : Finset (Party G)) (f : ℕ) : lowest G s f ⊆ s \ G.corrupt := fun _ h =>
  (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem card_least {s : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #(s \ G.corrupt)) : #(lowest G s f) = f + 1 := by
  rw [lowest, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]
  omega
theorem honest_old (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
  have := f_bounds hG ht hn; have := corrupt_le hG ht; have := card_sdiff_add_card_inter t.parties G.corrupt; omega
theorem honest_on (hG : G.Ok) {ρ : ℕ} (h : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
  have := roster_bounds hG h; have := card_sdiff_add_card_inter (G.members ρ) G.corrupt; omega
theorem total_apply (s : Finset (Party G)) (f : ℕ) (v : Party G → OutputShares) (y : Output) :
    secretOf s f v y = through G.point (lowest G s f) (fun j => v j y) 0 := by
  simp only [secretOf, through, lowest, Finset.sum_apply, Pi.smul_apply]
theorem least_inj (hG : G.Ok) {t : Task G} (ht : t.Ok) : Set.InjOn G.point (lowest G t.parties t.f : Set (Party G)) :=
  (point_injOn hG t.committee).mono fun _ h => old_subset ht (mem_sdiff.1 (least_subset _ _ h)).1
theorem total_curve (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) {v : Party G → OutputShares} {y : Output} {c : ℕ → Vals}
    (h : ∀ j ∈ t.parties \ G.corrupt, v j y = curve t.f c (G.point j)) : secretOf t.parties t.f v y = c 0 := by
  rw [total_apply, ← curve_at_zero t.f c, ← through_curve (least_inj hG ht) (fun j _ => (point_le hG j).2)
    (card_least (honest_old hG ht hn)).ge c 0]
  exact sum_congr rfl fun j hj => congrArg _ (h j (least_subset _ _ hj))

end MoulinHelped.Adaptive.Hand
