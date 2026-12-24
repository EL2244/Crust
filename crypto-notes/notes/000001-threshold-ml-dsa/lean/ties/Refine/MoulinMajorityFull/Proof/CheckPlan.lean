import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CheckParty
import Refine.MoulinMajorityFull.Proof.DealMath
import MoulinMajority.Proof.AlgSeats
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem products_le (ht : t.Ok) : 0 < t.plan.products ∧ t.plan.products ≤ 2323366 := by
  cases t with
  | keygen ρ => exact ⟨show 0 < 44305 by norm_num, show 44305 ≤ 2323366 by norm_num⟩
  | reshare S k ρ => exact ⟨show 0 < 44305 by norm_num, show 44305 ≤ 2323366 by norm_num⟩
  | batch S k K =>
    obtain ⟨K, a, w⟩ := K
    have : 4 ≤ K ∧ K ≤ 32 := ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
    exact ⟨show 0 < 72329 * K by omega, show 72329 * K ≤ 2323366 by omega⟩
theorem fits_plan (ht : t.Ok) (hn : t.receivers = ∅) : Fits t.plan t := by
  have h := products_le ht
  have := t.plan.sum_le h.2
  refine ⟨⟨h.1, by omega⟩, by omega, by omega, ?_⟩
  cases t with
  | keygen ρ => rfl
  | batch S k K => rfl
  | reshare S k ρ => exact absurd rfl ((new_eq_empty ht).1 hn S k ρ)
theorem apart_of (hG : G.Ok) (ht : t.Ok) {ls : List (Party G)} (hn : ls.Nodup) (hs : ∀ j ∈ ls, j ∈ t.parties) (hl : t.f + 1 ≤ ls.length) :
    Apart ls t.f :=
  ⟨hn, (point_injOn hG t.committee).mono fun j hj => old_subset ht (hs j hj), fun j _ => (point_le hG j).2, hl⟩
theorem apart_dealers (hG : G.Ok) (ht : t.Ok) : Apart t.dealers t.f :=
  apart_of hG ht (dealers_nodup t) (fun _ hj => dealers_subset t (List.mem_toFinset.2 hj)) (by have := dealers_ge hG ht; omega)
theorem apart_olds (hG : G.Ok) (ht : t.Ok) : Apart t.partyList t.f :=
  apart_of hG ht (sort_nodup _ _) (fun _ hj => (mem_sort _).1 hj) (by have := (f_bounds hG ht).2; rw [Task.partyList, length_sort]; omega)
end Refine.MoulinMajorityFull.Check
