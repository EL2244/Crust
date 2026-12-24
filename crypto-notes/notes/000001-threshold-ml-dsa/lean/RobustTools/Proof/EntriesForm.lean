import RobustTools.Statement.Tallies
import SeedEngine.Proof.SharingTools
/-! The entry of a tally splits into a known part, the hidden pieces of its blinds and the hidden part of its word. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common
open SeedEngine (Points Sets Slots)

namespace Entries
variable {H K : Type} [Fintype H] [CommRing K] {π : Points H K} {f : ℕ}

theorem only_split {A : Type} [AddMonoid A] (F : Finset (Sets H f)) (r : Sets H f → A) : r = only Fᶜ r + only F r := by
  funext U
  by_cases h : U ∈ F <;> simp [only, h]

theorem point_split (a : K) (p : Sets H f → K) (U : Sets H f) (j : H) :
    π.point a p j = π.point a (update p U 0) j + p U * π.phi a U.1 (π.x j) := by
  rw [π.point_eq_sum, π.point_eq_sum, ← add_sum_erase _ _ (mem_univ U), ← add_sum_erase _ _ (mem_univ U), update_self, zero_mul,
    zero_add, add_comm]
  exact congrArg (· + _) (sum_congr rfl fun V hV => by rw [update_of_ne (ne_of_mem_erase hV)])
end Entries
open Entries

theorem entryForm_of (form : WordForm) : EntryForm := by
  intro H K S I _ _ _ _ π T f d s₁ C P U F b Δ Δ₀ r
  refine ⟨fun j => ?_, fun hd hΔ => ⟨fun hC i => ?_, ?_⟩⟩
  · have w := congrFun (form H K S π T f P {s₁} (only Fᶜ r) (only F r)).1 j
    rw [← only_split] at w
    simp only [entry, factor, w, Pi.add_apply, point_split (T.a _) (b _) U j, add_mul, sum_add_distrib, mul_add, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun i s => b i U * _)]
    have e (s : S) (i : I) : π.weight (T.a s) P j * (b i U * π.phi (T.a s) U.1 (π.x j) * Δ j i s) =
      b i U * (π.weight (T.a s) P j * (π.phi (T.a s) U.1 (π.x j) * Δ j i s)) := by ring
    simp only [e]
    ring
  · rw [sum_subset sdiff_subset fun j hj no => ?_]
    · simp only [factor]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      have := ((Points.Shares.phi π (T.a s) (T.a s) P U.1).mul (hΔ i s)).interpolate subset_rfl (by rw [U.2]; exact hd)
      rwa [Points.phi_slot (T.slot s), one_mul] at this
    · have : j ∈ U.1 := hC (by simpa [hj] using no)
      simp [factor, π.phi_mem _ this]
  · have w := (form H K S π T f P {s₁} r r).2.1.1 s₁ (mem_singleton_self _)
    simp only [entry, sum_add_distrib]
    rw [show ∑ j ∈ P, π.weight (T.a s₁) P j * word T P {s₁} r j = 0 from w, add_zero, sum_comm]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ((Points.shares_point (T.slot s) P (b i)).mul (hΔ i s)).interpolate subset_rfl hd

end RobustTools.Proof
