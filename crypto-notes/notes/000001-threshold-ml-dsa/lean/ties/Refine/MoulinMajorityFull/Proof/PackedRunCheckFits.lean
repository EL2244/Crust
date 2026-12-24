import Refine.MoulinMajorityFull.Proof.CheckPlan
import Refine.MoulinMajorityFull.Proof.PackedCheckCoins
import MoulinMajority.Proof.Packed.Plan
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Shared.Games Moulin.Proof MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem fit12' (ht : Ok t) {l₁ : Party G → Vals} (hcut : ∀ j ∈ t.dealers, l₁ j = cut (16, 16) (l₁ j)) :
    if (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j g).1) ∧
        (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j (8 + g)).1) ∧ (Check.Cols G.point t.dealers t.f 16 fun j g => (l₁ j g).2)
    then ∃ c0, fit G.point t.dealers.toFinset t.f l₁ = some c0 ∧
      wide (c0 0) = (Check.quadAt (zp t l₁ 0) 0, coordsq.symm fun c => zq t l₁ c) ∧ quad (c0 0) 8 = Check.quadAt (zp t l₁ 8) 0
    else fit G.point t.dealers.toFinset t.f l₁ = none := by
  have hD := Check.apart_dealers ht.setup ht.task
  have e := Check.fit_cols G.point t.dealers t.f (16, 16) hcut
  have split : (Check.Cols G.point t.dealers t.f 16 fun j g => (l₁ j g).1) ↔ (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j g).1) ∧
      Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j (8 + g)).1 :=
    ⟨fun h => ⟨fun k u => h k (by omega), fun k u => h (8 + k) (by omega)⟩, fun h k u => by
      by_cases v : k < 8
      · exact h.1 k v
      · obtain ⟨k, rfl⟩ : ∃ m, k = 8 + m := ⟨k - 8, by omega⟩
        exact h.2 k (by omega)⟩
  rw [split, and_assoc] at e
  split_ifs with h
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (e.2 h)
    have a := fitted_zero_fst hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc
    have b := fitted_zero_snd hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc
    refine ⟨c, hc, ?_, ?_⟩
    · simp only [wide, Check.quadAt, zp, zq, Check.zeroOf, a, b, Nat.zero_add]
    · simp only [quad, Check.quadAt, zp, Check.zeroOf, a, Nat.zero_add]
      first | rfl | simp only [wide, skip, Nat.add_comm]
  · rwa [← e, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
theorem fit14' (ht : Ok t) {l₃ : Party G → Vals} (hcut : ∀ j ∈ t.dealers, l₃ j = cut (8, 0) (l₃ j)) :
    if Check.Cols G.point t.dealers t.f 8 fun j g => (l₃ j g).1
    then ∃ c1, fit G.point t.dealers.toFinset t.f l₃ = some c1 ∧
      (wide (c1 0)).1 = Check.quadAt (fun g => Check.zeroOf G.point t.dealers t.f fun j => (l₃ j g).1) 0
    else fit G.point t.dealers.toFinset t.f l₃ = none := by
  have hD := Check.apart_dealers ht.setup ht.task
  have e := Check.fit_cols G.point t.dealers t.f (8, 0) hcut
  split_ifs with h
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (e.2 ⟨h, fun k u => absurd u (Nat.not_lt_zero k)⟩)
    have a := fitted_zero_fst hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hc
    exact ⟨c, hc, by simp only [wide, Check.quadAt, Check.zeroOf, a, Nat.zero_add]⟩
  · exact Option.not_isSome_iff_eq_none.1 fun u => h (e.1 u).1
end Refine.MoulinMajorityFull.Packed
