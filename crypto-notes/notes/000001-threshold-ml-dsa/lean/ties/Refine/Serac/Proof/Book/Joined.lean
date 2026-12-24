import Refine.Serac.Proof.Book.Base
import Refine.Serac.Proof.Terms.Rings
/-! # The profiles and views of the book are those of Terms -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical

theorem joined_holds : Joined := by
  intro π sh p
  refine ⟨fun j C ν pool S f h s me hc inj => ?_, fun η M x row all d w => ⟨rfl, fun i => ?_, ?_, fun i e => ?_⟩⟩
  · have pick : ∀ S', ∃ c : π.Crew, Chosen p S' → Terms.Crew p c S' := fun S' => by
      by_cases c : Chosen p S'
      · exact (h.crews.2 S' c).imp fun _ x _ => x
      · exact (h.crews.2 S s).imp fun _ _ x => absurd x c
    choose crew hcrew using pick
    exact ⟨crew, ⟨f, ⟨me, hc⟩, inj, fun S c => (hcrew S c).2.1, ⟨h.sizes.2.2.2.2.1, h.ok.stages⟩, fun l => (h.places l).1,
      fun l => (h.places l).2⟩, hcrew⟩
  · have : i.val / NunatakCores.block p.cores < stages p := by
      have := row.stages
      have := i.isLt
      unfold NunatakCores.block
      rcases (by omega : stages p = 1 ∨ stages p = 2 ∨ stages p = 3) with e | e | e <;> simp only [stages] at e ⊢ <;> rw [e] <;> omega
    simp only [view, all, lowPart]
    exact (if_pos this).trans <| (ZMod.natCast_mod _ q).trans (Nat.cast_add _ _)
  · exact ZMod.val_cast_of_lt d
  · have := Terms.Proof.digits_holds p x.view x.view.top i e
    simp only [← w] at this
    have same : Fips204.toVec x.view.w1 i = NunatakCores.place x.view.w1 i.val := by
      have := i.isLt
      simp [Fips204.toVec, NunatakCores.place, Fin.divNat, Fin.modNat, show i.val / 256 < 6 by omega, Nat.mod_lt]
    simpa only [view, same, afterTop] using this

end Refine.Serac.Model
