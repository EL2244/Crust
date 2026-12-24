import MoulinHelped.Adaptive.Proof.PatchBij
import MoulinHelped.Adaptive.Proof.PatchMass
/-! # The patch is a bijection that keeps mass -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

theorem patched_law (H : Due D j X) (y : Moved G) (ω : Coins G) : coinLaw G (patched D j X.crew X.d X.κ h δ y ω) = coinLaw G ω :=
  patched_mass H y ω
theorem turned_bij (H : Due D j X) : Bijective (turned D j X.d) := by
  let σ (c : Fin 64) : Party G ≃ Party G := if Live X.d c then Equiv.ofBijective _ (source_bij H) else Equiv.refl _
  have e : turned D j X.d = fun e i c => e (σ c i) c := by
    funext e i c; simp only [turned, σ]; split_ifs <;> rfl
  rw [e]
  exact bijective_iff_has_inverse.2 ⟨fun e i c => e ((σ c).symm i) c, fun e => by funext i c; simp, fun e => by funext i c; simp⟩
theorem late_eq {d : Transcript G} (y : Moved G) {ω ω' : Coins G} (h1 : ω.π = ω'.π) (h2 : ω.wide = ω'.wide) :
    late D j d h y ω = late D j d h y ω' := by unfold late; rw [h1, h2]
theorem coins_ext {ω ω' : Coins G} (h1 : ω.T = ω'.T) (h2 : ω.dith = ω'.dith) (h3 : ω.wide = ω'.wide) (h4 : ω.π = ω'.π) (h5 : ω.u = ω'.u)
    (h6 : ω.R = ω'.R) (h7 : ω.round = ω'.round) : ω = ω' := by cases ω; cases ω'; simp_all
theorem patched_bij (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) (B : Base D j h δ X) (y : Moved G) :
    Bijective (patched D j X.crew X.d X.κ h δ y) := by
  let s (w : Party G → Fin 1301 → ℤ) := if Role D j X.d then w ∘ Equiv.swap j h else w
  have inv : Involutive s := fun w => by
    simp only [s]; split_ifs
    · funext i; simp
    · rfl
  refine ⟨fun ω ω' E => ?_, fun ω' => ?_⟩
  · have e2 : ω.dith = ω'.dith := (turned_bij H).1 (congrArg Coins.dith E)
    have e3 : ω.wide = ω'.wide := inv.injective (congrArg Coins.wide E)
    have e4 : ω.π = ω'.π := (congrArg Coins.π E :)
    have e1 : fifth D j X.crew X.d X.κ h δ ω.T ω.dith + late D j X.d h y ω = fifth D j X.crew X.d X.κ h δ ω'.T ω'.dith + late D j X.d h y ω' :=
      congrArg Coins.T E
    rw [late_eq y e4 e3, add_left_inj, e2] at e1
    exact coins_ext (Bij.fifth_inj H hh B _ e1) e2 e3 e4 (congrArg Coins.u E :) (congrArg Coins.R E :) (congrArg Coins.round E :)
  · obtain ⟨e, he⟩ := (turned_bij H).2 ω'.dith
    obtain ⟨w, hw⟩ := inv.surjective ω'.wide
    have fin : Finite (Table G) := Finite.of_fintype _
    obtain ⟨T, hT⟩ := Finite.surjective_of_injective (Bij.fifth_inj H hh B e) (ω'.T - late D j X.d h y { ω' with wide := w })
    refine ⟨{ ω' with T := T, dith := e, wide := w }, coins_ext ?_ he hw rfl rfl rfl rfl⟩
    show fifth D j X.crew X.d X.κ h δ T e + late D j X.d h y { ω' with T := T, dith := e, wide := w } = ω'.T
    rw [late_eq (ω := { ω' with T := T, dith := e, wide := w }) (ω' := { ω' with wide := w }) y rfl rfl]
    exact eq_sub_iff_add_eq.1 hT
end MoulinHelped.Adaptive.Patch
