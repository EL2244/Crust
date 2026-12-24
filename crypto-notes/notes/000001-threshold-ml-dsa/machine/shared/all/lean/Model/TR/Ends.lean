import Model.TR.EnB
import Model.TR.EnE
import Model.TR.Frame
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

theorem ref_of_keeps (K : Kem1) [Tb K] (h : ∀ (c : Cx) (q : RCmd K), Keeps c q) :
    StmtRefG K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) := fun cd U cap np nk cm named sm =>
  ⟨fun A => En.rplay_le h (fun _ q _ _ _ _ R => R.wake q) cd U cap np nk cm named sm A (fun o _ => o) _ _
      (fun E => En.rinv0 ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) fun _ o _ _ _ _ H => En.end_forged H o,
   fun A => En.rplay_le h (fun _ q _ _ _ _ R => R.wake q) cd U cap np nk cm named sm A (fun o _ => o) _ _
      (fun E => En.rinv0 ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) fun _ o _ _ _ _ H => En.end_keyed H o,
   fun _ A E _ _ hH hM => En.sim_buds cd U cap np nk cm named A E hH hM _⟩
theorem refS_of_keeps (K : Kem1) [Tb K] (h : ∀ (c : Cx) (q : RCmd K), Keeps c q) : StmtRefSG K (simS K) := fun cd U cap np nk cm A sm =>
  ⟨En.rplay_le h (fun _ q _ _ _ _ R => R.wake q) cd U cap np nk cm false sm A (fun o σ => place cap σ o) _ _
      (fun E => En.rinv0 ⟨cd, U, cap, E, np, nk, cm, false, sm⟩) fun _ o _ _ _ _ H => En.end_guessed H o,
   fun E _ _ hH hM => En.sim_buds cd U cap np nk cm false A E hH hM _⟩

end E2E.TR
