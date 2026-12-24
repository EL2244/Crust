import Model.AR.EnV
namespace E2E.AR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX
attribute [local irreducible] unifT
variable {K : Kem1} {α : Type}

theorem sub_le {γ : Type} (d : Dist γ) {f g : γ → Rat} (h : d.E (fun r => f r + (-1) * g r) ≤ 0) : d.E f ≤ d.E g := by
  rw [E_add, E_mul_left] at h; grind
theorem stops_le {c : Cx} (St : AllSteps K) (fin : EndA K α) {T : Prog (RCmdA K) (RAnsA K) α} {T'} (h : StopsA T T') :
    ∀ a x b U z, En.Joint c a x b U z → En.valL c (orCutA fin c.E) T' a x ≤ En.valL c (fin c.E) T a x := by
  induction h with
  | ret o => intro a x b U z _; simp only [En.valL, via, run, E_pure, orCutA]; exact Rat.le_refl
  | coin d _ ih => intro a x b U z J; simp only [En.valL, via, run, E_bind]; exact E_mono _ fun v => ih v a x b U z J
  | @ask q f g _ ih =>
    intro a x b U z J
    rw [En.valL_ask, En.valL_ask]
    refine sub_le _ (Rat.le_trans (En.step_le St J q _ (fun _ => 0) (fun r r' _ k p => ?_) (fun r d => ?_) (fun _ => Rat.le_refl)
      fun _ _ _ => En.stable_const 0) (le_of_eq' (E_zero _)))
    · have := ih r.1.1 k _ _ _ _ _ p; grind
    · have := En.lost c (orCutA fin c.E) (g r.1.1) _ r.2 d; have := En.valL_nonneg c (fin c.E) (f r.1.1) r.1.2 r.2; grind
theorem nocutA_of (St : AllSteps K) : StmtNoCutA K := fun cd U cap np nk cm named _ A A' fin sm h => by
  rw [En.rplayA_eq cd U cap np nk cm named sm, En.rplayA_eq cd U cap np nk cm named sm]
  exact E_mono _ fun E => stops_le (c := ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) St fin (h E) _ _ _ _ _ (En.joint0 _ U)

end E2E.AR
