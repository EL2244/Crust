import Base.ResThm
namespace Frm.Ev
open Skel Skel.Dist Comp
variable {H B A C A' C' α : Type} {δ : Rat}

theorem ar_two {a b mI δ : Rat} (h : 1 - a ≤ mI - b + δ) (m : mI ≤ 1) : b ≤ a + δ := by grind

theorem le_back {R R' : Res H B A C} (h : Le δ R R') {T : Prog (H ⊕ A) (B ⊕ C) α} (hT : (T.out R.sys).mass = 1) :
    Close δ (T.out R'.sys) (T.out R.sys) := fun g hg => by
  have := h α T (fun x => 1 - g x) fun x => ⟨by have := (hg x).2; grind, by have := (hg x).1; grind⟩
  have e : (T.out R.sys).E (fun _ => 1) = 1 := hT
  rw [E_sub, E_sub, e] at this
  exact ar_two this (mass_le_one (T.out R'.sys))

/-- The probability that T outputs true against R. -/
def pr (R : Res H B A C) (T : Prog (H ⊕ A) (B ⊕ C) Bool) : Rat := (T.out R.sys).Pr id
theorem test_id : Test fun b : Bool => ind (id b) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
theorem pr_absorb (S : Simu A' C' A C) (I : Res H B A C) (T : Prog (H ⊕ A') (B ⊕ C') Bool) : pr (S.on I) T = pr I (S.absorb T) :=
  out_absorb S I T _

/-- **Two-sidedness.** If R does not stop under T, the probabilities against R and against I (with S inside T) differ by at most δ. -/
theorem two_sided {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R S I)
    {T : Prog (H ⊕ A') (B ⊕ C') Bool} (hT : (T.out R.sys).mass = 1) :
    pr R T ≤ pr I (S.absorb T) + δ ∧ pr I (S.absorb T) ≤ pr R T + δ := by
  rw [← pr_absorb]
  exact ⟨h _ T _ test_id, le_back h hT _ test_id⟩

end Frm.Ev
