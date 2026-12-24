import Target.Main
/-! From the form with two oracles to the standard form. -/
namespace MlDsa.Target
open Skel Skel.Q Skel.Dist Classical Quant
open Problems (Y Env Mat Sb Sol unifT matLaw flatT succSTM)

theorem pay_eq (P : Prog Bytes Y Sol) (p : Sol → Y → Bool) :
    ((P.bind fun x => (Problems.askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map (p x)).out Problems.sysH).Pr id = pay P fun x y => ind (p x y) := by
  simp only [pay, input, Prog.out, Dist.Pr, Problems.sysH, Problems.askH, Prog.map, Prog.bind, Prog.run, E_map, E_bind, E_pure, Prog.E_run_bind, id]
theorem succSTM_eq (B) : succSTM B = variant zeta B := by
  have e : ∀ A t c (x : Sol), x.Ok A t c ↔ Good zeta A t c x := fun A t c x =>
    and_congr_right fun _ => and_congr (forall_congr' fun n => forall_congr' fun _ => by unfold zeta; omega)
      (and_congr_left fun _ => forall_congr' fun n => forall_congr' fun _ => by unfold zeta; omega)
  unfold succSTM variant
  simp only [pay_eq, chal_eq, e]
variable {J : Type} [FinSum.FinT J] [Nonempty J] {D : Dist (Maps J)} {F : Rat} (h : Fits D F)
include h
/-- **Classical solvers.** -/
theorem tight : Tight F (reduce D) := fun B q b =>
  ⟨succSTM_eq B ▸ variant_le (by decide) h B q b, reduce_budget b⟩
/-- **Quantum solvers.** -/
theorem tightQ : TightQ F (reduceQ D) := fun B q b =>
  ⟨succSTM_eq _ ▸ variant_leQ (by decide) h B q b, reduceQ_budget b⟩
end MlDsa.Target
