import Model.QL.Defs
import Model.LF.Hop
/-! From the forger to the two problems. -/
namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
attribute [local irreducible] unifT envLaw xaLaw matLaw keyLaw flatT solCheck
variable {R : HReg}

theorem liftB_feed {α : Type} (g : List Fq → List Fq) (s : Option (List Fq)) (P : Prog Bytes Y α) :
    (liftB P).via (feed g) s = P.map fun x => (x, s) := by
  induction P with
  | ret x => rfl
  | ask x k ih =>
    simp only [liftB, Prog.via, feed, Prog.bind, Prog.map] at ih ⊢
    exact congrArg (Prog.ask x) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem den_feed {α : Type} (g : List Fq → List Fq) (s : Option (List Fq)) (T : QP R (Bytes ⊕ List Fq) (Y ⊕ List Fq) α) :
    (T.den liftB).via (feed g) s = (T.via (feed g) (fun _ => []) s).den id := by
  unfold QP.den
  rw [prog_via_bind, liftB_feed, Prog.map, prog_bind_assoc]
  exact congrArg _ (funext fun h => (QP.born_via h (feed g) T s R.v0).symm)
theorem out_coin' {Q A α β : Type} (d : Dist β) (k : β → Prog Q A α) (S : Sys Q A) (g : α → Rat) :
    ((Prog.coin d k).out S).E g = d.E fun b => ((k b).out S).E g := by
  simp only [Prog.out, E_map, E_bind, run]
  exact E_comm ..
theorem map_den {α β : Type} (T : QP R Bytes Y α) (f : α → β) : (T.map f).den id = (T.den id).map f :=
  QP.den_bind_ofProg id T fun x => .ret (f x)

theorem hardq : StHardQ := fun R B => by
  refine Rat.le_trans (hopKL fun sb A => (B sb A).den liftB) (le_of_eq' ?_)
  have m : ∀ A t, (distOf (fun sb A => (B sb A).den liftB) A t).Pr id =
      (envLaw.bind fun E => ((mlweQ B E A t).den id).out sysH).Pr id := fun A t => by
    rw [LF.dist_pr]
    unfold envLaw
    simp only [Dist.Pr, E_bind, E_map, mlweQ, shifted, den_feed, QP.den_bind_ofProg]
    exact (PF.E_one PF.xaLaw_mass _).symm
  unfold hard hardQ advMLWEq succSTMq advMLWE succSTM
  simp only [m]
  refine congrArg _ (E_congr _ fun sb => E_congr _ fun A => E_congr _ fun t => ?_)
  simp only [solveOf, stmQ, Dist.Pr, Prog.bind, out_coin', den_feed, map_den]
  exact (PF.E_one PF.xaLaw_mass _).symm

end E2E.QM
