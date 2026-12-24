import Sylvanite.Proof.Math.Leak.QStop
/-! KeyGen fails as often with leakage as without. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final.QPrfL
open Sylvanite.Comp hiding pure
open Model Scheme Bridge Suite QPrf Leak Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}

theorem pr_make {Λ} (Y : Parties C N Λ) (O : ∀ q, TR C N q) :
    Pr ((typed T.W Y T.Good).make.eval O) (·.2 = none) = Ex (PMF.uniformOfFintype Digest) fun s =>
      Pr (((Y.keyGen s).eval fun q => O (.inr q)).map Prod.snd) (· = none) := by
  simp only [Scheme.make, eval_bind, eval_coin]
  erw [PMF.bind_map, pr_bind_ex]
  refine ex_congr _ fun s _ => ?_
  simp only [typed, Function.comp, partialInv_left encD_injective _]
  erw [eval_subst_of (H := fun q => O (.inr q)) _ _ (fun _ => rfl), eval_bind, pr_bind_ex,
    Privacy.Pr_map, pr_eq_ex]
  refine ex_congr _ fun ⟨l, o⟩ _ => ?_
  rcases o with _ | ⟨a, k⟩
  · simp [Privacy.Pr_pure]
  · erw [eval_bind, pr_bind_ex]
    simp [Privacy.Pr_pure, ex_const]

theorem snd_keyGenK (hL : L.Ok) (H s) :
    ((keyGenK L s).eval H).map Prod.snd = ((C.seeding N).keyGen s).eval H := by
  rw [← snd_keyGen hL, keyGenK]
  erw [eval_map, eval_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨l, o⟩ => ?_)
  cases o
  · exact PMF.pure_map ..
  · exact (congrArg _ (eval_map ..)).trans ((PMF.map_comp ..).trans (PMF.map_const ..))

theorem fail_leL (hL : L.Ok) (hm : Makes L T) (u : ℕ) {ε}
    (h : Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤ ε) :
    Pr (phaseK L T u) (fun o => failed u o.1 ≠ []) ≤ u * ε := by
  refine fail_leK hm u (le_trans ?_ h)
  refine (T.pointwise.pr_le (ε := 0) fun H _ _ e t => ?_).trans_eq (add_zero _)
  rw [at_run_hon, at_run_hon, add_zero, pr_make]
  refine le_of_eq (Eq.trans ?_ (pr_make (attempts T.W) H).symm)
  refine ex_congr _ fun s _ => ?_
  erw [snd_keyGenK hL]
  refine congrArg (Pr · _) (Eq.symm ?_)
  erw [← eval_map, Functor.map_map, id_map']
  rfl

end Sylvanite.Final.QPrfL
