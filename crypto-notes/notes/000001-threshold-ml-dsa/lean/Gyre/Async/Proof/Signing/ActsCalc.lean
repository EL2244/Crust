import Gyre.Async.Proof.Model.BasicStep
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem toAll_unused (s : Sid P A) (j : ℕ) (pay : ℕ → Pay P A) :
    (toAll s j pay).all (fun y => !(y matches .used ..)) = true := by
  simp only [toAll, List.all_map, List.all_eq_true]
  intro l _
  simp only [Function.comp_apply]
  split_ifs <;> rfl

end Gyre.Async.Both
