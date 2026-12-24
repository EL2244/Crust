import Refine.Serac.Proof.Terms.Rings
import Refine.Serac.Proof.Terms.Tables
import Refine.Serac.Proof.Terms.Check
import Refine.Serac.Proof.Terms.Second
import Refine.Serac.Proof.Terms.First
import Refine.Serac.Proof.Terms.Give
/-! # The messages of the specification are the model's -/
namespace Refine.Serac.Terms.Proof
theorem terms_holds : Meets ∧ Digits ∧ Even ∧ Tables ∧ Forms ∧ Second.Sends ∧ First.Sends ∧ First.Checks ∧ First.Gives :=
  ⟨meets_holds, digits_holds, even_holds, tables_holds, forms_holds, second_holds, first_holds, checks_holds, gives_holds⟩
end Refine.Serac.Terms.Proof
