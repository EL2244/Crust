import Refine.LargeEngine.Proof.Informs.Aims
/-! # All valid terms have information sets -/
namespace Refine.LargeEngine.Proof

theorem informs_holds : Informs := fun _ v => ⟨fun _ _ _ => Informs.informed, fun ρ _ _ _ use _ hj =>
  (em (ρ = .Q)).elim (fun h => by subst h; exact Informs.aims_Q v use hj) fun h => Informs.aims_bits v h use⟩

end Refine.LargeEngine.Proof
