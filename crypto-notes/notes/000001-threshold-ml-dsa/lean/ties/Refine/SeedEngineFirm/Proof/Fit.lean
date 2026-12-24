import Refine.SeedEngineFirm.Proof.Fit.Calls
/-! # The claims of Statement.Fit -/
namespace Refine.SeedEngineFirm.Proof

theorem fitCalls_holds : FitCalls := Fit.fitCalls
theorem fitCounts_holds : FitCounts := fun t ring count H d h => by rw [Fit.agree_test, if_neg h]; exact (Aeneas.Std.WP.spec_ok _).2 rfl
theorem agreed_holds : Agreed := Fit.agreedAll

end Refine.SeedEngineFirm.Proof
