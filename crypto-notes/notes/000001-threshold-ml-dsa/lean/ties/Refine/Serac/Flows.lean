import Refine.Serac.Proof.Joined.Attempts
/-! # Batches of attempts meet no halt (a read or a give out of place) -/
namespace Refine.Serac.Main
theorem attemptsFlow [serac.Ext] : AttemptsFlow := ⟨Proof.Joined.attemptsKind, Proof.Joined.plansAttempts⟩
end Refine.Serac.Main
