import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Estimates.Strict
open Classical Function Common
open scoped ENNReal
theorem avg_fmap {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by rw [fixed_map, avg_map]; rfl
end Rime.Estimates.Strict
