import Refine.SeedEngine.Statement.Gr
import Refine.SeedEngine.Statement.WideRoots
import MoulinCores.Statement.Circuits
import MoulinCores.Statement.KeyValues
/-! # Lifted bits and trits modulo P are those of the model -/
noncomputable section
namespace Refine.SeedEngine
open _root_.MoulinCores

/-- **These are the functions of the model.** On a value ϱ and an even reply θ, the lifted wire is e + (1 - 2e) times the lifted bit of
MoulinCores.Circuits. On a and its true square, the trit is that of MoulinCores. -/
def LiftModel : Prop :=
  (∀ (m n : ℕ) (ϱ θ : Zn (n + 1)) (e : Bool), 2 ∣ θ → evenRoot (n + 1) θ = Circuits.root θ ∧
    liftedG (m := m) (AdjoinRoot.of _ ϱ) θ e = AdjoinRoot.of _ ((e.toNat : Zn (n + 1)) + (1 - 2 * (e.toNat : Zn (n + 1))) * Circuits.lifted ϱ θ)) ∧
  ∀ a y : Fp, tritPointP a (a ^ 2) y = tritOf y a

end Refine.SeedEngine
