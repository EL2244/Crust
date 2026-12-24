import Refine.Graupel.Proof.Tables
import Refine.Graupel.Statement.Game
/-! # The table of Graupel's oracles -/
noncomputable section
namespace Refine.Graupel
open Common MeasureTheory _root_.Graupel

instance (z : Oracle) : Fintype z.Ans := by cases z <;> infer_instance
instance (z : Oracle) : MeasurableSingletonClass z.Ans := ⟨fun _ => trivial⟩

/-- The chance of a game under fixed answers is measurable in the table of Graupel's oracles. -/
theorem measurable_pr_oracle (G : Prog Oracle Oracle.Ans Prop) : Measurable fun O : Table' => (Env.fixed O).Pr G :=
  Tables.measurable_pr G
/-- Its mean over tables is the chance when the oracles are random. -/
theorem integral_pr_oracle (G : Prog Oracle Oracle.Ans Prop) :
    ∫ O, (Env.fixed O).Pr G ∂tables = (Env.random Oracle.dist).Pr G :=
  Tables.integral_pr Oracle.dist G
end Refine.Graupel
