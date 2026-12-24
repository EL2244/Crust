import Common.OracleGames.Statement.Probe
import Common.OracleGames.Statement.Machine
import Common.Prog
import Common.Oracle
/-! # Oracles drawn as they are read, and tables drawn whole

Drawn says that, for countable answers, lazy gives the law of tables drawn whole at the start, by the product of the laws. DrawnShadow carries
Shadows to a host on such oracles: if the host answers a machine's listed calls as functions of its state and of the
tables, then the shadow's law is the mean, over whole tables, of the law of the machine that reads the present oracles. -/
noncomputable section
namespace Common
open Classical MeasureTheory
open scoped ENNReal

def Drawn : Prop := ∀ (Z α : Type) (V : Z → Type) [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)]
  [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞),
  ∑' a, lazy ν p (fun _ => none) a * φ a = ∫⁻ g, ∑' a, fixed g p a * φ a ∂Measure.infinitePi fun z => (ν z).toMeasure
def DrawnShadow : Prop := ∀ (Q Z α σ : Type) (R : Q → Type) (V : Z → Type) [∀ z, MeasurableSpace (V z)]
  [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (M : Machine Q R α)
  (h : (x : Q) → σ → Prog Z V (R x × σ)) (s : σ) (o : Q → Bool) (o' : Z → Bool) (k : ℕ) (φ : α × σ → ℝ≥0∞),
  Law.Pointwise o o' k h → (∀ x ∈ M.points, o x) →
  ∃ present : ((z : Z) → V z) → σ → (x : Q) → Option (R x),
    (∀ g, ∀ x ∈ M.points, ∀ t, ∃ r, present g t x = some r ∧ fixed g (h x t) = .pure (r, t)) ∧
    ∑' a, lazy ν (M.shadow.serve h s) (fun _ => none) a * φ a =
      ∫⁻ g, ∑' a, M.law (fun x t => fixed g (h x t)) (present g) M.steps M.start s a * φ a
        ∂Measure.infinitePi fun z => (ν z).toMeasure
end Common
