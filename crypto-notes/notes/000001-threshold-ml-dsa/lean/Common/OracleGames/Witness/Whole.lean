import Common.OracleGames.Proof.WholeTop
import Common.OracleGames.Witness.Dense
import Common.OracleGames.Proof.ReprogramMore
import Common.Prog
import Common.Oracle
/-! # A witness and a control for DrawnShadow -/
noncomputable section
namespace Common

/-- The call false reads the table at the place that the state names, and the message true moves the state. -/
def moving : (x : Bool) → Bool → Prog Bool (fun _ => Bool) (Bool × Bool)
  | false, s => (·, s) <$> call s
  | true, s => pure (false, !s)
/-- This host draws its answer to the call false. -/
def drawing (_ s : Bool) : Prog Bool (fun _ => Bool) (Bool × Bool) := (·, s) <$> sample (unif Bool)
/-- The premises hold for twice beside moving, where the machine's output is the pair of the table's values. Beside
drawing, which is not pointwise, no present value exists. -/
def DrawnLives : Prop := Law.Pointwise (!·) (fun _ => true) 1 moving ∧ (∀ x ∈ twice.points, !x) ∧
  (∀ g, fixed g (twice.shadow.serve moving false) = .pure ((g false, g true), true)) ∧
  (∀ k, ¬ Law.Pointwise (!·) (fun _ => true) k drawing) ∧ ∀ g r, fixed g (drawing false false) ≠ .pure (r, false)
theorem drawnLives : DrawnLives := by
  refine ⟨?_, by simp [twice], fun g => ?_, fun k h => ?_, fun g r h => ?_⟩
  · rintro (_ | _) s h
    · exact ⟨call s, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · cases h
  · simp [Machine.shadow, Machine.run, twice, readAll, Prog.serve, fixed, moving, call, bind, pure, Prog.bind, Functor.map]
  · obtain ⟨f, pl, e⟩ := h false false rfl
    cases f
    · cases e
    · exact pl
    · cases e
  · have := congrArg (fun p : PMF (Bool × Bool) => p (!r, false)) h
    cases r <;> simp [drawing, sample, fixed, Functor.map, Prog.bind] at this
end Common
