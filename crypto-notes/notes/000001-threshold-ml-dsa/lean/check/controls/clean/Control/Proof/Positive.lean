import Control.Statement
local notation "e" => Real.exp
theorem Control.positive (x : ℝ) : 0 < e x := Real.exp_pos x
theorem Control.both : Control.Both := ⟨rfl, rfl⟩
theorem Control.third (_ : Control.First) : Control.Third := rfl
theorem Control.fourth [Fintype (Fin 3)] : Control.Fourth := rfl
def Control.Step : Prop := 6 = 6
theorem Control.step : Control.Step := rfl
theorem Control.fifth (_ : Control.Step) : Control.Fifth := rfl
macro "positive" : tactic => `(tactic| exact Real.exp_pos _)
theorem Control.again (x : ℝ) : 0 < Real.exp x := by positive
