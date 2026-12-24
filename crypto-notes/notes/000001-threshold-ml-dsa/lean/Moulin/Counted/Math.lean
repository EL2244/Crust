import Moulin.Counted.MathPad
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option maxRecDepth 4000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c : Code} {m : ℕ}
theorem ev_fst' {α : Type} {x : α} {r : Rep α} (h : r x v.fst) : Ev E v x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_snd'' {α : Type} {x : α} {r : Rep α} (h : r x v.snd) : Ev E v x r .snd 1 := ⟨_, _, rfl, h, le_rfl⟩

theorem ball_math   : Made (2 ^ 14) fun c => ∀ E (o : Out) w,
    (out256') o w → Ev E w (sampleInBall o) (ball') c (2 ^ 26) :=
  ⟨_, fun E o w h => Ev.le (ball_tight'.spec E o w h) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance   {o : Out} {r} [h : Ev E v o r c m] [s : Sub r (out256')] :
    Ev E v (sampleInBall o) (ball') (.comp (ball_math).code c) (m + (2 ^ 26) + 1) := h.useAs' s ((ball_math).spec E o)
end Cost
