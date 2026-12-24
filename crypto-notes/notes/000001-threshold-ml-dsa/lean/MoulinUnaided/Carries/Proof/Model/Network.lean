import MoulinUnaided.Carries.Statement.Party
open Common Common.Coin Moulin.Sampler
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {α Q' : Type} {R : Q' → Type}

variable (H : Bytes → Out)

variable (F : Face G)
variable {F} (ρ : Rules G) (s : Crs G) (μ : Mode F)

theorem answerC_base (x w) : answerC ρ s μ (.base x) w = answer ρ s μ (.base x) w := rfl
theorem answerC_audit (c w) : answerC ρ s μ (.audit c) w = answer ρ s μ (.audit c) w := rfl
theorem answerC_coin (e d w) : answerC ρ s μ (.coin e d) w = answer ρ s μ (.coin e d) w := rfl
theorem answerC_pass (c v w) : answerC ρ s μ (.pass c v) w = answer ρ s μ (.pass c v) w := rfl
theorem answerC_reply (c r h o w) : answerC ρ s μ (.reply c r h o) w = answer ρ s μ (.reply c r h o) w := rfl
theorem answerC_look (w) : answerC ρ s μ .look w = answer ρ s μ .look w := rfl
/-- The adversary with the runs of honest parties. -/
def runsC (𝒜 : Adv F α) (i : F.I) : Mid F (α × World G) := (𝒜 i s).serve (answerC ρ s μ) ⟨[], [], [], []⟩
variable (U : Upper F)
/-- The probability of an event on the adversary's output and the last state of the later game. -/
def chanceC (𝒜 : Adv F α) (event : α → U.σ → Prop) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play (runsC ρ s (realC ρ s) 𝒜)
  pure (decide (event f w))
end Moulin.Engine
