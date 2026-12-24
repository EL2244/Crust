import MoulinHelped.Counted.Proof.Programs.GameWHost
namespace MoulinHelped.Counted.Programs.Simulator
def shareSteps : ℕ := max (tableSteps / 2 + 2 ^ 32) (tableSteps / 4 + 3076 * 2 ^ 38)
abbrev shareBoxes : ℕ := 483450
def simSteps : ℕ := max (lateSteps + 1844 * 2 ^ 38) (replySteps + shareSteps + 2 ^ 10)
def simBoxes : ℕ := max (lateBoxes + 235734) (replyBoxes + shareBoxes)
abbrev simPrices : Prices4 := ⟨⟨simSteps, simBoxes, 32, 0, 0, 2 ^ 11⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 29, 8, 0, 0, 0, 1⟩⟩
abbrev simLast : Price := ⟨2 ^ 37, 2 ^ 13, 0, 0, 0, 1⟩
end MoulinHelped.Counted.Programs.Simulator
