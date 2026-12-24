import MoulinMajority.Counted.Proof.Programs.GameWHost
namespace MoulinMajority.Counted.Programs.Simulator
def shareSteps : ℕ := max (tableSteps / 2 + 2 ^ 32) (tableSteps / 4 + 2501 * 2 ^ 38)
abbrev shareBoxes : ℕ := 464336
def simSteps : ℕ := max (lateSteps + 392 * 2 ^ 38) (replySteps + shareSteps + 2 ^ 10)
def simBoxes : ℕ := max (lateBoxes + 165888) (replyBoxes + shareBoxes)
abbrev simPrices : Prices4 := ⟨⟨simSteps, simBoxes, 32, 0, 0, 2 ^ 11⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 29, 8, 0, 0, 0, 1⟩⟩
abbrev simLast : Price := ⟨2 ^ 37, 2 ^ 13, 0, 0, 0, 1⟩
end MoulinMajority.Counted.Programs.Simulator
