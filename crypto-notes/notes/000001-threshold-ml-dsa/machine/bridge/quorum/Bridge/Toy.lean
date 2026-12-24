import Moulin.Game
/-- Each committee has three parties, a threshold of three and one corrupt party. -/
def Bridge.toyW (_ : Threshold.Moulin.Num) : Threshold.Moulin.Com := ⟨3, 1, 3, 2, [2]⟩
