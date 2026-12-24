import Common.Threshold.Statement.Steps
/-! # What a party outside the committee does decides nothing: statements

The plays are those of `Statement/Steps`. Each is a win, and would be excused if a clause read the steps of any machine, run or holding. -/
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common

/-- **An outsider's answer excuses nothing**, also at level 0. -/
def StrangerAnswers : Prop := ∀ way ∈ ways, ∀ level, chance static (way level) (answers 6 (ask {1, 2, 5})) forgery = 1
/-- **A new party's consent alone moves no key.** Party 6 is told to take the key into a committee past the bound. -/
def StrangerConsents : Prop := let moves := [tell 6 0 (.reshare home ⟨2, {0, 5, 6}, 4⟩ [])]
  (∀ way ∈ ways, ∀ level, chance static (way level) moves forgery = 1) ∧
    chance static (static.recovered fun _ _ (_ : Unit) => True) moves (home, ()) = 1
/-- **Only a new party takes the key, in its run of the move.** The move is agreed and two new parties answer. A machine outside the new
committee notes the key in its run of the move, and a new party notes it in another run. -/
def StrangerTakes : Prop := ∀ way ∈ ways, ∀ level, chance static (way level)
  ([tell 1 0 (.reshare home next []), tell 2 0 (.reshare home next []), tell 6 0 (.reshare home next []), tell 9 0 (.reshare home next [])] ++
    answers 6 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1 ++ answers 7 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1 ++ [note 9 0 (.key ()), note 6 2 (.key ())]) forgery = 1
/-- **The one-more form reads its own party and line.** Party 1 approves under another label, party 2 approves, and party 3 alone consents to
a move past the bound. The budget of party 1 is 0, and one signature wins. -/
def StrangerCounts : Prop := chance static (static.oneMore fun w h m => static.times w h m {1, 2, 5} 1)
  [tell 1 0 (.sign (ask {1, 2, 5} [] 0 ⟨(), 3, {1, 2, 3, 4, 5}, 1⟩)), tell 2 0 (.sign (ask {1, 2, 5})), tell 3 0 (.reshare home unfit [])]
  (home, 0, [10]) = 1
/-- **In each scheme a later holding of the line has the first key, and a party of its committee noted this key.** -/
def LineKeepsKey : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S) strict h₀ h,
  M.Line w strict h₀ h → h = h₀ ∨ h.key = h₀.key ∧ ∃ c ∈ h.com.parties, w.Party c fun i => ∃ run, w.Noted i run (.key h₀.key)
end Common.Threshold.Steps
