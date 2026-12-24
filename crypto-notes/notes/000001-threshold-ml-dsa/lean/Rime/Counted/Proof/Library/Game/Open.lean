import Rime.Counted.Proof.Library.Game.Nonce
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace Rime.Counted.Library.Game
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {v : Val}
  {c c' c'' : Code} {m m' m'' n ρ nid o f a b b' t N K cap α₀ β₀ ℓ : ℕ}

instance {k} [hk : Fact (k ≤ 23)] {x y : Dig × Pad k} [h : Ev E v (lit x) (sized b) c m] [h' : Ev E v (lit y) (sized b') c' m'] :
    Ev E v (x = y) (sized 2) (ap .eq c c') (m + m' + 1 + (b + b') + 1) := inferInstanceAs (Ev E v (lit x = lit y) _ _ _)
end Rime.Counted.Library.Game
