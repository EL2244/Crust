import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Counted.Proof.Library.IntPad
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Cost
open Classical Shared.Games Shared.GamesRime Cost.Val Finset
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

instance (priority := 1200) evTables {β : Type} {k N : ℕ} {f : Fin n → Fin k → β} {r} [hn : Up E v n N c' m']
    {s : Held (sized (wd N) : Rep (Fin n)) → Rep (Fin k → β)}
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (s i) c m] [e₀ : Const s (table r)] :
    Ev E v (fun i => asIs (f i)) (table (table r)) (upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (N * (m + 2 * N.size + 11 + 2 * N.size + 17) + 1 + m' + 9) := evTable
end Cost
