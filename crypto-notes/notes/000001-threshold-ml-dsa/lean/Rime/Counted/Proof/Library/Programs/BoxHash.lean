import Rime.Counted.Proof.Library.Programs.BoxLeast
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Programs.Box
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
open Common (via_call via_pure via_map via_each)
variable {Q α β : Type} {E : Library} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem loadVec [Data α] [s : _root_.Cost.Small α a] [Fixed n] {g : Fin n → α} (h : Ev E v g (sized b) c m) :
    Ev E v g (table (sized a)) (.comp .snd (upToBy (.num n) (.pair c (.num 0)) (loadRound .id)))
      (n * (1 + 2 * n.size + 23 + 2 * n.size + 17) + (m + 1 + 1) + wd n + 9 + 1 + 1) :=
  (h.as fun _ g => listed_of_code g fun x _ => ⟨rfl, s.out x⟩).load fun z => ev_id z.ok
end Rime.Counted.Library.Programs.Box
