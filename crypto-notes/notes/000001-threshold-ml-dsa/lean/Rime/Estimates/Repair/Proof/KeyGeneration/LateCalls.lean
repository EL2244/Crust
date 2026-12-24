import Rime.Estimates.Repair.Proof.KeyGeneration.CountBox
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem answer_calls_at (fit : Fit T C' ld w) (lv : ℕ) (x : Op T) (s : Box' T) :
    Law.Calls (fun _ => true) (answer C' ld lv x s) (work G w) := answer_calls fit lv x s
end Rime.Estimates.Repair.Still.Keygen
