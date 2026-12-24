import Rime.Estimates.Repair.Proof.KeyGeneration.CountBox
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem answer_calls₀ (fit : Fit T C' ld w) (lv : ℕ) (x : Op T) (s : Box' T) :
    Law.Calls (fun _ => true) (answer C' ld lv x s) (work G w) :=
  Keygen.answer_calls fit lv x s
theorem ask_plain₀ (lv : ℕ) (s : Box' T) (z : Ora T) : Law.Plain (fun _ => true) (ask ld lv s z) (width G) :=
  Keygen.ask_plain lv s z
end Rime.Estimates.Repair.Still.Keygen.NP
