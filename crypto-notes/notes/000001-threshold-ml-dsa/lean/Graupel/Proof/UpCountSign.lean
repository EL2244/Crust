import Common.Tools.Prog
import Graupel.Proof.SignSpec
import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Common (Layer Gains Sends onBelow Nothing)
open Graupel.Proof.Sign (Engine Top Caps Batch Positive)

theorem positive_under {v : Gains} (h : Positive v) (c n) : Positive (v.under c n) := fun _ _ _ _ l => h _ _ _ _ l
end Graupel.Proof.Up.Sums
