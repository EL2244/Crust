import Graupel.Proof.UpMoreBase
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure)
open Graupel.Proof.Sign (Engine Top Caps Name Public Yields)
open Graupel.Proof.Up.Sums (more shut val_draws)
open scoped ENNReal

section
variable {c c' : SmudgeStep → ℕ}
theorem more_h4 {k} (h : k ≠ .reshare) : more c k .reshare = c .reshare := update_of_ne h.symm ..
end

end Graupel.Proof.Up.Held
