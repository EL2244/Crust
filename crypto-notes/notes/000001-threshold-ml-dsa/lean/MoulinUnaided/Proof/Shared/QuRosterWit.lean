import MoulinUnaided.Proof.Shared.QuRoster
import MoulinUnaided.Proof.Shared.QuWitTop
import MoulinUnaided.Proof.Whole.Coins.RealPlain
open MoulinUnaided.Layout
noncomputable section
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map)
open MoulinUnaided.Whole.Parts.Quit (plant_le verdict_init leaked_init)
open Moulin.Proof.Chain (toKey toSis mlwe)
set_option exponentiation.threshold 600
namespace MoulinUnaided.Whole.Committees
variable {α : Type}
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing
theorem idle_of {I Q α : Type} {R : Q → Type} {Γ : Game I R α} {o} {n : ℕ} {P y} (a : α) (hP : P fun _ => .ret a)
    (hy : y (fun _ => .ret a) ≤ (n + 1 : ℝ) * (1 / 2 ^ 70)) : Idle Γ o n P y :=
  ⟨⟨Marking.none _⟩, fun _ _ m h => twofold ⟨m, rfl⟩ h a hP (by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith)⟩

end MoulinUnaided.Whole.Committees
