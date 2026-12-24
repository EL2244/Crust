import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.MoulinUnaided.Bytes.Played
/-! # A network that signs and speaks in form -/
noncomputable section
namespace Glaze.Game.OnWire.Bytes
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open MoulinUnaided.EngineWire.Bytes (Speaks skipping)

/-- **The network that signs in `Generated.SignsWired`, in the game of `Dealt.OnMessages`, speaks in form**, under a writing that skips fields. -/
def Met : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) d R (M : Model (Dealt.protocol D true d).scheme) kept (J : Job Γ) last
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R)) x, Speaks (skipping _) (Generated.wiring M kept J last Φ x) .empty
end Glaze.Game.OnWire.Bytes

open MoulinUnaided.EngineWire.Bytes in
theorem Ml87.Glaze.Centred.Bytes.met : Glaze.Game.OnWire.Bytes.Met := fun Γ D d R M kept J last Φ x => by
  unfold Glaze.Game.Generated.wiring
  refine speaks_after ((safe_true _).via fun y _ => ?_) fun y => ?_
  · cases y
    exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial, trivial]
  split
  · refine relay_then ((safe_true _).via fun y _ => ?_)
    cases y
    exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial, trivial]
  · trivial
