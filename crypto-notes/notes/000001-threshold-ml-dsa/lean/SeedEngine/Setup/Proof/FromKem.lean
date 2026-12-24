import SeedEngine.Setup.Proof.Goals
import GyreHelped.Links.Proof.Kem
/-! The claim for pair keys from a KEM, from its steps. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

theorem fromKem_of (ahead : ∀ (G : Setting) (W : G.Wiring), G.Ok → Ahead W) (marks : ∀ (G : Setting) (W : G.Wiring), G.Ok → Marks W)
    (hybrid : ∀ G : Setting, G.Ok → Hybrid G G.Origin) (strong : ∀ G : Setting, G.Ok → Strong G G.Origin)
    (through : ∀ (G : Setting) (W : G.Wiring), G.Ok → Through W) : FromKem := fun G ok W A q hq => by
  have a := GyreHelped.Links.Kem.provides W.κ G.H G.Slot Slot.host (client A)
  have b := marks G W ok A q hq
  have c := hybrid G ok W.F Prop (inner A) (fun r => r.1 ∨ r.2.Twice) _ (.inl le_rfl)
  have d := strong G ok Prop (inner A) id
  have e : (wiredIdeal W).Pr A = (mean ((G.ideal G.Origin).law (inner A)) fun a => ind (id a)).toReal := by
    rw [Env.Pr, through G W ok Prop A, ← mean_ind_true]; rfl
  rw [ahead G W ok A, e, wiredBound]
  dsimp only [id] at c d ⊢
  push_cast at b ⊢
  linarith

end SeedEngine.Setup.Proof
