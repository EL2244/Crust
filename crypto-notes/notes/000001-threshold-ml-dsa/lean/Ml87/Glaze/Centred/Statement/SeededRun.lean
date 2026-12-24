import Ml87.Glaze.Centred.Statement.Seeds
import Ml87.Glaze.Centred.Statement.Runs
-- A copy of `Glaze.Centred.Statement.SeededRun` at the constants of ML-DSA-87.
/-! # The centred row: an honest run from one secret

The network of `SignsAfter` runs against parties that read the values of key generation from one secret. No party is corrupt. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
variable {Γ : Setting} {α : Type} {π : Coined} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop}

/-- A move against `scheme₅`, made against `scheme₀`. -/
def moved₀ : (x : Move (scheme₅ π.toPrimitives D test)) → Prog (Move (scheme₀ π D test)) Move.Reply x.Reply
  | .oracle z => call (Q := Move (scheme₀ π D test)) (.oracle (.inl z))
  | .step i run x => call (Q := Move (scheme₀ π D test)) (.step i run x)
  | .ideal c x => call (Q := Move (scheme₀ π D test)) (.ideal c x)
  | .corrupt _ => pure none
/-- A network that holds the state of no party, with its moves carried over. -/
def carried₀ (A : Adversary (scheme₅ π.toPrimitives D test) α) : Adversary (scheme₀ π D test) α := fun _ => (A ((), fun _ => none)).via moved₀
/-- **A key from one secret signs on a centred row**, with a positive chance, in the setting of `SignsAfter`. -/
def SignsFromSeeds : Prop := ∀ ρ ∈ rows, ρ.fixed → ∀ L : Listing ρ, let Γ := L.setting ρ.cut; let D := Draws.exact Γ.Δ Γ.R
  ∀ (π : Coined) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] R₀ Qa Qs Qr kept (J : Job Γ) last, Sure π.toPrimitives → 0 < apartRate π.toPrimitives ρ.N → 0 < R₀ →
  (Γ.row J.B.row).Centred → Passable kept J.B.file → J.Fits Qa Qs → 0 < J.B.blocks → #J.S ≤ Qr → last ∈ J.S →
  0 < (model₀ π D ρ.passes R₀ Qa Qs Qr).adv (.random laws₀) ∅ (fun y _ => y.2.2.elim (pure False)
    ((scheme₀ π D ρ.passes).verify () (Public.pk ((y.1.rho, y.2.1), y.1.t)) J.M)) (carried₀ (signingAfter kept J last))

end Glaze.Game.Generated
