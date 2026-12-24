import Gyre.Own.Proof
import Refine.Gyre.Statement.Standard
/-! # The bound on the code, with short masks at their own width

The terms for MLWE in `standardBound` are advantages against the masks' own instance. The other bounds on the code name
`Online.toMlwe` in its own world, where `Gyre.Own.Terms` applies as it stands. -/
noncomputable section
namespace Refine.Gyre
open Common Classical
open _root_.Gyre _root_.Gyre.Party
open _root_.Gyre.Online (play simulated view Passes failing attempt)
open Fips204 (real)
open Mldsa (used)

/-- `solver` with the sample read at the masks' width. -/
def ownSolver (p : Engine.Setup) (κ : Fixed) (enc₀ : Keyed.Text p (Bridge.prims κ).bare → Bytes) (𝒜 : Attacker) (g N τ : ℕ) :
    Rho × Mat → Vec 6 Fq → Prog Empty (fun _ => Unit) Prop :=
  Own.toMasks (.plain H E) false used.tries (online p κ enc₀ 𝒜 g N) τ
/-- The two solvers have the same advantage, each at its own instance. -/
def OwnWidth : Prop := ∀ (p : Engine.Setup) (κ : Fixed) enc₀ (𝒜 : Attacker) (g N τ : ℕ),
  (Fips204.Fixed.plain real used).mlwe65 (solver p κ enc₀ 𝒜 g N τ) =
    (Fips204.Fixed.plain real used).mlwe Own.width (ownSolver p κ enc₀ 𝒜 g N τ)
theorem across (H H' : Bytes → Out) (E E' : Rho → Mat) (L : ℕ) (B : Online.Forger (.plain H E)) (τ : ℕ) :
    (World.plain H' E').mlwe65 (Online.toMlwe (.plain H E) false L B τ) =
      (World.plain H' E').mlwe Own.width (Own.toMasks (.plain H E) false L B τ) :=
  let V := World.plain H E
  Own.widened (.plain H' E') fun a s b => play V false B a s fun j d m mu =>
    if j < τ then simulated V.hash L a.2 (image a.2 s) (Common.Stock.sign V.hash 55 L a s m) mu
    else if j = τ then do
      let (v, _, c) ← view V.hash a.2 s b d mu
      pure ((← if Passes (image a.2 s) c v then failing V.hash (image a.2 s) mu 127 else pure v, none), none)
    else attempt V.hash a.2 s d mu
theorem ownWidth : OwnWidth := fun p κ enc₀ 𝒜 g N τ => by
  unfold solver ownSolver Fips204.Fixed.plain
  exact across _ _ _ _ _ _ τ
end Refine.Gyre
