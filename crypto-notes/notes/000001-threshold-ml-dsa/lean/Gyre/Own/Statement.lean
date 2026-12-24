import Gyre.Online.Released.Statement
import Gyre.Engine.Statement.Strong
import Gyre.Adaptive.Statement
import Gyre.Standard.Statement
/-! # Short masks at their own width

The bounds for short masks pay one term of ML-DSA-65's own MLWE instance for each attempt, through a solver that first adds multiples
of nine to its sample. The solvers below leave that step out and read a sample of the masks themselves, uniform on 576 and on 18 values.
Their advantages are the same numbers, so each bound also holds with decision MLWE at the masks' width, a problem at another
distribution. `Terms` says so for every forger and every world, and so serves each claim that names `Online.toMlwe` or
`Online.Released.toSearch`. The other claims write the result out for the main bounds on ideal links. -/
noncomputable section
namespace Gyre.Own
open Common Classical Gyre.Online
open Finset hiding image
open scoped BigOperators

/-- The pair `(m, -m')`: uniform on `[-288, 287]` and on `[-8, 9]`. -/
def width : PMF Pair := do pure (← boxInt 5 (-288) 575, ← boxInt 6 (-8) 17)
variable (W : World)
/-- `Online.toMlwe` with the sample read as it is. -/
def toMasks (strong : Bool) (L : ℕ) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  let t := image a.2 s
  play W strong B a s fun j d m mu =>
    if j < τ then simulated W.hash L a.2 t (Stock.sign W.hash 55 L a s m) mu
    else if j = τ then do
      let (v, _, c) ← view W.hash a.2 s b d mu
      pure ((← if Passes t c v then failing W.hash t mu 127 else pure v, none), none)
    else attempt W.hash a.2 s d mu
/-- `Online.Released.toSearch` with the sample read as it is. -/
def toSearch (B : Released.Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  let ((_, σ), es) ← Released.run W B a s fun j d mu =>
    if j = τ then (fun x => ((x.1, none), none)) <$> view W.hash a.2 s b d mu else attempt W.hash a.2 s d mu
  pure (∃ x ∈ es[τ]?, ¬ x.opened ∧ Released.Near a.2 b (Released.implied x.shown.1 σ.z))

/-- A sample at this width is what a rejected attempt reads of its masks. -/
def Reads : Prop := ∀ A : Mat, width.map (image A) = masks.map (maskSample A)
/-- Each term at ML-DSA-65's instance equals a term at the masks' width. -/
def Terms : Prop := ∀ W : World,
  (∀ strong L (B : Forger W) τ, W.mlwe65 (toMlwe W strong L B τ) = W.mlwe width (toMasks W strong L B τ)) ∧
  ∀ (B : Released.Forger W) τ, W.mlwe65 (Released.toSearch W B τ) = W.mlwe width (toSearch W B τ)
/-- The right side of the ordinary bounds but for luck, for the forgers `B g` of the online game. -/
def below (H : Bytes → Out) (E : Rho → Mat) (NG N L : ℕ) (B : ℕ → Forger (.plain H E)) : ℝ :=
  let W := World.plain H E
  ∑ g ∈ range NG, (W.euf65 true L (toStock W L (B g)) + ∑ τ ∈ range N, W.mlwe width (toMasks W false L (B g) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299)
/-- `Gyre.Engine.Unforgeable` at the masks' width. -/
def Static : Prop := ∀ (p : Engine.Setup) H E (𝒜 : Engine.Adversary p) (NG N qG a L : ℕ), p.Ok → Engine.Bounded 𝒜 qG a → 6 ≤ L →
  (World.plain H E).Pr (Engine.game Engine.gyre H E NG N 𝒜) ≤
    below H E NG N L (fun g => Engine.toOnline H E g N 𝒜) + (qG + p.N * a) * Engine.luck p
/-- `Gyre.Engine.Strong.Unforgeable` at the masks' width. -/
def Strong : Prop := ∀ (p : Engine.Setup) H E (𝒜 : Engine.Adversary p) (NG N qG a L : ℕ), p.Ok → Engine.Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Engine.Strong.game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (let B := Engine.Strong.toReleased H E g N 𝒜
      W.suf65 true L (toStock W L (Released.toOnline W B)) +
      ∑ τ ∈ range N, (W.mlwe width (toMasks W true L (Released.toOnline W B) τ) + W.mlwe width (toSearch W B τ))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) +
    (qG + p.N * a) * Engine.luck p
/-- `Gyre.Reshare.Unforgeable` at the masks' width. -/
def Resharing : Prop := ∀ (p : Engine.Setup) H E (𝒜 : Reshare.Adversary p) (NG N qG a L : ℕ), Reshare.Bounded 𝒜 qG a → 6 ≤ L →
  (World.plain H E).Pr (Reshare.game Engine.gyre H E NG N 𝒜) ≤
    below H E NG N L (fun g => Reshare.toOnline H E g N 𝒜) + (qG + p.T * a) * Reshare.luck p
/-- `Gyre.Adaptive.Unforgeable` at the masks' width. -/
def Falls : Prop := ∀ (p : Engine.Setup) H E (𝒜 : Adaptive.Adversary p) (NG N qG a L : ℕ), p.Ok → p.C = ∅ →
  Adaptive.Bounded 𝒜 qG a → 6 ≤ L → (World.plain H E).Pr (Adaptive.game Engine.gyre H E NG N 𝒜) ≤
    below H E NG N L (fun g => Adaptive.toOnline H E g N 𝒜) + (qG + p.N * a) * Engine.luck p
/-- `Gyre.Standard.Short` at the masks' width. -/
def ToStandard : Prop := ∀ (p : Engine.Setup) X b (𝒜 : Standard.Attacker p) (NG N qG a n : ℕ) pre S,
  Standard.Bounded 𝒜 qG a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := Fips204.Fixed.plain X b
  let B g := Reshare.toOnline X.out (Fips204.matrixOf X.G b) g N (Standard.decoded 𝒜)
  W.Pr (Standard.game X b Engine.gyre Standard.approved NG N 𝒜) ≤
    ∑ g ∈ range NG, (Standard.forging X b pre S n false (toStock W b.tries (B g)) N +
      ∑ τ ∈ range N, W.mlwe width (toMasks W false b.tries (B g) τ)) + NG * Standard.shortLoss X b N + (qG + p.T * a) * Reshare.luck p
end Gyre.Own
