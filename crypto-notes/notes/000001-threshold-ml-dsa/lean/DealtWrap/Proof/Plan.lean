import DealtWrap.Statement
import Gyre.Online.Proof.Plan
/-! # The plan of the proof: the facts on one attempt -/
noncomputable section
namespace DealtWrap
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (Short pass)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- `OneLaw` on masses. -/
def OneMass : Prop := ∀ H A s k mu (x : Shown) (σ : Sig), Short s →
  law (sign (fixedHash H) A s k mu) (x, some σ) =
    .ofReal nu * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) k σ) (some x))
/-- A uniform view passes seldom, if the challenge reads `w₁` alone. -/
def Rare : Prop := ∀ (k : Kind) (A : Mat) (t : Vec 6 Fq) (rule : Vec 6 (ZMod 16) → Fin 256 → ℤ),
  mean (unif View) (fun v => ind (Passes k A t (rule v.1) v)) ≤ .ofReal (19 / 100)
/-- The zero view fails. -/
def ZeroFails : Prop := ∀ (k : Kind) (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ), ¬ Passes k A t c 0
end DealtWrap
