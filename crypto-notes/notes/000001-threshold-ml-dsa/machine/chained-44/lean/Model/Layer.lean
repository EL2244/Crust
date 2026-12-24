import Model.Fields
import Model.Lighter.Rows44p
/-! The constants of the layer: row, rounding, wide integers, slots. -/
namespace E2E
open Lean.Grind MM Fields Skel
open Sig (NP sumTo chainVal)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev rowL : Lighter.Row := Lighter.row44p
/-- One rounded share, and the dither of a rounder on its draws G. -/
def roundL (n : Nat) (X e : Int) : Int := Lighter.roundTo (8380417 * (rowL.lam n * X % 16291530649) + e)
def ditherL (f n : Nat) (G : Nat → Int) : Int := chainVal (Lighter.rule (rowL.sq f n)).1 (Lighter.rule (rowL.sq f n)).2 G
/-- The wide integers of the conversion. -/
def wideOf (G : Nat → Int) : Int := chainVal 9 9437184 G
def wideL : Dist Int := (draws gaussLaw 0 10).map wideOf
def cenP (x : FP) : Int := Sig.cmod x.val 16291530649
/-- A root of unity of order 648. Slot k of a is a(om^k). unslot gives a b* from the products of slot k of a and slot -k of b. -/
def om : FP := nat 14924693152
def slotL (k : Nat) (a : Nat → FP) : FP := sumTo 256 fun j => om ^ (k * j) * a j
def laurent (val : Nat → FP) (m : Nat) : FP := (648 : FP)⁻¹ * sumTo 648 fun k => om ^ (k * (648 - m)) * val k
def unslot (val : Nat → FP) : NP FP := .ofCoeffs fun m => laurent val m - laurent val (m + 392)
def toL (a : NP Int) : NP FP := .ofCoeffs fun j => (a.coeff j : FP)
/-- The noise of side s for the word u and the fine part e, also where it is not live. -/
def sideU (u s : Nat) : Nat := if s = 0 then u else 2 ^ 50 - 1 - u
def rawE (u e : Nat) : Int := 2 ^ 27 * ((Lighter.above rowL.F u : Int) - 1) + e
def liveU (u : Nat) : Prop := Lighter.above rowL.F u ≠ 0
instance (u : Nat) : Decidable (liveU u) := by unfold liveU; infer_instance
end E2E
