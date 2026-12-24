import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.Lines
import Moulin.Proof.Signer.Whole.Plus
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable (O : Table)

def Good : Prop := ∀ (r : Dig) (φ : Vec 5 Fq) (a b : Fin 21 → Fq), φ ≠ 0 → avg (unif Omega) (fun ω =>
  if ∀ l, weighed (O (.tie r ω)) φ l = a l ∨ weighed (O (.tie r ω)) φ l = b l then 1 else 0) ≤ 3 / 2 ^ 148

def Rarely : Prop := ∀ (p : X Bool) (d : ℝ≥0∞), (∀ O, Good O → fixed O p true ≤ d) →
  lazy Ora.law p (fun _ => none) true ≤ d + 1 / 2 ^ 148
end Moulin.Proof.Up
