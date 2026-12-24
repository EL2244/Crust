import Refine.MoulinHelped.Core.Statement.Readings.Shamir
import Refine.MoulinHelped.Proof.Packed.Math.Turns
/-! # Lagrange weights on a list of nodes -/
noncomputable section
namespace Refine.Helped.Pk
open Rust moulin_core
open Finset Refine.Helped
variable {K : Type} [_root_.Field K]

def belowG (ps : List K) (a : ℕ) : K := (((List.range ps.length).filter (· ≠ a)).map fun b => ps.getD a 0 - ps.getD b 0).prod
def denomL (ps : List K) : List K := (List.range ps.length).map fun a => (belowG ps a)⁻¹
def weightG (ps : List K) (a : ℕ) (x : K) : K :=
  (belowG ps a)⁻¹ * (((List.range ps.length).filter (· ≠ a)).map fun b => x - ps.getD b 0).prod
def tableL (listed : List ℕ) (at' : List K) (f : ℕ) : List K := let c := listed.length; let w := at'.length
  (List.range (c * c * w)).map fun x => let g := x / w / c; let j := x / w % c; let s := x % w
    if turnPlace c j g < f then 0 else
      weightG (at' ++ ((listed.rotate g).take f).map (Nat.cast : ℕ → K)) s ((listed.getD j 0 : ℕ) : K)
def pointsL (tab : List K) (c w f place first : ℕ) (vals : List K) : List K :=
  ((List.range (vals.length / w)).filter fun i => f ≤ turnPlace c place (first + i)).map fun i =>
    weighL ((vals.drop (w * i)).take w) ((tab.drop (w * (c * ((first + i) % c) + place))).take w)

end Refine.Helped.Pk
