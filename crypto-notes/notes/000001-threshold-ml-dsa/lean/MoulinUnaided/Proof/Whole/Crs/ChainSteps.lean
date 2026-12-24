import MoulinUnaided.Proof.Whole.Crs.ChainBase
import MoulinUnaided.Proof.Whole.Crs.ChainPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (Near avg)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
def Laws : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A N μ (k : Supply D G),
  atStore D name gate K ρ N A μ (some k) = kept name gate K ρ A (fun _ => False) N μ k
def Hosting : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D (K : Taking F α) ρ anew n N (k : Supply D G), n ≤ N →
  Hosts ρ n k (host K ρ (keeper anew N k)) (·.1.1) (·.2.1)
def Keying : Prop := ∀ (G : Setup) D n, ∀ k ∈ (distM 0 (supply D (upTo (G := G) D n (comKeys 0)))).support, Keyed n k
def Closes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A n N (k : Supply D G),
  G.Ok → ρ.Ok → Keyed n k → n ≤ N → let x (μ) := kept name gate K ρ A (fun _ => False) N μ k
  x pledges ≤ x (loosely n) + G.R * k.1.gap ∧ x (loosely n) ≤ x pledges + G.R * k.1.gap
def Defers : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A n N (k : Supply D G),
  G.Ok → ρ.Ok → Keyed n k → n ≤ N → N ≤ n + 1 →
  kept name gate K ρ A (fun _ => False) N (loosely n) k = kept name gate K ρ A (· = n) N (loosely n) k
def Enters : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A n (k : Supply D G),
  kept name gate K ρ A (· = n) n (loosely n) k ≤ boxed name gate K ρ A n false k
def Boxes : Prop := Each fun G _ _ D name gate K ρ A v M => ∀ n (k : Supply D G),
  Near (boxed name gate K ρ A n false k).toReal (boxed name gate K ρ A n true k).toReal
    (v.freshX 1 (2 * M + 4) 1 (1 / 2 ^ 512)) (v.freshE 1 (2 * M + 4) 1 (1 / 2 ^ 512))
def Exits : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A n, n < G.R →
  avg (distM 0 (supply D (upTo D n (comKeys 0)))) (boxed name gate K ρ A n true) ≤
    avg (distM 0 (supply D (upTo D n (comKeys 0)))) (kept name gate K ρ A (· = n) (n + 1) (loosely n)) + G.R / 2 ^ 512
end MoulinUnaided.Whole.CrsLayer.Chain
