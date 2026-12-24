import MoulinUnaided.Proof.Whole.Flat.Key
import MoulinUnaided.Whole.Game
open MoulinUnaided.Engine.Shared MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real.Key
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task learning)
open MoulinUnaided.Whole.LatticeCommit (p)
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming bottom HitAt swapped)
open MoulinUnaided.Whole.Committees.Births (all)
open Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Setup} {l : Places} {k : Kit G} {last : Unit → State G → X Bool} (idle : Fin 128 → Party G × Moulin.Engine.Task (eng G))
  (A : Player l k last) (n : ℕ)

def Within (v : Gains) (M : ℕ) (y : ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g, (m.seeded g).chance A ≤
  Draws.seeds g (m.solver.run A) + links A + ExpandA.plusShort (front v M k) (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12)))
    (chains A + k.nb ^ 2 / 2 ^ 512 + Key.below l k.nb last idle (hashless A) n (split v M k) (24 * M + 148) y)
def named (x : Fin 128) (i : ℕ) : ℝ :=
  let K := ProtocolLayer.bound false (all last); let E := Relaxed.coordinated (pulled K Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G)
  let ρ := rules G k.nb; let L := Key.lined l k.nb last idle (hashless A) x i; let C := Key.coinless l k.nb last idle (hashless A) x i
  CrsLayer.trapdoorTerm (but x) sidOf (fun no => (recOf no).run) K ρ L + (trapdoorTerms ν ρ E C - 128 * ν.cover.card / 2 ^ 294 +
    (hidingTerms ν ρ E C - k.nb * 2 ^ (-135 : ℝ))) +
  ∑ c ∈ but x, learning 64 p 6 142 ((bottom (but x) sidOf (fun no => (recOf no).run) K ρ (HitAt ρ veils c) (swapped (but x) c)).run L)
def Close : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g,
  (m.seeded g).chance A ≤ Draws.seeds g (m.solver.run A) + (l.val + 1) * n * (0.83 / 2 ^ 65) + 1 / 2 ^ 380 +
    1.001 * (links A + chains A + (Key.crowd l k.nb last n).chance (hashless A) + ∑ x ∈ lines l, ∑ i ∈ range n, named idle A x i)
def Bound : Prop := Each fun G l k idle => ∀ n,
  Against l k brokenAt (fun A v M => Within idle A n v M ((G.R + G.Rh) / 2 ^ 146 + checks G + hides G)) ∧
  Against l k unfitAt fun A v M => Within idle A n v M (checks G + hides G)
def Figure : Prop := Each fun G l k idle => Sizes.Sized G k → ∀ n,
  (∀ (F : Machine l k brokenAt) e, Capped F e → Close idle F.shadow n) ∧ ∀ (F : Machine l k unfitAt) e, Capped F e → Close idle F.shadow n
def Claims : Prop := Bound ∧ Figure
end MoulinUnaided.Whole.Real.Key
