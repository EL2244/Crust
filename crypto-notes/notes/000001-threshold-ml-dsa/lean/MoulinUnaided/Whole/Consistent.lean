import MoulinUnaided.Whole.ConsistentTerms
import MoulinUnaided.Whole.Game
/-! # Consistency of keys and stored shares, with a figure of named terms

This module states claim (K) on the layers of the signing game, with no cap on the patterns of corrupt parties. It
also states a weaker claim on stored shares that no party has reported. It then gives a figure for capped machines on
setups that meet the size conditions. The figure bounds the chance of a win by four parts. The first is a seed term on
the solver's run. The second is a fixed term. The third is the channel and chain terms. The fourth is terms that name
hard problems, including module-LWE. The adversary's output is empty. The solver is left abstract and no concrete one
is given. The solvers' advantages stay as terms. The game makes no claim on corruption or leaks chosen over time. -/
open MoulinUnaided.Engine.Shared MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real.KeyPairs
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task learning)
open MoulinUnaided.Whole.LatticeCommit (p)
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming bottom HitAt swapped)
open MoulinUnaided.Whole.Lines.KeyPairs (spare)
open Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Setup} {l : Places} {k : Kit G} {last : Unit → State G → X Bool} (idle : Fin 128 → Party G × Moulin.Engine.Task (eng G))
  (A : Player l k last)

def Within (v : Gains) (M : ℕ) (y : ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g, (m.seeded g).chance A ≤
  Draws.seeds g (m.solver.run A) + links A + ExpandA.plusShort (front v M k) (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12)))
    (chains A + k.nb ^ 2 / 2 ^ 512 + KeyPairs.below l k.nb last idle (hashless A) (split v M k) (48 * M + 300) y)
/-- The terms that name a hard problem, for keys whose first honest party stands at place `x`, at index `z`. They are the
trapdoor term of the lattice commitment, the engine's trapdoor term less `128` times the number of cover rows over
`2^294`, and the hiding term less `k.nb · 2^-135`. They also include one module-LWE term for each `c` in `but x`. -/
def named (x z : Fin 128) : ℝ :=
  let K := ProtocolLayer.bound false (spare last); let E := Relaxed.coordinated (pulled K Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G)
  let ρ := rules G k.nb; let L := KeyPairs.lined l k.nb last idle (hashless A) x z; let C := KeyPairs.coinless l k.nb last idle (hashless A) x z
  CrsLayer.trapdoorTerm (but x) sidOf (fun no => (recOf no).run) K ρ L + (trapdoorTerms ν ρ E C - 128 * ν.cover.card / 2 ^ 294 +
    (hidingTerms ν ρ E C - k.nb * 2 ^ (-135 : ℝ))) +
  ∑ c ∈ but x, learning 64 p 6 142 ((bottom (but x) sidOf (fun no => (recOf no).run) K ρ (HitAt ρ veils c) (swapped (but x) c)).run L)
/-- For each marking `m` and each `g`, the adversary `A` wins with chance at most the sum of three parts. The first is the
seed term of `g` on the solver's run. The second is `(l + 1) · 128 · 0.83 · 2^-65`. The third is `1.001` times the sum
of `links A`, `chains A`, and `named` over all places `x` in `lines l` and all indices `z`. -/
def Close : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g,
  (m.seeded g).chance A ≤ Draws.seeds g (m.solver.run A) + (l.val + 1) * 128 * (0.83 / 2 ^ 65) +
    1.001 * (links A + chains A + ∑ x ∈ lines l, ∑ z, named idle A x z)
def Bound : Prop := Each fun G l k idle =>
  Against l k brokenAt (fun A v M => Within idle A v M ((G.R + G.Rh) / 2 ^ 146 + checks G + hides G)) ∧
  Against l k unfitAt fun A v M => Within idle A v M (checks G + hides G)
/-- For every setup that satisfies `Sized`, the bound `Close` holds for the shadow of every capped machine, both when the
win is `brokenAt` and when the win is `unfitAt`. -/
def Figure : Prop := Each fun G l k idle => Sizes.Sized G k →
  (∀ (F : Machine l k brokenAt) e, Capped F e → Close idle F.shadow) ∧ ∀ (F : Machine l k unfitAt) e, Capped F e → Close idle F.shadow
def Claims : Prop := Bound ∧ Figure
end MoulinUnaided.Whole.Real.KeyPairs
