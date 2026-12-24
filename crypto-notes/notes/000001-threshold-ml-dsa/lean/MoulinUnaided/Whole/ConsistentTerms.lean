import MoulinUnaided.Proof.Whole.Flat.Key
import MoulinUnaided.Whole.ConsistentLines
/-! # Consistency of keys and stored shares in one game, with no cap on the patterns of corrupt places
This module defines the terms of the bound for each adversary `B`, and the sum `below` of those terms. Each term
belongs to the part of the proof indexed by the place `x` of the first honest party (i_0) and by an index `z`.
`KeyWhole` states consistency of keys for the win `brokenAt`. `KeyStored` states a weaker claim for the win `unfitAt`,
on stored shares that no party has reported. In both wins, each key generation or resharing of the real game counts.
For each marking of draws, each claim subtracts three things from the chance of a win. These are the term of the
seeded draws for the solver, the term of the channels, and the term of collisions, and each is subtracted once. The
solvers' advantages stay as terms. The game does not model corruption or leaks chosen over time. -/
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping naming plain four watch)
open MoulinUnaided.Whole.Lines.Key (Caller)
open _root_.Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}

variable (l : Places) (nb : ℕ) (last : Unit → State G → X Bool) (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (B : Caller G)
  (x z : Fin 128)
/-- The adversary for the part of the proof indexed by `x` and `z`. It runs `B` through `apart` with the idle task `idle
x`, and then runs the result through `watch` at index `z`. -/
def lined := (watch (ProtocolLayer.face G) z).run ((apart l nb last (idle x) x z).run B)
/-- The adversary `lined` after the transformation `plain` at `but x`, with `sidOf` and `recOf` as arguments. The engine
term and the bound for the part (`x`, `z`) use this adversary. -/
def coinless := (CrsLayer.plain (F := ProtocolLayer.face G) (but x) sidOf (fun no => (recOf no).run) nb).run (lined l nb last idle B x z)
def engine (y : ℝ) : ℝ :=
  let K := Relaxed.coordinated (pulled (ProtocolLayer.bound false (spare last)) Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G)
  trapdoorTerms ν (rules G nb) K (coinless l nb last idle B x z) + soundnessError nb +
    factor nb * (hidingTerms ν (rules G nb) K (coinless l nb last idle B x z) + y)
def side (u : Gains) (N : ℕ) (y : ℝ) : ℝ := let K := ProtocolLayer.bound false (spare last); let L := lined l nb last idle B x z
  (√(engine l nb last idle B x z (y + four (but x) sidOf (fun no => (recOf no).run) K (rules G nb) veils L (1 / Moulin.P ^ 3) u N) +
      (trapdoorTerm (but x) sidOf (fun no => (recOf no).run) K (rules G nb) L + swapping (eng G) nb +
        G.coins * max 0 (u.freshE 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshE 1 (N + 2) (3 * nb) (1 / 2 ^ 512)) +
        (G.coins ^ 2 + 9 * nb ^ 2) / 2 ^ 512)) +
    (G.coins * max 0 (u.freshX 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (N + 2) (3 * nb) (1 / 2 ^ 512)))) ^ 2
def below (u : Gains) (N : ℕ) (y : ℝ) : ℝ := ∑ x ∈ lines l, ∑ z, side l nb last idle B x z u N y

variable {l last} {k : Committees.Kit G}
def Within (A : Player k (world l k last)) (v : Gains) (M : ℕ) (y : ℝ) : Prop :=
  ∀ (ι L : Type) (d : Draws.Marking ι L (Committees.OneWorld.game k (world l k last))) g,
    (d.seeded g).chance A - Draws.seeds g (d.solver.run A) - Committees.OneWorld.links A - coll A ≤
      below l k.nb last idle (hashless A 0) (ahead v M) (48 * M + 252) y
def KeyWhole : Prop := ∀ G : Box.Setup, G.Ok → Each G fun l k idle =>
  Against k (world l k brokenAt) fun v M A => Within idle A v M ((G.R + G.Rh) / 2 ^ 146 + checks G + hides G)
def KeyStored : Prop := ∀ G : Box.Setup, G.Ok → Each G fun l k idle =>
  Against k (world l k unfitAt) fun v M A => Within idle A v M (checks G + hides G)
def Keys : Prop := KeyWhole ∧ KeyStored
end MoulinUnaided.Whole.Lines.KeyPairs
