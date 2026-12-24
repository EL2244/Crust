import MoulinUnaided.Proof.Shared.KeyPlan
import MoulinUnaided.Proof.Shared.KeySpec
import MoulinUnaided.Proof.Whole.Flat.KeySplit
import MoulinUnaided.Whole.Parts.OneLine
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping naming plain four)
open MoulinUnaided.Whole.Committees.Births (all)
open _root_.Common (Gains)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}

abbrev Caller (G : Box.Setup) := Unit → Prog (Ask G) (Reply G) Unit
variable (l : Places) (nb : ℕ) (last : Unit → State G → X Bool) (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (B : Caller G)
  (x : Fin 128) (i : ℕ)
def lined : Caller G := (apart l nb last (idle x) x i).run B
def coinless := (CrsLayer.plain (F := ProtocolLayer.face G) (but x) sidOf (fun no => (recOf no).run) nb).run (lined l nb last idle B x i)
def engine (y : ℝ) : ℝ :=
  let K := Relaxed.coordinated (pulled (ProtocolLayer.bound false (all last)) Store.ring (KeyStore.withTrapdoors (but x))); let ν := naming (but x) (eng G)
  trapdoorTerms ν (rules G nb) K (coinless l nb last idle B x i) + soundnessError nb +
    factor nb * (hidingTerms ν (rules G nb) K (coinless l nb last idle B x i) + y)
def side (u : Gains) (N : ℕ) (y : ℝ) : ℝ := let K := ProtocolLayer.bound false (all last); let L := lined l nb last idle B x i
  (√(engine l nb last idle B x i (y + four (but x) sidOf (fun no => (recOf no).run) K (rules G nb) veils L (1 / Moulin.P ^ 3) u N) +
      (trapdoorTerm (but x) sidOf (fun no => (recOf no).run) K (rules G nb) L + swapping (eng G) nb +
        G.coins * max 0 (u.freshE 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshE 1 (N + 2) (3 * nb) (1 / 2 ^ 512)) +
        (G.coins ^ 2 + 9 * nb ^ 2) / 2 ^ 512)) +
    (G.coins * max 0 (u.freshX 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (N + 2) (3 * nb) (1 / 2 ^ 512)))) ^ 2
def below (n : ℕ) (u : Gains) (N : ℕ) (y : ℝ) : ℝ :=
  (crowd l nb last n).chance B + ∑ x ∈ lines l, ∑ i ∈ range n, side l nb last idle B x i u N y

variable {l last} {k : Committees.Kit G}
def Within (A : Player k (world l k last)) (n : ℕ) (v : Gains) (M : ℕ) (y : ℝ) : Prop :=
  ∀ (ι L : Type) (d : Draws.Marking ι L (Committees.OneWorld.game k (world l k last))) g,
    (d.seeded g).chance A - Draws.seeds g (d.solver.run A) - Committees.OneWorld.links A - coll A ≤
      below l k.nb last idle (hashless A 0) n (ahead v M) (24 * M + 124) y
def KeyWhole : Prop := ∀ G : Box.Setup, G.Ok → Each G fun l k idle => ∀ n,
  Against k (world l k brokenAt) fun v M A => Within idle A n v M ((G.R + G.Rh) / 2 ^ 146 + checks G + hides G)
def KeyStored : Prop := ∀ G : Box.Setup, G.Ok → Each G fun l k idle => ∀ n,
  Against k (world l k unfitAt) fun v M A => Within idle A n v M (checks G + hides G)
def Keys : Prop := KeyWhole ∧ KeyStored
end MoulinUnaided.Whole.Lines.Key
