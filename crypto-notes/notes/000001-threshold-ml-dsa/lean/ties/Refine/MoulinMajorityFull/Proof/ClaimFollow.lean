import Refine.MoulinMajorityFull.Proof.ClaimSpec
/-! # What it means that the code follows the game beside it

A game beside the code is fed with the code's randomness. At a table, the hosts' seeds give its first state, and the
three fresh values of a move give its step, which also lists the points of the oracles that it asked. A message meets
a stop if a fresh value is all zero, if its step asked a point that Bad marks (Proof.ClaimBad), or if it asked a point
of the hash whose value another point has, asked at this message, at an earlier one or at the first step. Collisions
matter since the code keeps approvals under their hash. An oracle call meets no stop, since code and game both give
the table's value. Two hosts with one public key stop the play at its start, and Keeps then asks for no relation. The
claims use the fed game besideFedCombined of Proof.ClaimFedCombined. This module names no translated type. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- A game beside the code, fed at a table. Its steps are distributions, since the seeds and the fresh values leave some
draws free, such as coins that the game's ML-KEM draws and does not read. -/
structure Fed (G : Setup) (α : Type) where
  /-- The states of the game. -/
  (σ : Type)
  /-- The first step on the hosts' seeds, which gives a state and the points asked. -/
  (first : Tables → (Party G → Dig) → PMF (σ × List Point))
  /-- The step on a move and three fresh values, which gives the reply, the next state and the points asked. -/
  (step : Tables → (x : Move G) → (Fin 3 → Sixty) → σ → PMF (x.Reply × σ × List Point))
  /-- The game's event at the end. -/
  (won : Tables → α → σ → Prop)

/-- The value at a point of the hash, and none at other points. -/
def hashVal (g : Tables) : Point → Option Dig
  | .inr (.hash y) => some (g.fn (.hash y))
  | _ => none
/-- A point of the hash that is asked now has the value of another point of the hash, asked now or before. -/
def Collides (g : Tables) (hist asked : List Point) : Prop :=
  ∃ z ∈ asked, ∃ z' ∈ hist ++ asked, z ≠ z' ∧ (hashVal g z).isSome ∧ hashVal g z = hashVal g z'
/-- The move x is a message, and one of its three fresh values is all zero, read or not, or its step asked a bad point or
a colliding one. hist lists the points that the first step and the earlier messages asked. -/
def Stop (g : Tables) (x : Move G) (u : Fin 3 → Sixty) (hist asked : List Point) : Prop :=
  x.isOra = false ∧ ((∃ i, u i = 0) ∨ (∃ z ∈ asked, Bad g z) ∨ Collides g hist asked)
/-- The list of points after the move x. A message adds the points that it asked, and an oracle call adds none. -/
def Move.keep (x : Move G) (hist asked : List Point) : List Point := if x.isOra then hist else hist ++ asked

/-- The program follows the fed game B for up to M messages: at each drawn table some relation between world and game
holds after the first step, unless two host keys clash. From related states an oracle call, or a message while fewer
than M have come, meets a stop or gives one reply on both sides and keeps the relation, for each result that the step
of B can give. A related world is not broken, and there the verdict win implies the event of B. -/
def Keeps (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (M : ℕ) (B : Fed G α)
    (win : (g : Tables) → α → World P g → Prop) : Prop :=
  ∀ d, ∃ Rel : ℕ → World P (Tables.of k r d) → B.σ → List Point → Prop,
    (∀ s, ¬ Clash k s → ∀ t ∈ (B.first (Tables.of k r d) s).support,
      Rel 0 { pk := fun j => (k.K.gen (s j)).1, seeds := s } t.1 t.2) ∧
    (∀ x n w t hist u, Rel n w t hist → (x.isOra = false → n < M) → ∀ res ∈ (B.step (Tables.of k r d) x u t).support,
      ¬ Stop (Tables.of k r d) x u hist res.2.2 → (World.move k N P (Tables.of k r d) u x w).1 = res.1 ∧
        Rel (n + (!x.isOra).toNat) (World.move k N P (Tables.of k r d) u x w).2 res.2.1 (x.keep hist res.2.2)) ∧
    (∀ n w t hist, Rel n w t hist → w.broke = false) ∧
    ∀ a n w t hist, Rel n w t hist → win (Tables.of k r d) a w → B.won (Tables.of k r d) a t
def Fed.host (B : Fed G α) (g : Tables) (x : Move G) (t : B.σ × Bool × List Point) :
    PMF (x.Reply × B.σ × Bool × List Point) :=
  (PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u =>
    (B.step g x u t.1).map fun r => (r.1, r.2.1, t.2.1 || decide (Stop g x u t.2.2 r.2.2), x.keep t.2.2 r.2.2)
def Fed.play (B : Fed G α) (k : Kit G) (g : Tables) (A : Attacker G α) : PMF (α × B.σ × Bool) :=
  (PMF.uniformOfFintype (Party G → Dig)).bind fun s =>
    (B.first g s).bind fun t => (distOn (B.host g) (A fun j => (k.K.gen (s j)).1) (t.1, decide (Clash k s), t.2)).map
      fun e => (e.1, e.2.1, e.2.2.1)
end Refine.MoulinMajorityFull
