import MoulinUnaided.Whole.Parts.KitOk
import MoulinUnaided.Whole.Protocol
/-! # One split of the game by the place of the first honest party

A split divides the game into parts. Each part has a set D of places, and each key
generation goes to at most one part. The split `every` has 128 parts, one for each
place of the first honest party i_0. The part for a place x has all places but x
in D. `Covers` says two things about this split. Each committee with an honest
party has its key generation taken by some part. Each part takes resharing to each
committee. `Kit.Ok` is the condition on the kit. `Against` is the form in which a
claim is made against three kinds of adversaries that send at most M messages:
those whose gains on oracles are bounded, programs with q calls, and quantum
adversaries. -/
open MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees.OneWorld
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.DigestLayer (Splits)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store Covered)
open MoulinUnaided.Whole.CrsLayer (upper swapping naming)
open Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

structure Split (G : Setup) where (n : ℕ) (D : Fin (n + 1) → Finset (Fin 256)) (route : ℕ → ℕ → Option (Fin (n + 1)))
/-- Take the first honest party i_0 of committee `ρ`. Its place is the point of i_0 minus one, modulo 128. The subtraction
is on natural numbers, so a point of 0 gives 0. The place is 0 if the committee has no honest party. -/
def spot (G : Setup) (ρ : ℕ) : Fin 128 := (lead (G.on ρ)).elim 0 fun h => .ofNat 128 (G.point h - 1)
def every (G : Setup) : Split G := ⟨127, fun x => univ.erase (x.castLE (by decide)), fun _ ρ => some (spot G ρ)⟩
def Covers : Prop := ∀ (G : Setup), G.Ok → let s := every G
  (∀ i ρ, (G.on ρ \ G.C).Nonempty → ∃ x ∈ s.route i ρ, KeyStore.Covered (G := eng G) (s.D x) false ρ) ∧
  ∀ x ρ, KeyStore.Covered (G := eng G) (s.D x) true ρ

variable (s : Split G) (k : Kit G) (last : α → State G → X Bool)
/-- The type of the replies to the adversary's calls in the game for the setup `G`. -/
abbrev Reply (G : Setup) := LatticeCommit.Reply (F := upper (ProtocolLayer.face G))
def Kit.Ok : Prop := k.Fine ∧ ∀ p, Splits (k.A p) (stack ∅ broken k.pk)

variable {s k last}

def Against {σ₀ Q : Type} {R : Q → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀) (claim : Gains → ℕ → Player k Φ → Prop) : Prop :=
  (∀ A v M, v.Bounds (isOra k Φ) A → Sends (isOra k Φ) A M → claim v M A) ∧
  (∀ A q M, (∀ i, Law.Calls (isOra k Φ) (A i) q) → Sends (isOra k Φ) A M → claim (Gains.counted q) M A) ∧
  ∀ (A : Quantum.Attacker (Input k) _ _ α) q d h M,
    A.Caps (isOra k Φ) 1 q d h → Sends (isOra k Φ) A.shadow M → claim (Gains.quantum q d h) M A.shadow
end MoulinUnaided.Whole.Committees.OneWorld
