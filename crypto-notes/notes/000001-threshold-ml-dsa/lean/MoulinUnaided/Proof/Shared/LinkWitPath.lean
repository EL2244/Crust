import MoulinUnaided.Proof.Shared.Ring
import MoulinUnaided.Proof.Shared.RingEarly
import MoulinUnaided.Proof.Whole.Channels.LateRing
open Moulin.Proof.Box MoulinUnaided.Whole.Parts.Ring
noncomputable section
namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Parts.Ring
open Moulin.Proof.Ring (Agree)
open Moulin.Engine (Task Piece)
open MoulinUnaided.Whole.DigestLayer (Turn)
open MoulinUnaided.Whole.Pairwise (Title)
open MoulinUnaided.Whole.KeyStore (Covered)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

inductive Follows : (game k last).σ × Tab (game k last).V → (game k last).σ × Tab (game k last).V → Prop
  | refl (z) : Follows z z
  | step {z z'} (x) {r} : Follows z z' → r ∈ (lazyT (game k last).ν (Hop.raise ((game k last).host x z'.1)) z'.2).support →
      Follows z (r.1.2, r.2)
variable {k last}
abbrev expand (key : StoredShare) : (game k last).Z := Sum.inl (Sum.inl (Ora.a key.rho))
abbrev block (s : Option Piece) : (game k last).Z := Sum.inl (Sum.inr (Sum.inr s))
abbrev ledger (s : (game k last).σ) := s.2.2.2.1.2.1.1
def Stores (z : (game k last).σ × Tab (game k last).V) (key : StoredShare) : Prop :=
  ¬ Flagged z.1 ∧ key.run ∈ (Ring.inner z.1).fair ∧ Many G key ∧
  (∀ j ∈ G.on key.home \ G.C, (j, key) ∈ (Ring.inner z.1).stored ∧ (j, key) ∈ (Ring.inner z.1).reports) ∧
  Agree z.1.2.1 z.1.2.2.2.2 key ∧ ∃ A, z.2 (expand key) = some A ∧ ∀ O : (y : Ora) → y.Ans, O (.a key.rho) = A →
    fixed O (brokenAt () (Ring.inner z.1)) = PMF.pure false ∧ fixed O (unfitAt () (Ring.inner z.1)) = PMF.pure false
def Strung (z : (game k last).σ × Tab (game k last).V) (key : StoredShare) (s : Piece) : Prop :=
  ∃ n c, (ledger z.1).gates[key.run]? = some (some (key.home, s, n)) ∧ (ledger z.1).totals.lookup c = some s
end MoulinUnaided.Whole.Parts.Link.Wit
