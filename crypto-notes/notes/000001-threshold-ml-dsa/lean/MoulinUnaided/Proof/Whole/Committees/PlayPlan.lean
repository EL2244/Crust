import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.WitMoreBall
import MoulinUnaided.Proof.EngineWitness.PathCells
import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredKey
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredRound
open MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
open Classical Finset MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Task Common Point Val Piece)
open MoulinUnaided.Whole.Pairwise (Drawn Slot Wide)
open MoulinUnaided.Whole.DigestLayer (Started named)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open MoulinUnaided.Whole.PadLayer (vec)
variable {G : Setup} (k : Kit G) (ρ₀ : ℕ) (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N)

structure Fair : Prop where
  ok : G.Ok
  task : (task (G := G) ρ₀).Ok
  apart : Disjoint (G.on ρ₀) G.C
  caps : 0 < G.R ∧ 0 < G.coins ∧ #(G.on ρ₀) ≤ k.nb ∧ ∀ i j, 0 < k.N.cap i j
  key : ∀ a, k.K.key (dr.pk a)
  ct : ∀ s, k.K.ct (dr.table s).1 ∧ k.K.dec (dr.sk (k.N.host s.receiver)) (dr.table s).1 = (dr.table s).2
variable (OG : Point (E G) → Val (E G))
def Keeps [Unfixed] (z : (W G).K.σ) (X : Board k) (key : StoredShare) : Prop := let s := strOf Wit.cells G
  Goes 0 dr table49 OG s (zero 0) (empty k) z X ∧ (∃ sl cs L, Beyond k ρ₀ dr sl cs L X) ∧
  ∃ s₀, Wrote ρ₀ table49 s₀ (inside z) key Wit.key1 ∧ s₀.stored = [] ∧ s₀.reports = [] ∧ 0 ∈ s₀.fair
def KeyPath [Unfixed] : Prop := ∀ (G : Setup) (k : Kit G) ρ₀ (w : Party G → MoulinUnaided.Whole.Pairwise.Wide)
  (m : Slot k.N → MoulinUnaided.Whole.Pairwise.Block), let dr := Drawn.of k.K w m
  Fair k ρ₀ dr → ∃ OG z X key, Keeps k ρ₀ dr OG z X key
end Moulin.Proof.Late.Wit.Few
