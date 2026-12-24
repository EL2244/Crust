import MoulinUnaided.Proof.Whole.Committees.PathGateSpec
open Common.Hop MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Play
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Committees.Wit
open Moulin.Engine (Task Piece)
open MoulinUnaided.Whole.Pairwise (Wide)
open MoulinUnaided.Whole.Pairwise.OnHosts (Host Slot Drawn)
open MoulinUnaided.Whole.DigestLayer (Turn)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross wide)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (s : Split G) (k : Kit G) (last : α → State G → X Bool)

abbrev whole := game k (world s k last)
abbrev Spot := (whole s k last).σ × Tab (whole s k last).V
variable {s k last}
def Moves (z : Spot s k last) (x : Call k (world s k last)) (r : x.Reply) (z' : Spot s k last) : Prop :=
  ((r, z'.1), z'.2) ∈ (lazyT (whole s k last).ν (raise ((whole s k last).host x z.1)) z.2).support
def Opens (d : Pairwise.OnHosts.Drawn k.N) (b : Bytes) (ρ : ℕ) (z : Spot s k last) : Prop := ∃ i, ∃ z₀ : Spot s k last,
  ((i, z₀.1), z₀.2) ∈ (lazyT (whole s k last).ν (raise ((whole s k last).first ())) fun _ => none).support ∧
  z₀.1.2.1 = d ∧ Moves z₀ (.take b) (some ρ) z

def Honest (k : Kit G) (d : Pairwise.OnHosts.Drawn k.N) (b : Bytes) (r : Committee) : Prop := Primed k d b r ∧ (r.shape d.pk).C = ∅
def Pairs (k : Kit G) (r : Committee) : Prop := r.t = 2 ∧ r.size + 2 ≤ k.nb ∧ 1 ≤ G.B ∧ 1 ≤ G.N
end MoulinUnaided.Whole.Committees.Play
