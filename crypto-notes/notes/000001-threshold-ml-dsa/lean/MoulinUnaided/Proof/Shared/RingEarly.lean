import MoulinUnaided.Whole.Parts.Rules
noncomputable section
namespace MoulinUnaided.Whole.Parts.Ring
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.DigestLayer (View)
open Common.Hop (raise)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

inductive Reached : (game k last).σ × Tab (game k last).V → Prop
  | first {r} : r ∈ (lazyT (game k last).ν (raise ((game k last).first ())) fun _ => none).support → Reached (r.1.2, r.2)
  | step {z} (x) {r} : Reached z → r ∈ (lazyT (game k last).ν (raise ((game k last).host x z.1)) z.2).support →
      Reached (r.1.2, r.2)
variable {k last}
def Flagged (s : (game k last).σ) : Prop := s.2.2.2.2.lost ∨ s.2.2.2.1.1.Lost k.A (stack k last)
end MoulinUnaided.Whole.Parts.Ring
