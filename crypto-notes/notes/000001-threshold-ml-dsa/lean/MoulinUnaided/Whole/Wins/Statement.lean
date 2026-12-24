import MoulinUnaided.Witness.WholePaths
import MoulinUnaided.Whole.Leak
/-! # The goals of the whole game can be met

After the path that stores a key, an adversary names a preimage of the key or the share of an honest party, and the game's own verdict
accepts it. No flag that counts as a win is set. The path uses chosen oracle values, with H free at the inputs of the PRF and of J of ML-KEM, and a committee with no corrupt party, and it says nothing
on how often. It runs in the game below the layers for coins, no forged signature is played, and the caps of the bounds are not shown on it.
`Parts.Sizes.Path.Met` meets the premises with a toy encapsulation scheme. -/
open Common.ExpandA Common.Hop Moulin.Proof MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Sizes.Path (settled)
open MoulinUnaided.Whole.Committees.Play (Honest)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)

/-- The whole game, where a win counts only if no flag is set. -/
def unflagged : Game (Input k.base) (Reply l k last) α :=
  { game l k last with last := fun a z => (· && decide (Unflagged z)) <$> (game l k last).last a z }
/-- **The verdicts of `Unforgeable` and `Secret` accept a preimage of the key and a share.** -/
def Wins : Prop := ∃ u, ∀ H, ∃ t, Holds t H u ∧ ∀ (G : Setup) l (k : Kit G) (w : OnHosts.Host k.N → Wide) (v : OnHosts.Slot k.N → Pairwise.Block) b r,
  k.Ok → Honest (settled k t) (OnHosts.Drawn.of (k.K.at t) w v) b r → 0 ∈ lines l →
  (∀ New, ∃ A, 0 < (unflagged l k (Box.verdict New)).chance A) ∧ ∃ A, 0 < (unflagged l k leaked).chance A
/-- The store's flag is set, which voids a win. -/
def Voided (z : (game l k last).σ) : Prop := (z.2.2.2.2.1.2.lines 0).2.1.2.2.2.2.2 = true
/-- **The store's flag is never set**, in any state that the game reaches. -/
def Unvoided : Prop := ∀ (G : Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool) i (z z' : Spot l k last),
  ((i, z.1), z.2) ∈ (lazyT (game l k last).ν (raise ((game l k last).first ())) fun _ => none).support → Follows z z' → ¬ Voided l k last z'.1
end MoulinUnaided.Whole.Real.Path
