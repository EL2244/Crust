import MoulinUnaided.Statement.Adaptive
/-! # What a corruption shows in the adaptive game

The bounds of `Statement/AdaptiveComposed` would also hold for a game in which a corruption shows nothing. These claims fix what it shows. -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical

/-- **A party can fall at any time, and it then shows its values**: its share, wide masks and dealt point in each key session, and its share, pads and
dithers in each batch. The shares are those that the adversary named, and the other values are new to it. -/
def Shows : Prop := ∀ Q (g : Config (scheme Q)) (i : ℕ),
  (¬ g.log.Corrupt i → (model Q).answer (.corrupt i) g = pure (some (), { g with log := g.log.add (.corrupt i) })) ∧
  (g.log.add (.corrupt i)).Corrupt i ∧ ∀ sid, g.log.Corrupt i → (model Q).answer (.ideal (some i) (.mine sid)) g =
    pure (some ((g.shared.1.keyed sid).map fun x => (x.share i, x.wide i, x.dealt i), (g.shared.1.batch sid).map (·.part i)), g)
/-- **In key generation the dealt points of `T` parties give the key**, less what the adversary named. The claim is on the session that the resource
draws, and the board keeps these points. -/
def Opens : Prop := (∀ (b : Board) sid x, (b.keyStart sid x).keyed sid = some x) ∧ (∀ (x : Keyed) bad v j, ((x.raise bad v).dealt j).1 = (x.dealt j).1) ∧
  ∀ (t : Told) bad shares N s g, t.old = none → #t.c.parties ≤ 128 → #(t.c.parties.filter bad) < t.c.T →
  ∀ r ∈ (fixed g (truth.keying t bad shares N s)).support, ∀ S ⊆ t.c.parties, t.c.T ≤ #S →
    (∑ j ∈ S, lagrange Fp t.c.parties S j • ((r.1.dealt j).1 - (N j).1)).1 = keyVec s
end MoulinUnaided.Adaptive
