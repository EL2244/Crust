import Selection.Proof.Threshold.Assemble
import Selection.Proof.Threshold.Outer
import Selection.Proof.Threshold.Inner
import Selection.Proof.Threshold.Count
import Selection.Proof.Threshold.Key
/-! Part (a), for the functionality and for the box. -/
namespace Selection.Protocol
open Faest Selection.Thr

theorem random_bound {G : Protocol} (hG : G.Valid) (hc : G.corrupt.length < G.t) (F) {A : G.Forger} {n : Nat}
    (hA : ∀ pk, (A pk).AtMost Call.isRound2 n) :
    G.S.probWith F (G.withRandom (G.experiment A)) ≤ G.S.probWith F (G.S.preGame (G.reduction A)) +
      G.S.probWith F (G.crGame (G.collisionFinder A)) + (n : Rat) / 2 ^ G.S.lam :=
  random_le F hG (outerHop hG hc) (innerHop hG) fun pk => redeems (checked_count (fun _ => rfl) (hA pk)) pk

theorem unforgeable : Unforgeable := fun G hG hc F f A n hA => by
  have := random_bound hG hc F hA
  simp only [advantages, advPrf, game]
  grind

theorem unforgeableOnBox : UnforgeableOnBox := onBox_of unforgeable wrapperCalls

end Selection.Protocol
