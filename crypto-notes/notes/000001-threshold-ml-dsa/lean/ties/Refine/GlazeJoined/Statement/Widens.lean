import Refine.GlazeJoined.Statement.Keys
import Refine.GlazeJoined.Statement.Numbers
import Refine.GlazeJoined.Statement.Model
/-! # The score and the values of a tested key are those of the model's printed programs

A build that leaves out the widening still signs, and its releases show the rest (section 3 of specs/glaze-joined.md). These claims hold the widening in the text to the programs of Glaze/Joined/Statement/Fixed.
The rest of the nonce, the latent and the dither are not joined, and no bound of a game reaches the code. -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Rust glaze_joined Classical
open _root_.Glaze.Game (selfAdjoint)
open _root_.Glaze.Game.Joined (lines ms)
open Fips204 (R)
open Refine.Glaze (ip)
open Refine.Glaze.Nonce (wideOf)

/-- **The score.** On a group at the row of a line, a signer whose kappa c is within b sends its share of the coin plus the dithered value of the model's widened score. -/
def Scores : Prop := ∀ L ∈ lines, ∀ (g : keys.Group) A Φ (K : Key) κ (ch : R) (x : Glaze.Latent) e f i, Names L g.row → (∀ t : Fin 256, K.kappa[t] = selfAdjoint κ t) →
  Glaze.sq (Mldsa.intProduct K.kappa ch).toList ≤ L.follow.b ^ 2 →
  (Pool.sentScore (setting g A Φ) K ch x e f i).run =
    (Glaze.Score.dithered (L.wider κ (x.rho, fun t => x.g[t.val]!) fun t => ch[t]) f i).map fun y => .ok (e + y.1, y.2)
/-- **The values of a key.** On a rest at the scale of the line that passes the check, kappa is the model's, and the kappa^-1 and phi that tested, load and checked keep are those that the model's centre reads, for all starting values. -/
def Shaped : Prop := ∀ L ∈ lines, ∀ r f (rest : glaze.key.Rest) (x : Common.Pair) T a b, Names L r → Follows r f → rest.scale.val = L.D → rest.x.length = 11 →
  (∀ i, x.1 i = (ip rest.x.val[i.val / 256]!)[i.val % 256]!) → (∀ i, x.2 i = (ip rest.x.val[5 + i.val / 256]!)[i.val % 256]!) →
  passed r f.check rest = .ok (ip T.kappa) → Widened r a b f rest T → ∃ κ ∈ L.keyCheck x, ∀ t : Fin 256, (ip T.kappa)[t] = selfAdjoint κ t ∧
    (wideOf T.inverse)[t] = ms ((L.series a b).inverse x κ t) L.follow.root96 96 ∧ (wideOf T.phi)[t] = (L.series a b).phi x κ t
/-- **The starting values of the code** meet the one premise on programs in the bounds of Glaze/Joined for the code's samplers. -/
def Started : Prop := Glaze.Game.Starts Glaze.Start.reciprocal Glaze.Start.root
def Widens : Prop := Scores ∧ Shaped ∧ Started

end Refine.GlazeJoined.Model
