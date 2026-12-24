import Sylvanite.Proof.Math.Cost.MidG
import Sylvanite.Proof.Math.Cost.Rate
/-!
Lemmas unfolding the programs: `lower` of an honest program is `onPub` of its strings, and `after` and `play` are
`afterK` and `tries` with `serve`.
-/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge Params Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {X : Type} {RX : X → Type} {α β' : Type}
variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)
theorem lower_hon (c : S.M α) : lower β (OwnM.hon c) = onPub (strs β c) := by
  simp only [lower, OwnM.hon, onPub, strs, Seeding.lift, subst_subst, subst_ask]

theorem after_eq (W : S.Codec) (A : Adv S) (M mat) :
    after W β Y A M mat = afterK β Y (serve W β Y A) M mat := by
  simp only [after, afterK, lower_hon]
  rfl

theorem play_eq (W : S.Codec) (c) (A : Adv S) (M mat) :
    play W β Y c A M mat = tries Y c (afterK β Y (serve W β Y A) M mat) S.P.keyTries := by
  rw [play, after_eq]

end Sylvanite.Cost
