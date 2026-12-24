import Adaptive.JRel
import SpongeJoin.JSim
import SpongeJoin.TCoins
/-! What depends on ML-KEM or on the pad in Adaptive/JRel, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
noncomputable section

def playA (Z : Size) (E : Env) {α : Type} (T : RCA α) (z : ZA K) (b : BK) : PP ((α × ZA K) × BK) :=
  (T.via (rctrlA Z.cap E Z.n false) z).via (boxPA codec Z.k Z.r) b

variable (code : Entry → Lang.Proc) (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (E : Env) (pad : Tbl)
  (Ω : Pt → Big)
structure RelA (w : World Lang.Store) (x : Shade) (h0 : ∀ d, (x.W0 d).Fit) (z : ZA K) (b : BK) (gs : List (Option SP)) (fs : List (Id × File))
    (u : Lim) (v : Nat) : Prop where
  rel : Rel (setup x.W0 h0) E x.W0 Ω (Rep x.W0 (setup x.W0 h0) (opsOf Ω E)) w x.s z.s b gs fs u
  kept : Kept code (oracleOf Ω E pad) w x
  partySlots : PartySlots x h0 z v
  onto : ∀ j < x.s.cnt, ∃ f, some (j, f) ∈ x.s.ix
end
end Threshold.Moulin.Ora
