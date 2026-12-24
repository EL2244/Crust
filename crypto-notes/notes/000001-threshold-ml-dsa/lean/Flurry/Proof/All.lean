import Flurry.Proof.TopSure
import Flurry.Proof.BaseRelay
import Flurry.Proof.Split
import Flurry.Proof.Collide
import Flurry.Proof.Hide
import Flurry.Proof.Rebase
import Flurry.Proof.Tag
import Flurry.Proof.Guard
import Flurry.Proof.Keep
import Flurry.Proof.Deal
import Flurry.Proof.Settle
import Flurry.Proof.Veil
import Flurry.Proof.Unread
import Flurry.Proof.Redraw
import Flurry.Proof.Factor
import Flurry.Proof.Law
import Flurry.Proof.Store
import Flurry.Proof.Set
import Flurry.Proof.ToPool
import Flurry.Proof.Count
import Flurry.Proof.HintAll
import Flurry.Proof.Shift
import Flurry.Proof.Pick
import Flurry.Proof.End
import Flurry.Proof.StrongEnd
import Flurry.Proof.Clock
import Flurry.Proof.PoolWide
/-! # The steps, gathered -/
namespace Flurry
theorem sure : Sure ∧ OneRow := Top.sure_of split collides (pairs relays) rebases tags guards keeping
theorem steps : Top.Steps :=
  ⟨split, collides, pairs relays, rebases, tags, guards, dealing_holds keeping, masking_of_keeping keeping,
    veils_step relays keeping, unread, redraws keeping, factors relays, laws_hold, stores keeping, sets relays, pools keeping,
    Pool.deferral, Pool.smoothed, Pool.wide, guesses keeping, leaks keeping, bridge, plants⟩
theorem idealBound : IdealBound := Top.idealBound_of steps (ends_holds keeping)
theorem Strong.idealBound : Strong.IdealBound := Strong.idealBound_of steps (Strong.ends_strong keeping)
end Flurry
