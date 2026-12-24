import Rime.Estimates.Repair.Proof.HashBytes.Clean
import Rime.Estimates.Repair.Proof.HashBytes.CleanRare
import Rime.Estimates.Repair.Proof.HashBytes.HalfTop
import Rime.Estimates.Repair.Proof.HashBytes.Join
import Rime.Estimates.Repair.Proof.HashBytes.Laws
import Rime.Estimates.Repair.Proof.HashBytes.OneLen
import Rime.Estimates.Repair.Proof.HashBytes.Order
import Rime.Estimates.Repair.Proof.HashBytes.Row
import Rime.Estimates.Repair.Proof.HashBytes.Stray
open Common.Hop Rime.Estimates.Repair.Bound
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
theorem claims_from {p : Route} (top : Bound.Bound p) : Through p := claims_of
  ⟨tools, top, sounds, tabled tools, strays tools, orders, cleans, rares tools, halves tools, back tools, laws, row tools lasts,
    behind tools lasts, Encoding.oneToOne⟩
end Rime.Estimates.Repair.Whole
