import Rime.Proof.HashBytes.Clean
import Rime.Proof.HashBytes.CleanRare
import Rime.Proof.HashBytes.HalfTop
import Rime.Proof.HashBytes.Join
import Rime.Proof.HashBytes.Laws
import Rime.Proof.HashBytes.Order
import Rime.Proof.HashBytes.Row
import Rime.Proof.HashBytes.Stray
open Common.Hop
namespace Rime.Whole
theorem claims_from (top : Bound.Bound) : Claims := claims_of
  ⟨tools, top, sounds, tabled tools, strays tools, orders, cleans, rares tools, halves tools, back tools, laws, row tools lasts,
    behind tools lasts⟩
end Rime.Whole
