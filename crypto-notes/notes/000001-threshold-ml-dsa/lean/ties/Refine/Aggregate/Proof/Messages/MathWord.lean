import Aggregate.Outer.Statement.MessageClaim
open Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes
open Aggregate.Iop

def wordAt (sp : ℕ) (R : MsgList) (j i : ℕ) : W :=
  if j < sp + R.length then sw (R.getD (j - sp) []) i else 0

end Refine.Aggregate.Codes
