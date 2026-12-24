import Sylvanite.Spec.Passwords.RaidClaims
/-! Other users: the budget of an adversary that plays their calls, and what all users of a service share. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model

/-- The budget of an adversary that plays the other users and hashes for them. -/
def Budget.playing (b : Budget) (m : ℕ) : Budget := { b with hash := b.hash + m }

namespace Raid
variable [Channel]

/-- The book `s` with the keys, cache, quota and journal of `new`. -/
def Site.share {K St SK} (new s : Site K St SK) : Site K St SK :=
  { s with
    secrets := new.secrets, keys := new.keys, cache := new.cache, quota := new.quota, asked := new.asked
    calls := new.calls, corrupt := new.corrupt }

end Raid

end Sylvanite.Pw
