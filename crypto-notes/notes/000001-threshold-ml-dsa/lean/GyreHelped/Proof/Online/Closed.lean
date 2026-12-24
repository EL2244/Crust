import GyreHelped.Proof.Online.Top
import GyreHelped.Proof.Wrapped
import GyreHelped.Proof.View
/-! # The online game with false replies: the closed claims

The uniform view on a uniform sample and the bound with ideal preprocessing are proved, so the claims of the online game hold
with no premise. -/
namespace GyreHelped.Online

/-- **False openings cost two MLWE terms an attempt.** -/
theorem lies : Lies := lies_of uniformView
/-- The wrapped forger starts no more attempts. -/
theorem startsFew : StartsFew := startsFew_of
/-- **Unforgeability of the online game with false replies.** -/
theorem unforgeable : Online.Unforgeable := unforgeable_of uniformView GyreHelped.unforgeable
end GyreHelped.Online
