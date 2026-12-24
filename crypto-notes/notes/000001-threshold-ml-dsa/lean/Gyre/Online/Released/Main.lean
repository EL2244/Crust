import Gyre.Online.Released.Proof.Top
import Gyre.Online.Main
/-! # Released signatures: the theorems -/
namespace Gyre.Online.Released

theorem reduces : Reduces := reduces_of widens
theorem unforgeable : Unforgeable := unforgeable_of reduces Online.unforgeable
end Gyre.Online.Released
