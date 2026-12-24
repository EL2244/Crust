import Gyre.Links.Proof.HashAll
import Gyre.Links.Main
/-! # Gyre's engine with real digests: the theorems -/
namespace Gyre.Links.Hashed.Main

theorem hashes : Hashes := Hashed.hashes
theorem unforgeable : Unforgeable := unforgeable_of provides hashes Links.Main.hides Engine.Main.unforgeable
end Gyre.Links.Hashed.Main
