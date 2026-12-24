import Rime.Main
import Rime.Hedge.Proof.Top
/-! # Rime for signers that hedge the salt: the theorems -/
namespace Rime.Hedge.Main
theorem free : Free := Hedge.free
theorem numbers : Numbers := Hedge.numbers Hedge.free Rime.unforgeable.1 Rime.unforgeable.2.1
end Rime.Hedge.Main
