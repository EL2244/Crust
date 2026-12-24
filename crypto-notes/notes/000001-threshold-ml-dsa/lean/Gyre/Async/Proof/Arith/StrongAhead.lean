import Gyre.Async.Proof.Arith.StrongAheadRun
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.StrongAhead
open Classical Gyre.Async.Arith.Ahead

theorem noCoin_reveal {n : ℕ} {v : Fin n → Fq} {f : (Fin n → Fq) → Attempt} (h : NoCoin (whole Coin.call (f v))) :
    NoCoin (whole Coin.call (reveal v >>= f)) := h.map _
theorem noCoin_hash {x : Bytes} {f : Out → Attempt} (h : ∀ o, NoCoin (whole Coin.call (f o))) :
    NoCoin (whole Coin.call (Coin.call (Op.hash x) >>= f)) := h

end Gyre.Async.Arith.StrongAhead
