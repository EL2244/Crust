import Gyre.Async.Statement.Circuit.Chunks
import Gyre.Async.Statement.Circuit.Replay
open Common

noncomputable section
namespace Gyre.Async
namespace Join
open Gyre.Async.Arith Gyre.Async.Arith.Forms

theorem value_length {S : Type} [AddCommGroup S] [Module Fq S] (φ : S →ₗ[Fq] Fq) (op : Op S) :
    (value φ op).length = Forms.size op := by
  cases op <;> simp [value, Forms.size]

end Join
end Gyre.Async
