import MoulinUnaided.Statement.Lists
/-! # Requests for lists exist -/
namespace MoulinUnaided.Lists.Witness
open Common

/-- For each batch and message, some request lists two attempts. -/
theorem order_built (sid : ℕ) (msg : Bytes) : ∃ o : Order, o.sid = sid ∧ o.msg = msg ∧ o.list.length = 2 :=
  ⟨⟨sid, [(0, 0), (0, 1)], by decide, msg, []⟩, rfl, rfl, rfl⟩

end MoulinUnaided.Lists.Witness
