import Block.Requests.Statement
/-! # Requests on lists of attempts, built -/
namespace Block.Requests.Built
open MoulinTracked.Signer (Kit lines18)

/-- The request that lists all attempts of a block. -/
def whole [Kit] (sid : ℕ) (msg : Common.Bytes) : Order := ⟨sid, List.finRange _, List.nodup_finRange _, msg, []⟩
/-- **At both parameter sets on lines some request lists all attempts of a block.** -/
theorem order_met : (∃ o : @Order lines18, ∀ a, a ∈ @Order.list lines18 o) ∧ ∃ o : @Order wide18, ∀ a, a ∈ @Order.list wide18 o :=
  ⟨⟨@whole lines18 0 [], List.mem_finRange⟩, @whole wide18 0 [], List.mem_finRange⟩
end Block.Requests.Built
