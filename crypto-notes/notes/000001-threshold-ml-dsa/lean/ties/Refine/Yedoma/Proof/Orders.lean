import Refine.Yedoma.Proof.Orders.Decode
/-! # The calls on orders -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem Proof.onOrders : OnOrders := fun h64 => ⟨order_decode_spec, fun _ h _ _ hs => Order.decode_bytes h hs, fun x h =>
  ⟨order_encode_spec x h, carried_spec x h, batches_spec x h,
    fun i hi => ⟨fun k => index_spec h64 x h k i (by omega), gate_spec h64 x h i hi⟩,
    fun g k side y hs hy hi => name_spec h64 x h g k side y hs hy hi, fun c l hc => order_fits_spec x h c hc l,
    fun l hl => held_spec x l hl⟩⟩

end Refine.Yedoma
