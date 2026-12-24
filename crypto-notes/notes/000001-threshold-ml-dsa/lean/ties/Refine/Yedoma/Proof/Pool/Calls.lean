import Refine.Yedoma.Proof.Pool.Changes
import Refine.Yedoma.Proof.Pool.Passes
/-! # The calls on a pool, from the calls on orders -/
namespace Refine.Yedoma.Proof

theorem poolReads_of (O : OnOrders) : PoolReads := fun W => ⟨pool_default_spec, fun _ _ f l y => pool_find_spec f l y, put_short_spec W,
  fun x => ⟨pool_attempt_spec x, fun short h => ⟨fun y => pool_fits_spec y short h, first_attempt_spec x short h, first_gate_spec x short h⟩,
    fun l o U h => pool_admits_spec O W x l o U h, pool_bytes_spec W x, pool_knows_spec x⟩⟩

theorem poolChanges_of (O : OnOrders) : PoolChanges := fun W x l => ⟨close_run_spec x, pool_fail_spec x l, drop_named_spec x,
  fun places h => pool_lock_spec x l places (by simpa [Pool.of] using h),
  fun o made f a k e g h1 h2 h3 => pool_pass_spec O W x l o made f a k e g (by simpa [Pool.of] using h1) (by simpa [Pool.of] using h2)
    (by simpa [Pool.of] using h3)⟩

end Refine.Yedoma.Proof
