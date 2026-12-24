import Refine.MoulinUnaided.Statement.Dealing
import Refine.MoulinUnaided.Proof.OpenV
/-! # The matrix, the public key and μ -/
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc
variable [X : Ext]

theorem keys : Keys := ⟨fun _ _ => expand_spec, fun m pk v t hm hv ht => by
  obtain ⟨k, e, hk⟩ := spec_imp_exists (key_new hm hv ht)
  have same := e
  unfold moulin_core.fips.PublicKey.new at same
  iterate 8 obtain ⟨_, same⟩ := Second.bind_some same
  rw [e]
  exact (spec_ok _).2 ⟨hk, Result.ok_injective same ▸ hv⟩, fun _ _ _ s hH hk => mu_spec hH hk s⟩
end Refine.MoulinUnaided.Wire
