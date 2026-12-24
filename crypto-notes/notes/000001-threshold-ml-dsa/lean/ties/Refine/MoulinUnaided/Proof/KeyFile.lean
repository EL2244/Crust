import Refine.MoulinUnaided.Statement.KeyFile
import Refine.MoulinUnaided.Proof.StoredCode
import Refine.MoulinUnaided.Proof.Lifting
import Refine.MoulinCore.Proof.Fips.Verify
/-! # The signature on a key file -/
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc
variable [X : Ext]

theorem keyFile : KeyFile := fun H g G c o n y hH hg => by
  unfold share.GroupKey.accepts_key_file
  rw [key_clone, bind_tc_ok]
  refine spec_bind (key_file_spec (g := { g with committee := c, «name» := n })
    (G := { G with committee := bytes c.val, title := bytes n.val }) ⟨rfl, rfl, hg.2.2⟩ o) fun v hv => ?_
  obtain rfl := hH.eq
  obtain ⟨hm, hb, T, hT, e⟩ := hg.2.2.2.1
  have pk : G.pk = ⟨G.rho, G.A, high T⟩ := congrArg (PK.mk G.rho G.A) e.symm
  refine spec_mono (Refine.Moulin.Fips.verifies_spec ⟨matrix_iff.1 hm, hT, pk ▸ hb⟩ _ y) fun r hr => hr.trans (exists_congr fun s => ?_)
  refine and_congr_right fun _ => ?_
  obtain ⟨ct, z, h⟩ := s
  rw [deref_val, hv, pk]
  generalize Group.keyFile calls _ _ = msg
  have mu : Gives X.toMoulinMPC.H (digest call ⟨G.rho, G.A, high T⟩ msg) _ := (Gives.call _).bind ((Gives.call _).bind (.pure _))
  have re : Gives X.toMoulinMPC.H (recompute call ⟨G.rho, G.A, high T⟩ msg ⟨ct, z, h⟩) _ := mu.bind ((Gives.call _).bind (.pure _))
  have ve : Gives X.toMoulinMPC.H (verify call ⟨G.rho, G.A, high T⟩ msg ⟨ct, z, h⟩) _ := re.bind ((Gives.call _).bind (.pure _))
  refine (accepts_iff ..).trans ⟨fun k => eq_true k ▸ ve, fun k => of_eq_true (ve.unique k)⟩
end Refine.MoulinUnaided.Wire
