import Refine.GraupelFhe.Statement
import Refine.GraupelFhe.Proof.More
import Refine.GraupelFhe.Proof.Onto
import Refine.GraupelFhe.Proof.Lock
import Refine.GraupelFhe.Proof.Nonce
/-! # The claims, from the lemmas on each call -/
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP _root_.Graupel graupel_fhe

theorem tables : Tables :=
  ⟨(spec_imp_exists Ring.new_spec).imp fun _ h => h.2, (spec_imp_exists NonceReader.new_spec).imp fun _ h => h.1,
    Lock.from_rows_returns, fun _ h => (exists_slots h).imp fun _ hy => ⟨hy, fun _ hx => hx.unique hy⟩,
    fun _ h => (exists_nonces h).imp fun _ hy => ⟨hy, fun _ hx => hx.unique hy⟩⟩
theorem arithmetic : Arithmetic := fun _ hr =>
  ⟨Ring.from_residues_spec hr, fun v n y => Ring.residues_spec hr v n y, Ring.mul_spec hr, Ring.add_spec hr, Ring.scale_spec hr,
    Ring.add_constant_spec hr, Ring.times_x_spec hr⟩
theorem difference : Difference := fun _ hr c num den ct v' hd hn hc =>
  spec_mono (Ring.add_constant_spec hr c num den ct.1 (by rw [hd]; norm_num) (by rw [hd]; decide +kernel) hc.1) fun _ h => by
    rw [hd, hn] at h
    exact ⟨h.1, h.2 ▸ hc.2⟩
theorem sharing : Sharing := fun _ hr =>
  ⟨Ring.from_integers_spec' hr, Ring.subtract_slots hr, Ring.add_limbs hr, Ring.subtract_limbs hr, Ring.scale_slots hr,
    Ring.combine_spec hr, Ring.scaled_spec'⟩
theorem readings : Readings :=
  ⟨fraction_near, fun _ hr => ⟨fun v n y => Ring.fractions_spec hr v n y, Ring.residue_fractions_spec hr⟩⟩
theorem locks : Locks :=
  ⟨fun _ hr v y hv => spec_mono (Ring.lock_coefficients_spec hr v y hv) fun _ h => ⟨_, h, columnsOf_lock y⟩,
    fun _ hr => Ring.multipliers_spec hr, Lock.products_spec⟩
theorem nonces : Nonces := NonceReader.shares_spec

end Refine.GraupelFhe
