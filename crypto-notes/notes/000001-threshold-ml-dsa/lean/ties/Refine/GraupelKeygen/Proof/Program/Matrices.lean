import Refine.GraupelKeygen.Proof.Program.MatricesRest
import Refine.GraupelKeygen.Proof.Program.MatricesInverse
/-! # The matrices of src/slots.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout graupel_keygen
open Polynomial (X C cyclotomic monomial)
open Refine.MoulinUnaided.Prog.Pl (push_is)
theorem multiplies : Multiplies := multiplies'
theorem maps_spec [graupel_keygen.Ext] : graupel_keygen.slots.maps ⦃ m => MapsAre m ⦄ := by
  have ex (j : ℕ) : exponent j < 119 := (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  have powers_of {w} (hw : Word w (rootOf 120)) {d : Usize} {n : ℕ} (hd : d.val = n) (hn : n ≤ 119) :
      slots.vandermonde w d ⦃ v => Mat v.val (powers n) ⦄ :=
    spec_mono (vandermonde_spec hw hd hn) fun _ h => h.mat fun _ _ => rfl
  have dv {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
  have times {a b : alloc.vec.Vec (alloc.vec.Vec U64)} {m k n : ℕ} {A : Matrix (Fin m) (Fin k) Fp} {B : Matrix (Fin k) (Fin n) Fp}
      (ha : Mat a.val A) (hb : Mat b.val B) (hk : 0 < k) (small : m ≤ 119 ∧ n ≤ 119) :
      slots.product a.deref b.deref ⦃ v => Mat v.val (A * B) ⦄ := product_spec (dv a ▸ ha) (dv b ▸ hb) hk small
  unfold slots.maps slots.maps_loop0 slots.maps_loop1
  refine spec_bind (pushes (fun j (a : Usize) => a.val = exponent j) _ units_val rfl (fun j it it' s hj e l => ?_)
    fun it it' s e => ?_) fun units hu => spec_bind (pushes (fun j (a : Usize) => a.val = j) _ points_val rfl
      (fun j it it' s hj e l => ?_) fun it it' s e => ?_) fun all ha => ?_
  · simp only [slots.maps_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (exponent_spec hj) fun a h => spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', a, rfl, h', h⟩
  · simp only [slots.maps_loop0.body, e, bind_tc_ok]; rfl
  · simp only [slots.maps_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', j, rfl, h', rfl⟩
  · simp only [slots.maps_loop1.body, e, bind_tc_ok]; rfl
  refine spec_bind (reduced_powers_spec (n := 60) (e := exponent) (dv units ▸ hu.1) (by norm_num) fun j hj => ⟨dv units ▸ hu.2 j hj, ex j⟩) fun power hp => ?_
  refine spec_bind (reduced_powers_spec (n := 119) (e := id) (dv all ▸ ha.1) le_rfl fun j hj => ⟨dv all ▸ ha.2 j hj, hj⟩) fun reduce hr => ?_
  refine spec_bind (root_spec (n := 120#u64) (by decide)) fun w hw => ?_
  refine spec_bind (powers_of hw units_val (by norm_num)) fun v hv => ?_
  refine spec_bind (times hv hp (by norm_num) (by norm_num)) fun a h1 => ?_
  refine spec_bind (inverse_spec (by norm_num) unit_power hp) fun v1 h2 => ?_
  refine spec_bind (times h2 hr (by norm_num) (by norm_num)) fun v2 h3 => ?_
  refine spec_bind (powers_of hw points_val le_rfl) fun v3 h4 => ?_
  refine spec_bind (inverse_spec le_rfl unit_powers h4) fun v4 h5 => ?_
  refine spec_bind (times h3 h5 (by norm_num) (by norm_num)) fun b h6 => ?_
  refine spec_bind (root_spec (n := 5#u64) (by decide)) fun f hf => ?_
  refine spec_bind (fifth_spec hf) fun c h7 => ?_
  have h7 : Mat c.val toParts := h7.mat fun _ _ => rfl
  rw [Prog.clone_vec (core.clone.CloneallocvecVec moulin_core.field.Fp.Insts.CoreCloneClone) c clone_row, bind_tc_ok]
  exact spec_bind (inverse_spec (by norm_num) unit_parts h7) fun d h8 => spec.ret ⟨h1, h6, h7, h8⟩
end Refine.GraupelKeygen.Program
