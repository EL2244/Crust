import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Proof.FqBytes
/-! # The weights and points of Fq11 are the values that hash.rs gives -/
noncomputable section
namespace Refine.Nunatak.Keygen.Eleven
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust
open nunatak nunatak.field.Fq11.Insts.NunatakFieldFieldU32

theorem copy_loop (body : alloc.vec.Vec Words → Span → alloc.vec.Vec field.Fq11 →
      Result (ControlFlow (Span × alloc.vec.Vec field.Fq11) (alloc.vec.Vec field.Fq11))) (hb : body = weights_loop.body)
    (v : alloc.vec.Vec Words) (out : alloc.vec.Vec field.Fq11) (h : out.val = []) :
    loop (fun (it, o) => body v it o) (⟨0#usize, v.len⟩, out) ⦃ r => r.val = v.val ⦄ := by
  subst hb
  refine index_loop _ (fun k o => o.val = v.val.take k) _ _ _ _ (by simp) (by simp [h]) ?_ ?_
  · rintro i it it' o hi e g
    have hi : i.val < v.val.length := hi
    have := v.property
    have l : o.val.length = i.val := by rw [g, List.length_take]; omega
    simp only [weights_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨p, ep⟩
    exact ⟨_, rfl, by rw [ep, g, ea, List.take_succ_eq_append_getElem hi]⟩
  · rintro it it' o e g
    simp only [weights_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g.trans (List.take_of_length_le le_rfl)⟩
variable [Ext]
theorem fq_weights_spec {seed n} {P : List Words → Prop} (h : hash.weight_residues seed n ⦃ v => P v.val ⦄) :
    weights seed n ⦃ v => P v.val ⦄ := by
  unfold field.Fq11.Insts.NunatakFieldFieldU32.weights weights_loop
  step with h as ⟨v, hv⟩
  refine spec_bind (copy_loop _ rfl v _ rfl) fun _ e => ?_
  step
  exact e ▸ hv
theorem fq_oracle_weights_spec {sid first n} {P : List Words → Prop}
    (h : hash.oracle_residues sid first n ⦃ v => P v.val ⦄) : oracle_weights sid first n ⦃ v => P v.val ⦄ := by
  unfold oracle_weights oracle_weights_loop
  step with h as ⟨v, hv⟩
  refine spec_bind (copy_loop _ rfl v _ rfl) fun _ e => ?_
  step
  exact e ▸ hv
theorem fq_point_spec {sid x} {P : Words → Prop} (h : hash.point_residues sid x ⦃ P ⦄) : point sid x ⦃ P ⦄ := ret h
theorem fq_coin_spec {s} {P : Words × mldsa.keccak.Stream → Prop} (h : hash.coin_residues s ⦃ P ⦄) : coin s ⦃ P ⦄ := by
  unfold field.Fq11.Insts.NunatakFieldFieldU32.coin
  exact spec_bind h fun ⟨a, b⟩ p => show ok (a, b) ⦃ P ⦄ by simpa only [spec_ok] using p

end Refine.Nunatak.Keygen.Eleven
