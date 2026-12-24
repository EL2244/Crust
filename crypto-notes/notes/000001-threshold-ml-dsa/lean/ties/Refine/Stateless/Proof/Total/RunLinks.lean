import Refine.Stateless.Proof.Total.RunProofs
import Refine.Stateless.Proof.LinkSeal
import Refine.Nunatak.Proof.CheckGf
/-! # The calls on links return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams}
theorem eta_mac_ret (R : Runs O) (k : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (d : Slice U8)
    (h : d.val.length < 2 ^ 30) : link.eta_mac k v d ⦃ _ => True ⦄ := by
  have := usize_big
  unfold link.eta_mac
  simp only [lift, bind_tc_ok]
  refine spec_bind (R.prf _ _ _ (by simp [Brief]) (by simp [Brief])) fun s ⟨f, hs⟩ => ?_
  step with Nunatak.Check.gf_draw_spec s f 0 hs as ⟨δ, s1, _, h1⟩
  step with Nunatak.Check.gf_draw_spec s1 f _ h1 as ⟨β, s2⟩
  step as ⟨z⟩
  refine spec_bind (Pₘ := fun n => n.val ≤ 2 ^ 25 + 1) ?_ fun n hn => ?_
  · exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by scalar_tac
  refine spec_bind (Pₘ := fun _ => True) ?_ fun u _ => ?_
  · unfold link.eta_mac_loop0
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · rintro b it it' ⟨x, y⟩ hb en _
      simp only [link.eta_mac_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (Pₘ := fun _ => True) ?_ fun y' _ => ?_
      · unfold link.eta_mac_loop0_loop0
        refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
        · intro i jt jt' a hi en' _
          have hi : i.val < 32 := hi
          simp only [link.eta_mac_loop0_loop0.body, en', bind_tc_ok, Std.uncurry_apply_pair]
          step as ⟨i1, e1⟩
          step as ⟨i2, e2⟩
          refine spec_bind (Pₘ := fun _ => True) ?_ fun c _ => ?_
          · split
            · step*
            · simp
          step
          exact ⟨_, rfl⟩
        · intro jt jt' a en' _
          simp only [link.eta_mac_loop0_loop0.body, en', bind_tc_ok, Std.uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, trivial⟩
      step*
    · rintro it it' ⟨x, y⟩ en _
      simp only [link.eta_mac_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.to_slice_mut]
  rw [if_pos (by simp)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [List.slice])) fun s6 _ => ?_
  refine spec_bind (Nunatak.Gf.gf_from_bytes_spec _ (by simp)) fun o _ => ?_
  step as ⟨g0⟩
  step as ⟨g2⟩
  step as ⟨g3⟩
  step as ⟨g4⟩
  refine spec_bind (Nunatak.Gf.gf_to_bytes_spec _ _ (by simp)) fun s9 _ => ?_
  simp
theorem links (R : Runs O) (D : Draws T) : Links :=
  ⟨eta_mac_ret R, fun k n v i l m h => encrypt_named_total R k n v i l m (by omega) (by have := usize_big; omega),
    fun v s => spec_mono (next_view_spec D v s) fun _ _ => trivial⟩

end Refine.Stateless.Total
