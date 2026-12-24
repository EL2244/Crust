import Refine.MoulinHelped.Core.Proof.Fips.Matrix
import Refine.MoulinHelped.Core.Proof.Pick.Base
open Common Refine.Moulin Refine.Moulin.Steer
/-! # The table of a matrix -/
namespace Refine.Helped.Steer
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games Shared.Games.Rust Finset moulin_core

theorem turns_spec (a : Slice U32) {f : Fin 256 → Fq} (h : Below q a.val f) :
    pick.turns a ⦃ r => ∀ n < 768, (r.val[n]!).val = (row f n).val ⦄ := by
  unfold pick.turns pick.turns_loop
  have hN := N_val
  have ha := (map_ofFn (fun x : U32 => x.val) _ _).1 h
  step as ⟨n, hn⟩
  refine update_loop _ n (by simp [hn]) (fun _ _ => True) (fun n (x : U16) => x.val = (row f n).val) _
    (fun _ _ => trivial) ?_ ?_
  · intro k it it' s hk e _
    unfold pick.turns_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (slice_get a i (by rw [ha.1]; scalar_tac)) fun x hx => ?_
    have ex : x.val = (f (.ofNat 256 k.val)).val := by rw [hx, hi, hN]; exact ha.2 (.ofNat 256 k.val)
    refine spec_bind (phase_spec ex) fun p hp => ?_
    step as ⟨i1, h1⟩
    refine spec_bind (Pₘ := fun y : U16 => y.val = (row f k.val).val) ?_ fun y hy => ?_
    · rw [row_eq]
      split <;> rename_i c
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 hp
      · rw [if_neg (by scalar_tac), ph_neg]
        simp only [MASK_eq, Std.lift, bind_tc_ok, spec_ok]
        have lt := (ph (f (.ofNat 256 k.val))).val_lt
        rw [UScalar.val_and, show (16383#u16).val = 2 ^ 14 - 1 from rfl, and_mask, ← ZMod.val_natCast]
        refine congrArg ZMod.val ?_
        rw [core.num.U16.wrapping_sub_val_eq, size16, cast_wrap, eq_neg_iff_add_eq_zero, ← ZMod.natCast_zmod_val (ph _), ← hp,
          ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        rw [← hp] at lt
        exact Nat.dvd_of_mod_eq_zero (by simp only [show (0#u16).val = 0 from rfl]; omega)
    · exact spec_bind (Array.update_spec s k y (by simpa using hk)) fun o ho =>
        (spec_ok _).2 ⟨y, by rw [ho], hy⟩
  · intro it s e
    unfold pick.turns_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
variable {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat}
theorem row_spec (hm : MatrixIs m rho A) (i j : Usize) (i' : Fin 6) (j' : Fin 5) (hi : i.val = i') (hj : j.val = j') :
    pick.row m i j ⦃ r => ∀ n < 768, (r.val[n]!).val = (row (A i' j') n).val ⦄ := by
  unfold pick.row pick.row_loop
  have hN := N_val
  have := i'.isLt
  refine spec_bind (push_loop _ pick.N 0 (fun k (x : U32) => ∀ h : k < 256, x.val = (Ntt.ntt (A i' j') ⟨k, h⟩).val) _
    (filled_nil _) ?_ ?_) fun v hv => ?_
  · intro c it it' v hc e hl
    unfold pick.row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (Fips.entry_spec hm i2 j (finProdFinEquiv (i', ⟨c, by omega⟩)) j'
      (by rw [h2, h1, hN, hi, Nat.add_comm]; rfl) hj) fun x hx => ?_
    have hp := finProdFinEquiv.symm_apply_apply (i', (⟨c, by omega⟩ : Fin 256))
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hp
    rw [hp.1, hp.2] at hx
    step as ⟨v', hv⟩
    exact ⟨_, _, rfl, hv, fun h => by simpa only [Nat.zero_add] using hx⟩
  · intro it v e
    unfold pick.row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
  · rw [Nat.zero_add, hN] at hv
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    refine spec_bind (Fips.inverse_ntt_one (w := v.slice) (x := Ntt.ntt (A i' j'))
      ((map_ofFn _ _ _).2 ⟨hv.1, fun k => hv.2 k k.isLt k.isLt⟩)) fun s hs => ?_
    rw [Ntt.intt_ntt] at hs
    exact turns_spec _ ((deref_val _).symm ▸ hs)
/-- The table that new forms. -/
theorem new_spec (hm : MatrixIs m rho A) : pick.OffsetTable.new m ⦃ t => TableIs t A ⦄ := by
  unfold pick.OffsetTable.new pick.OffsetTable.new_loop
  simp only [ROWS_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  refine spec_bind (push_loop _ n' 0 (fun k (r : Array U16 768#usize) => ∀ n < 768,
    (r.val[n]!).val = (row (A (.ofNat 6 k) (.ofNat 5 (k / 6))) n).val) _ (filled_nil _) ?_ ?_)
    fun v hv => (spec_ok _).2 (by rw [hn'] at hv; exact hv)
  · intro k it it' v hk e hl
    unfold pick.OffsetTable.new_loop.body
    dsimp only; rw [e, ROWS_eq]; simp only [bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i3, h3⟩
    refine spec_bind (row_spec hm i1 i3 (.ofNat 6 k.val) (.ofNat 5 (k.val / 6)) h1 (by simp; scalar_tac)) fun r hr => ?_
    step as ⟨v', hv⟩
    exact ⟨_, _, rfl, hv, by simpa only [Nat.zero_add] using hr⟩
  · intro it v e
    unfold pick.OffsetTable.new_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
end Refine.Helped.Steer
