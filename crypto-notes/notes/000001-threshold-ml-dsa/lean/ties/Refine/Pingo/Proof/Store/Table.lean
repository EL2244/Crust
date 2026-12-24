import Refine.Pingo.Proof.Store.Base
import Refine.Mldsa.Proof.Ntt
/-! # The table of the steering can be built -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
theorem phase_ok (x : U32) : steer.phase x ⦃ _ => True ⦄ := by
  have Q : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
  have := x.hBounds
  simp only [steer.phase, steer.Q, lift, bind_tc_ok]
  step as ⟨a, ea, _⟩
  have : a.val < 2 ^ 48 := by
    rw [ea, UScalar.cast_val_eq, Nat.shiftLeft_eq]
    refine (Nat.mod_le _ _).trans_lt ?_
    have := Nat.mod_le x.val (2 ^ UScalarTy.U64.numBits)
    simp only [UScalarTy.numBits] at *; simp; omega
  step*
theorem coarse_ok (x : U16) : steer.coarse x ⦃ _ => True ⦄ := by
  simp only [steer.coarse, lift, bind_tc_ok]; step*
theorem rows_ok {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val.length = n.val ⦄ := Glaze.Nonce.rows_spec inst h a n

end Sto
open Sto
theorem tabulates : Tabulates := by
  intro p dev A hA ht hb h0 h1
  suffices steer.Table.new p dev ⦃ _ => True ⦄ from (spec_imp_exists this).imp fun _ h => h.1
  unfold steer.Table.new
  simp only [Dr.K_eq, bind_tc_ok, steer.Q, lift]
  step; step
  step with rows_ok core.clone.CloneU8 (fun _ => rfl) _ 6#usize as ⟨a, la⟩
  step with rows_ok core.clone.CloneU16 (fun _ => rfl) _ 6#usize as ⟨b, lb⟩
  step with rows_ok core.clone.CloneI32 (fun _ => rfl) _ 6#usize as ⟨c, lc⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ ?_
  · unfold steer.Table.new_loop0
    refine index_loop _ (fun k (s : _ × alloc.vec.Vec _ × alloc.vec.Vec _ × alloc.vec.Vec _ × Std.Array (alloc.vec.Vec Mldsa.Poly) 2#usize) => s.1 = p ∧ s.2.1.val.length = 6 ∧
      s.2.2.1.val.length = 6 ∧ s.2.2.2.1.val.length = 6 ∧ ∀ j < 2, (s.2.2.2.2.val[j]!).val.length = k) _ _ _ _ (by simp)
      ⟨rfl, la, lb, lc, fun j hj => by interval_cases j <;> rfl⟩ ?_ ?_
    · rintro r it it' ⟨p, a, b, c, col⟩ hr e ⟨rfl, la, lb, lc, hc⟩
      have hr' : r.val < 6 := hr
      dsimp only at la lb lc hc
      simp only [steer.Table.new_loop0.body, e, bind_tc_ok]
      have one : steer.Table.new_loop0_loop0 ⟨0#usize, 2#usize⟩ p col r ⦃ q col => q = p ∧ ∀ j < 2, (col.val[j]!).val.length = r.val + 1 ⦄ := by
        unfold steer.Table.new_loop0_loop0
        refine index_loop _ (fun k (col : Std.Array (alloc.vec.Vec Mldsa.Poly) 2#usize) => ∀ j < 2, (col.val[j]!).val.length = if j < k then r.val + 1 else r.val)
          _ _ _ _ (by simp) (by simpa using hc) ?_ ?_
        · intro s it it' col hs e h
          have hs' : s.val < 2 := hs
          simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok]
          step with aget p.a.rows r (by simp; omega) as ⟨x, ex⟩
          step with aget x s (by simp; omega) as ⟨y, ey⟩
          step with Mldsa.intt_spec y (by rw [ey, ex]; exact (hA.2.2.2.2 ⟨r.val, hr'⟩).1.2 s.val (by omega)) as ⟨w, _⟩
          step as ⟨v, back, ev, eb⟩
          have lv : v.val.length = r.val := by have := h s.val hs'; rwa [if_neg (by omega), getElem!_pos _ _ (by simpa using hs'), ← ev] at this
          step as ⟨v', ev'⟩
          refine ⟨_, rfl, fun j hj => ?_⟩
          rw [eb, Array.set_val_eq, bang_set _ _ _ _ (by simpa using hs')]
          split
          · subst j; simp [ev', lv]
          · rw [h j hj]; split_ifs <;> omega
        · intro it it' col e h
          simp only [steer.Table.new_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => (h j hj).trans (if_pos hj)⟩
      step with one as ⟨q, col', eq, hc'⟩
      subst eq
      have two : steer.Table.new_loop0_loop1 ⟨0#usize, 256#usize⟩ q a b c col' r ⦃ p' a b c => p' = q ∧ a.val.length = 6 ∧ b.val.length = 6 ∧ c.val.length = 6 ⦄ := by
        unfold steer.Table.new_loop0_loop1
        refine index_loop _ (fun _ (s : alloc.vec.Vec _ × alloc.vec.Vec _ × alloc.vec.Vec _) => s.1.val.length = 6 ∧ s.2.1.val.length = 6 ∧ s.2.2.val.length = 6)
          _ _ _ _ (by simp) ⟨la, lb, lc⟩ ?_ ?_
        · rintro i it it' ⟨a, b, c⟩ hi e ⟨la, lb, lc⟩
          have hi' : i.val < 256 := hi
          dsimp only at la lb lc
          simp only [steer.Table.new_loop0_loop1.body, e, bind_tc_ok, lift, core.num.U16.wrapping_neg, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
          step with aget col' 0#usize (by simp) as ⟨v, ev⟩
          step with uget v r (by rw [ev]; have := hc' 0 (by omega); simp at this ⊢; omega) as ⟨x, _⟩
          step; step with phase_ok
          step with aget col' 1#usize (by simp) as ⟨v1, ev1⟩
          step with uget v1 r (by rw [ev1]; have := hc' 1 (by omega); simp at this ⊢; omega) as ⟨x1, _⟩
          step; step with phase_ok
          step as ⟨t, et⟩
          step as ⟨y, ey⟩
          have : |y.val| ≤ 2 ^ 12 := hb t (et ▸ List.getElem_mem _) y (ey ▸ List.getElem_mem _)
          have : (IScalar.cast .I32 y).val = y.val := by
            rw [abs_le] at this; rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
          have : (IScalar.cast .I32 y).val ≠ I32.min := by rw [abs_le] at *; scalar_tac
          step with coarse_ok; step with coarse_ok
          step*
          all_goals first | exact ⟨_, rfl, by simp [*], by simp [*], by simp [*]⟩ | scalar_tac | simp [*]
        · rintro it it' ⟨a, b, c⟩ e h
          simp only [steer.Table.new_loop0_loop1.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
      step with two as ⟨q', a', b', c', eq, k1, k2, k3⟩
      exact ⟨_, rfl, eq, k1, k2, k3, hc'⟩
    · rintro it it' ⟨p, a, b, c, col⟩ e -
      simp only [steer.Table.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  rintro ⟨a, b, c, col⟩ -
  have sq : dev.val * dev.val ≤ 50000 * 50000 := mul_le_mul h1 h1 h0.le (by norm_num)
  have : 0 ≤ dev.val * dev.val := mul_self_nonneg _
  simp only [uncurry_apply_pair]
  step as ⟨x4, e4⟩
  step as ⟨x5, e5, _⟩
  have v5 : x5.val = 2 ^ 26 := by rw [e5, I64.size, I64.numBits]; decide
  step as ⟨x6, e6⟩
  step as ⟨x7, e7⟩
  have v7 : x7.val = 49 * 2 ^ 26 / 12 := by rw [e7, e6, v5]; decide
  step as ⟨x8, e8⟩
  simp only [core.num.I64.isqrt, if_neg (show ¬ x8.val < 0 by omega), bind_tc_ok]
  generalize hw : (⟨BitVec.ofNat 64 x8.val.toNat.sqrt⟩ : I64) = w
  have : 0 ≤ w.val ∧ w.val < 2 ^ 32 := by
    have s : x8.val.toNat.sqrt < 2 ^ 32 := (Nat.sqrt_le_self _).trans_lt (by omega)
    have : w.val = x8.val.toNat.sqrt := by
      rw [← hw]; show (BitVec.ofNat 64 _).toInt = _
      rw [BitVec.toInt_ofNat']; exact Int.bmod_eq_of_le (by omega) (by omega)
    omega
  have Q : (UScalar.hcast .I64 (UScalar.cast .U64 mldsa.ring.Q)).val = 8380417 := by simp [mldsa.ring.Q]
  step*
namespace Sto

end Sto

end Refine.Pingo
