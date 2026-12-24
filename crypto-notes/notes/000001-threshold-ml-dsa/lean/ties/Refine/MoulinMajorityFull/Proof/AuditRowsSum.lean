import Refine.MoulinMajorityFull.Proof.AuditDraw
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)

theorem extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem secret_extend {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (extend_spec _ hc v s h) fun _ e => by simpa using e) fun _ e => e
theorem secret_push {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

def picked (row : List U8) (values : List U64) (n : ℕ) : ℕ := if (row[n / 8]!).val.testBit (n % 8) then (values[n]!).val else 0
theorem picked_lt {row values} (h : ∀ x ∈ values, x.val < 2 ^ 44) (n : ℕ) : picked row values n ≤ 2 ^ 44 := by
  unfold picked
  split
  · by_cases c : n < values.length
    · rw [getElem!_pos values n c]; exact (h _ (List.getElem_mem c)).le
    · rw [getElem!_neg values n c]; exact Nat.zero_le _
  · exact Nat.zero_le _
theorem picked_sum {row values} (h : ∀ x ∈ values, x.val < 2 ^ 44) (n : ℕ) : ∑ j ∈ range n, picked row values j ≤ n * 2 ^ 44 := by
  simpa using sum_le_card_nsmul (range n) _ _ fun j _ => picked_lt h j
theorem masked (x y : U64) (b : U8) (i : ℕ) (hy : y.val = (b.val >>> i) % 2) :
    (x &&& core.num.U64.wrapping_sub 0#u64 y).val = if b.val.testBit i then x.val else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hy]
  have : y = 0#u64 ∨ y = 1#u64 := by
    have : y.val = 0 ∨ y.val = 1 := by omega
    exact this.imp (fun h => UScalar.eq_of_val_eq h) fun h => UScalar.eq_of_val_eq h
  rcases this with rfl | rfl
  · rw [UScalar.val_and, show (core.num.U64.wrapping_sub 0#u64 0#u64).val = 0 by decide]; simp
  · rw [UScalar.val_and, show (core.num.U64.wrapping_sub 0#u64 1#u64).val = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (a := x.val) x.bv.isLt]; simp
theorem on_row_spec (row : Slice U8) (values : Slice U64) (hl : values.val.length = 8 * row.val.length) (hn : row.val.length ≤ 2 ^ 14)
    (h : ∀ x ∈ values.val, x.val < 2 ^ 44) :
    audit.on_row row values ⦃ r => r.val = ∑ n ∈ range (8 * row.val.length), picked row.val values.val n ⦄ := by
  unfold audit.on_row audit.on_row_loop0
  refine Scan.span_loop _ (fun p (s : U64) => s.val = ∑ n ∈ range (8 * p), picked row.val values.val n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' s _ hp e I
    have hp : p.val < row.val.length := by simpa using hp
    simp only [audit.on_row_loop0.body, e, bind_tc_ok]
    step as ⟨bits, eb⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨eight, e8, l8⟩
    have inner : audit.on_row_loop0_loop0 ⟨0#usize, 8#usize⟩ s bits eight ⦃ r =>
        r.val = ∑ n ∈ range (8 * p.val + 8), picked row.val values.val n ⦄ := by
      unfold audit.on_row_loop0_loop0
      refine Scan.span_loop _ (fun j (s : U64) => s.val = ∑ n ∈ range (8 * p.val + j), picked row.val values.val n) _ _ _ _
        (by simp) (by simpa using I) ?_ ?_
      · intro j it it' s _ hj e J
        have hj : j.val < 8 := by simpa using hj
        simp only [audit.on_row_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨x, ex⟩
        step as ⟨a, ea, _⟩
        simp only [Std.lift, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, ?_⟩
        have m := masked x (UScalar.cast .U64 (a &&& 1#u8)) bits j.val (by
          rw [UScalar.cast_val_eq, UScalar.val_and, ea]
          show (_ &&& 2 ^ 1 - 1) % 2 ^ 64 = _
          rw [Nat.and_two_pow_sub_one_eq_mod]; omega)
        have pk : picked row.val values.val (8 * p.val + j.val) = if bits.val.testBit j.val then x.val else 0 := by
          rw [picked, show (8 * p.val + j.val) / 8 = p.val by omega, show (8 * p.val + j.val) % 8 = j.val by omega,
            getElem!_pos row.val p.val hp, ← eb, getElem!_pos values.val _ (by omega), ex]
          simp [e8, List.slice, hi]
        have b := picked_sum (row := row.val) h (8 * p.val + j.val + 1)
        rw [← Nat.add_assoc, sum_range_succ, ← J, pk, ← m] at *
        rw [core.num.U64.wrapping_add_val_eq]
        exact Nat.mod_eq_of_lt (by rw [Draw.size64]; omega)
      · intro it it' s e J
        simp only [audit.on_row_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, J⟩
    step with inner as ⟨r, er⟩
    exact ⟨_, rfl, er⟩
  · intro it it' s e I
    simp only [audit.on_row_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
end Refine.MoulinMajorityFull.Audit
