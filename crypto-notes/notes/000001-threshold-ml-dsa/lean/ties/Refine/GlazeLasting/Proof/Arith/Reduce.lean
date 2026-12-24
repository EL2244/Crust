import Refine.GlazeLasting.Proof.Arith.Products
/-! # The reductions of lanes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

/-- Words c 0, .., c (n - 1) at the weights 2^(27 i). -/
def weighed (n : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range n, 2 ^ (27 * i) * c i
theorem weighed_succ (n c) : weighed (n + 1) c = weighed n c + 2 ^ (27 * n) * c n := sum_range_succ _ _
theorem weighed_congr {n c d} (h : ∀ i < n, c i = d i) : weighed n c = weighed n d := sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem carry_step {m X s' q w carry : ℕ} {c d : ℕ → ℕ} (h : weighed m d + 2 ^ (27 * m) * carry = weighed m c) (hx : X = w + carry) (hs : s' = X % 2 ^ 27) (hq : q = X / 2 ^ 27)
    (hw : c m = w) {d' : ℕ → ℕ} (e : ∀ i < m, d' i = d i) (e' : d' m = s') : weighed (m + 1) d' + 2 ^ (27 * (m + 1)) * q = weighed (m + 1) c := by
  rw [weighed_succ, weighed_succ, weighed_congr e, ← h, e', hw, Nat.mul_succ, pow_add, hs, hq, Nat.add_assoc, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add,
    ← Nat.mul_add, Nat.mod_add_div, hx, Nat.add_comm w]
/-- The words of an array. -/
def at' {n} (s : Array U64 n) (i : ℕ) : ℕ := (s.val[i]!).val
theorem at_set {n} (s : Array U64 n) (i : Usize) (hi : i.val < n.val) (v : U64) (j : ℕ) : at' (s.set i v) j = if j = i.val then v.val else at' s j := by
  unfold at'; rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hi)]; split <;> rfl
theorem carry_nine (x : zq.four.Sums) (k : Usize) (hk : k.val < (4#usize).val) (s) (hB : ∀ i < 9, cell x i k.val ≤ 2 ^ 64 - 2 ^ 38) :
    zq.four.Sums.reduce_loop0_loop0 ⟨0#usize, 9#usize⟩ x k s 0#u64 ⦃ r => x = r.1 ∧ (∀ i < 9, at' r.2.1 i < 2 ^ 27) ∧ r.2.2.val ≤ 2 ^ 37 ∧
      weighed 9 (at' r.2.1) + 2 ^ (27 * 9) * r.2.2.val = weighed 9 (cell x · k.val) ⦄ := by
  unfold zq.four.Sums.reduce_loop0_loop0
  refine index_loop _ (fun m (r : zq.four.Sums × Array U64 10#usize × U64) => x = r.1 ∧ (∀ i < m, at' r.2.1 i < 2 ^ 27) ∧ r.2.2.val ≤ 2 ^ 37 ∧
      weighed m (at' r.2.1) + 2 ^ (27 * m) * r.2.2.val = weighed m (cell x · k.val)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp, by simp [weighed]⟩ ?_ ?_
  · rintro i it it' ⟨_, s, c⟩ hi e ⟨rfl, h1, h2, h3⟩
    have hi' : i.val < 9 := by simpa using hi
    have hi10 : i.val < (10#usize).val := by simp; omega
    simp (disch := first | assumption | decide) only [zq.four.Sums.reduce_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx, upd, lift, low27_eq, srl27]
    have b := hB _ hi'
    have w : (core.num.U64.wrapping_add x.val[i.val]!.val[k.val]! c).val = cell x i.val k.val + c.val := by rw [wadd]; unfold cell at *; dsimp only at h2; omega
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_, ?_, carry_step h3 w (and27 _) (srl_val _ _) rfl (fun j hj => ?_) ?_⟩
    · rw [at_set _ _ hi10]; split
      · rw [and27]; omega
      · exact h1 _ (by omega)
    · have := lt64 (core.num.U64.wrapping_add x.val[i.val]!.val[k.val]! c); rw [srl_val]; omega
    · rw [at_set _ _ hi10, if_neg (by omega)]
    · rw [at_set _ _ hi10, if_pos rfl]
  · rintro it it' ⟨_, s, c⟩ e h
    simp only [zq.four.Sums.reduce_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [nine_val] using h⟩
theorem carry_five (s : Array U64 10#usize) (c : U64) (hs : ∀ i < 10, at' s i < 2 ^ 27) (hc : c.val ≤ 2 ^ 45) :
    zq.four.Sums.reduce_loop0_loop1 ⟨0#usize, 5#usize⟩ s c ⦃ r => (∀ i < 5, at' r.1 i < 2 ^ 27) ∧ r.2.val < 2 ^ 17 ∧
      weighed 5 (at' r.1) + 2 ^ (27 * 5) * r.2.val = weighed 5 (fun i => at' s i + at' s (i + 5) * 81912) + c.val ⦄ := by
  unfold zq.four.Sums.reduce_loop0_loop1
  let d (i : ℕ) := at' s i + at' s (i + 5) * 81912 + if i = 0 then c.val else 0
  refine spec_mono (index_loop _ (fun m (r : Array U64 10#usize × U64) => (∀ i < m, at' r.1 i < 2 ^ 27) ∧ (∀ i, m ≤ i → at' r.1 i = at' s i) ∧
      (if m = 0 then r.2 = c else r.2.val < if m = 1 then 2 ^ 19 else 2 ^ 17) ∧ weighed m (at' r.1) + 2 ^ (27 * m) * (if m = 0 then 0 else r.2.val) = weighed m d)
      (fun r => (∀ i < 5, at' r.1 i < 2 ^ 27) ∧ r.2.val < 2 ^ 17 ∧ weighed 5 (at' r.1) + 2 ^ (27 * 5) * r.2.val = weighed 5 d)
      _ _ _ (by simp) ⟨by simp, by simp, by simp, by simp [weighed]⟩ ?_ ?_) fun r h => ⟨h.1, h.2.1, by rw [h.2.2]; simp [weighed, d, sum_range_succ]; ring⟩
  · rintro i it it' ⟨t, q⟩ hi e ⟨h1, h0, h2, h3⟩
    have hi' : i.val < 5 := by simpa using hi
    have hi10 : i.val < (10#usize).val := by simp; omega
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 5#usize) (by scalar_tac))
    replace hj : j.val = i.val + 5 := by scalar_tac
    have hj10 : j.val < (10#usize).val := by simp; omega
    simp (disch := first | assumption | decide) only [zq.four.Sums.reduce_loop0_loop1.body, e, ej, bind_tc_ok, uncurry_apply_pair, idx, upd, lift, low27_eq, srl27, over_eq]
    dsimp only at h0 h1 h2 h3
    have b1 := hs _ (show i.val < 10 by omega); have b2 := hs _ (show i.val + 5 < 10 by omega)
    have e1 := h0 _ le_rfl; have e2 := h0 (i.val + 5) (by omega)
    have bq : q.val ≤ 2 ^ 45 := by split_ifs at h2 <;> first | omega | (subst h2; omega)
    have w : (core.num.U64.wrapping_add (core.num.U64.wrapping_add t.val[i.val]! (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 t.val[j.val]!)) over17)) q).val =
        at' s i.val + at' s (i.val + 5) * 81912 + q.val := by
      rw [wadd, wadd, wmul, up64, to32, over_val, hj, ← e1, ← e2]; rw [← e1] at b1; rw [← e2] at b2; unfold at' at *
      rw [mod32 (by omega), mod64 (a := _ * _) (by omega), mod64 (a := _ + _ * _) (by omega), mod64 (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, fun j hj => ?_, ?_,
      carry_step (w := d i.val) h3 (w.trans ?_) (and27 _) (by rw [if_neg (by omega)]; exact srl_val _ _) rfl (fun j hj => ?_) ?_⟩
    · rw [at_set _ _ hi10]; split
      · rw [and27]; omega
      · exact h1 _ (by omega)
    · rw [at_set _ _ hi10, if_neg (by omega), h0 _ (by omega)]
    · rw [if_neg (by omega), srl_val, w]; split_ifs at h2 ⊢ <;> omega
    · simp only [d]; split_ifs at h2 ⊢ <;> first | omega | (subst h2; omega)
    · rw [at_set _ _ hi10, if_neg (by omega)]
    · rw [at_set _ _ hi10, if_pos rfl]
  · rintro it it' ⟨t, q⟩ e h
    simp only [zq.four.Sums.reduce_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [show (5#usize).val = 5 by simp] at h
    exact (spec_ok _).2 ⟨_, rfl, h.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩
theorem copy_three (out : Grid .U32 5#usize) (k : Usize) (hk : k.val < (4#usize).val) (s : Array U64 10#usize) :
    zq.four.Sums.reduce_loop0_loop2 ⟨2#usize, 5#usize⟩ out k s ⦃ r => ∀ i < 5, ∀ l, cell r i l = if 2 ≤ i ∧ l = k.val then at' s i % 2 ^ 32 else cell out i l ⦄ := by
  unfold zq.four.Sums.reduce_loop0_loop2
  refine index_loop _ (fun m (r : Grid .U32 5#usize) => 2 ≤ m ∧ ∀ i < 5, ∀ l, cell r i l = if (2 ≤ i ∧ i < m) ∧ l = k.val then at' s i % 2 ^ 32 else cell out i l)
    _ _ _ _ (by simp) ⟨by simp, fun i _ l => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, h1⟩
    have hi10 : i.val < (10#usize).val := by simp at hi ⊢; omega
    simp (disch := first | assumption | decide) only [zq.four.Sums.reduce_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift]
    refine (spec_ok _).2 ⟨_, rfl, by omega, fun j hj l => ?_⟩
    rw [cell_set _ _ _ hi hk, h1 j hj, to32]
    by_cases c : j = i.val
    · subst c; by_cases l = k.val <;> simp [*, at']
    · simp only [c, false_and, if_false, show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' r e ⟨-, h⟩
    simp only [zq.four.Sums.reduce_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi l => by simpa [hi] using h i hi l⟩
/-- What a reduced lane holds. -/
def Lane (b : ℕ) (x : Grid .U32 5#usize) (l : ℕ) (v : ZQ) : Prop := (∀ i < 5, cell x i l < b) ∧
  ((cell x 0 l + 2 ^ 27 * cell x 1 l + 2 ^ 54 * cell x 2 l + 2 ^ 81 * cell x 3 l + 2 ^ 108 * cell x 4 l : ℕ) : ZQ) = v
theorem reduce_four {B s t} (h : IsSums B s t) (hB : B ≤ 2 ^ 64 - 2 ^ 38) : zq.four.Sums.reduce s ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r t ⦄ := by
  unfold zq.four.Sums.reduce zq.four.Sums.reduce_loop0
  rw [lanes_eq]
  refine spec_bind (index_loop _ (fun m (σ : zq.four.Sums × Grid .U32 5#usize) => s = σ.1 ∧ ∀ l < m, Lane (2 ^ 27 + 2 ^ 8) σ.2 l (t l))
    (fun r => ∀ l < 4, Lane (2 ^ 27 + 2 ^ 8) r l (t l)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun r hr => (spec_ok _).2 (isFour_iff.2 hr)
  · rintro k it it' ⟨_, out⟩ hk e ⟨rfl, h1⟩
    have hk' : k.val < 4 := by simpa using hk
    simp only [zq.four.Sums.reduce_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (carry_nine s k hk _ fun i hi => ((isSums_iff.1 h _ hk').1 i hi).trans hB) ?_
    rintro ⟨_, s1, c⟩ ⟨rfl, a1, a2, a3⟩
    simp (disch := first | assumption | decide) only [bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift, low27_eq, srl27, over_eq]
    dsimp only at a1 a2 a3 h1
    have top : (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 (srl c 27))) over17))) over17).val =
        c.val / 2 ^ 27 * 81912 * 81912 := by
      rw [wmul, up64, to32, wmul, up64, to32, srl_val, over_val, mod32 (a := c.val / _) (by omega), mod64 (a := c.val / _ * _) (by omega), mod32 (by omega), mod64 (by omega)]
    have h9 : (9#usize).val < (10#usize).val := by simp
    have up (j : ℕ) := at_set s1 9#usize h9 (c &&& low27) j
    rw [nine_val, and27] at up
    refine spec_bind (carry_five _ _ (fun i hi => by rw [up]; split; omega; exact a1 _ (by omega)) (by rw [top]; omega)) ?_
    rintro ⟨s2, c2⟩ ⟨b1, b2, b3⟩
    simp (disch := first | assumption | decide) only [uncurry_apply_pair]
    refine spec_bind (copy_three _ k hk s2) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => ?_⟩
    simp (disch := first | assumption | decide) only [cell_set] at hr
    dsimp only at b1 b2 b3 ⊢
    by_cases c : l = k.val
    · subst c
      have s0 := b1 0 (by omega); have s1' := b1 1 (by omega); have s2' := b1 2 (by omega); have s3 := b1 3 (by omega); have s4 := b1 4 (by omega)
      have r0 := hr 0 (by omega) k.val; have r1 := hr 1 (by omega) k.val; have r2 := hr 2 (by omega) k.val
      have r3 := hr 3 (by omega) k.val; have r4 := hr 4 (by omega) k.val
      have z0 : (0#usize).val = 0 := rfl
      have z1 : (1#usize).val = 1 := by simp
      have x : (core.num.U64.wrapping_add s2.val[0]! (core.num.U64.wrapping_mul (UScalar.cast .U64 (UScalar.cast .U32 c2)) over17)).val = at' s2 0 + c2.val * 81912 := by
        rw [wadd, wmul, up64, to32, over_val, mod32 (by omega), mod64 (a := _ * _) (by omega)]; unfold at' at *; rw [mod64 (by omega)]
      simp only [z0, z1, and_true, if_true, if_false, to32, and27, wadd _ (srl _ _), srl_val, x, Nat.reduceLeDiff, Nat.reduceEqDiff, zero_ne_one, le_refl] at r0 r1 r2 r3 r4
      rw [show (s2.val[1]!).val = at' s2 1 from rfl, mod64 (by omega), mod32 (by omega)] at r1
      rw [mod32 (by omega)] at r0 r2 r3 r4
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        all_goals omega
      · rw [← (isSums_iff.1 h _ hk').2, show ∑ i ∈ range 9, 2 ^ (27 * i) * cell s i k.val = weighed 9 (cell s · k.val) from rfl, ← a3, r0, r1, r2, r3, r4]
        rw [top] at b3
        simp only [weighed, sum_range_succ, range_zero, sum_empty, up, Nat.reduceEqDiff, if_false, if_true, Nat.reduceAdd, Nat.reduceMul] at b3 ⊢
        refine (cast_eq (k := 8 * c2.val) (l := 0) ?_ (n := at' s2 0 + 2 ^ 27 * at' s2 1 + 2 ^ 54 * at' s2 2 + 2 ^ 81 * at' s2 3 + 2 ^ 108 * at' s2 4 +
          2 ^ 135 * c2.val)).trans (cast_eq (k := 8 * (at' s1 5 + 2 ^ 27 * at' s1 6 + 2 ^ 54 * at' s1 7 + 2 ^ 81 * at' s1 8 + 2 ^ 108 * (c.val % 2 ^ 27)) +
          c.val / 2 ^ 27 * (8 * (2 ^ 135 + 81912))) (l := 0) ?_)
        · clear * -; omega
        · clear * - b3; omega
    · have := h1 l (by omega)
      have same (i) (hi : i < 5) : cell r i l = cell out i l := by rw [hr i hi l]; simp [c]
      exact ⟨fun i hi => same i hi ▸ this.1 i hi, by rw [same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega), same 4 (by omega)]; exact this.2⟩
  · rintro it it' ⟨_, out⟩ e ⟨rfl, h1⟩
    simp only [zq.four.Sums.reduce_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, four_val ▸ h1⟩
end Refine.GlazeLasting.Arith.Own
