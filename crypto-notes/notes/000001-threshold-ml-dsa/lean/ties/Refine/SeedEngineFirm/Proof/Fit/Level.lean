import Refine.SeedEngineFirm.Proof.Fit.Lanes
import Refine.SeedEngineFirm.Proof.Fit.Twos
/-! # The lowest bit at which points modulo 2^n are off -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {t : keys.Terms} {n count : ℕ}

theorem Cells.push {T B : Type} [Inhabited T] {Is : T → B → Prop} {v a k u} (r : Cells Is v k u) (ha : Is a (u k)) : Cells Is (v ++ [a]) (k + 1) u :=
  ⟨by simp [r.1], fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · simpa [List.getElem?_append_left (r.1 ▸ c)] using r.2 i c
    · have : (v ++ [a])[i]! = a := by simp [← r.1]
      rwa [this]⟩
/-- Some word of the list has bit j set. -/
def Set' (g : List U64) (j : ℕ) : Prop := ∃ p < g.length, (g[p]!).val.testBit j = true
theorem less_spec (gap there : Slice U64) (bits any : U64) (hb : bits.val = 2 ^ n - 1) (hn : n ≤ 64) (hl : there.val.length = gap.val.length) :
    firm.fit.less gap there bits any ⦃ a r => Cells (fun (x : U64) (y : Lam n) => x.val < 2 ^ n ∧ (x.val : Lam n) = y) r.val gap.val.length
      (fun p => (gap.val[p]!).val - (there.val[p]!).val) ∧ ∀ j, a.val.testBit j = true ↔ any.val.testBit j = true ∨ Set' r.val j ⦄ := by
  unfold firm.fit.less firm.fit.less_loop
  refine cells_loop (Is := Eq) (Is' := fun (x : U64) (y : Lam n) => x.val < 2 ^ n ∧ (x.val : Lam n) = y) (n := gap.val.length) (u := fun p => gap.val[p]!)
    (fun p => (gap.val[p]!).val - (there.val[p]!).val) (fun s : Slice U64 × U64 => s.1.val)
    (fun k s => ∀ j, s.2.val.testBit j = true ↔ any.val.testBit j = true ∨ ∃ p < k, (s.1.val[p]!).val.testBit j = true) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl⟩ (by simp) ?_ ?_
  · rintro i it it' ⟨x, a⟩ hi e lx hx k
    dsimp only at lx hx k
    simp only [firm.fit.less_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i (by omega), slice_at there i (by omega), Std.lift,
      slice_put x i _ (by omega)]
    refine (spec_ok _).2 ⟨_, _, rfl, Slice.set_val_eq .., ⟨by rw [Scalar.and_low hb]; exact Nat.mod_lt _ (by positivity), ?_⟩, fun j => ?_⟩
    · rw [Scalar.and_low hb, cast_mod_pow (two_pow_L le_rfl), Gr.sub64 (two_pow_L hn), hx]
    · simp only [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, k, Slice.set_val_eq, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left,
        or_assoc]
      rw [getElem!_pos (x.val.set _ _) _ (by simp; omega), List.getElem_set_self]
      exact or_congr_right (or_congr_left (exists_congr fun p => and_congr_right fun hp => by simp [List.getElem!_eq_getElem?_getD, hp.ne']))
  · rintro it it' ⟨x, a⟩ e h k
    simp only [firm.fit.less_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h, by simpa only [Set', h.1] using k⟩
theorem last_lane_spec (gaps : Slice (alloc.vec.Vec U64)) (b : U32) (whole : Bool) (c : Usize) (hb : b.val < 64) (hc : 0 < c.val) :
    firm.fit.last_lane gaps b whole c ⦃ r => (r.val = 0 ∧ ∀ i < gaps.val.length, ¬ Set' (gaps.val[i]!).val b.val) ∨ ∃ i < gaps.val.length,
      ∃ p < (gaps.val[i]!).val.length, ((gaps.val[i]!).val[p]!).val.testBit b.val = true ∧ r.val = if whole then p / 256 else p % c.val ⦄ := by
  have one (g : Slice U64) (l : Usize) : firm.fit.last_in g b whole c l ⦃ r => (r = l ∧ ¬ Set' g.val b.val) ∨
      ∃ p < g.val.length, (g.val[p]!).val.testBit b.val = true ∧ r.val = if whole then p / 256 else p % c.val ⦄ := by
    unfold firm.fit.last_in firm.fit.last_in_loop
    refine index_loop _ (fun k (s : Bool × Usize) => s.1 = whole ∧ ((s.2 = l ∧ ∀ p < k, ¬ (g.val[p]!).val.testBit b.val = true) ∨
      ∃ p < k, (g.val[p]!).val.testBit b.val = true ∧ s.2.val = if whole then p / 256 else p % c.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨w, r⟩ hi e ⟨rfl, k⟩
      simp only [firm.fit.last_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at g i (by simpa using hi), Std.lift]
      step as ⟨a, ha⟩
      have z := low_bit ha rfl
      split <;> rename_i s
      · have set : (g.val[i.val]!).val.testBit b.val = true := by
          by_contra q
          rw [s, Bool.eq_false_iff.2 q] at z
          cases z
        split <;> step as ⟨x, hx⟩ <;> exact ⟨_, rfl, by simp [*], .inr ⟨_, Nat.lt_succ_self _, set, by simp [*]⟩⟩
      · refine (spec_ok _).2 ⟨_, rfl, rfl, k.imp (And.imp_right fun k p hp => ?_) fun ⟨p, hp, k⟩ => ⟨p, by omega, k⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
        exacts [k p hp, fun q => s (UScalar.eq_of_val_eq (by rw [z, q]; rfl))]
    · rintro it it' ⟨w, r⟩ e ⟨-, k⟩
      simp only [firm.fit.last_in_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [Set'] using k⟩
  unfold firm.fit.last_lane firm.fit.last_lane_loop
  refine index_loop _ (fun k (r : Usize) => (r.val = 0 ∧ ∀ i < k, ¬ Set' (gaps.val[i]!).val b.val) ∨ ∃ i < k,
    ∃ p < (gaps.val[i]!).val.length, ((gaps.val[i]!).val[p]!).val.testBit b.val = true ∧ r.val = if whole then p / 256 else p % c.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e k
    simp only [firm.fit.last_lane_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at gaps i (by simpa using hi)]
    step with one (gaps.val[i.val]!).deref r as ⟨x, hx⟩
    rw [deref_val] at hx
    refine ⟨_, rfl, hx.elim (fun ⟨e, no⟩ => e ▸ k.imp (And.imp_right fun k j hj => ?_) fun ⟨j, hj, k⟩ => ⟨j, by omega, k⟩)
      fun k => .inr ⟨_, Nat.lt_succ_self _, k⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [k j hj, no]
  · intro it it' r e k
    simp only [firm.fit.last_lane_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [Slice.len_val, Slice.length] using k⟩
theorem bit_of_point_spec {e m} (he : IsSmall e m) (g : Slice U64) (b : U32) (c l : Usize) (hb : b.val < 64) (hg : g.val.length = m * c.val)
    (hl : l.val < c.val) : firm.fit.bit_of_point e g b c l ⦃ r =>
      elK r = ∑ j ∈ range m, (((g.val[j * c.val + l.val]!).val.testBit b.val).toNat : K) * zeta m ^ j ⦄ := by
  unfold firm.fit.bit_of_point firm.fit.bit_of_point_loop
  have := g.property
  refine bits_loop he (fun j => (g.val[j * c.val + l.val]!).val.testBit b.val) _ (fun j it it' x lt nx => ⟨do
    let p ← j * c; let s ← p + l; let y ← g.index_usize s; let z ← y >>> b; lift (z &&& 1#u64), ?_, ?_⟩)
    fun it it' x nx => by simp [firm.fit.bit_of_point_loop.body, nx]
  · have := Gr.plane_le (count := c.val) lt
    step as ⟨p, hp⟩
    step as ⟨s, hs⟩
    rw [slice_at g s (by omega), bind_tc_ok]
    step as ⟨z, hz⟩
    exact (spec_ok _).2 ((low_bit hz rfl).trans (by rw [hs, hp]))
  · simp [firm.fit.bit_of_point_loop.body, nx, lift]
theorem bit_of_whole_spec (g : Slice U64) (b : U32) (l : Usize) (hb : b.val < 64) (hg : 256 * l.val + 256 ≤ g.val.length) :
    firm.fit.bit_of_whole g b l ⦃ r => elK r = ∑ j ∈ range 256, (((g.val[256 * l.val + j]!).val.testBit b.val).toNat : K) * gen ^ j ⦄ := by
  unfold firm.fit.bit_of_whole firm.fit.bit_of_whole_loop
  have := g.property
  refine spec_bind (index_loop _ (fun i (x : Array U64 4#usize) => ∀ j < 256, (x.val[j / 64]!).val.testBit (j % 64) =
    (decide (j < i) && (g.val[256 * l.val + j]!).val.testBit b.val)) (fun x => ∀ j < 256, (x.val[j / 64]!).val.testBit (j % 64) =
    (g.val[256 * l.val + j]!).val.testBit b.val) _ _ _ (by simp) (fun j _ => by rw [Array.repeat_val, Residue.replicate_zero rfl]; simp) ?_ ?_) fun x hx =>
    (spec_ok _).2 ((elK_bits x).trans (sum_congr rfl fun j hj => by rw [hx j (mem_range.1 hj)]))
  · intro c it it' x hc nx k
    have hc : c.val < 256 := hc
    simp only [firm.fit.bit_of_whole_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨s, hs⟩
    rw [slice_at g s (by omega), bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    have ey := low_bit hz hy
    step as ⟨r, hr⟩
    step as ⟨u, hu⟩
    step as ⟨q, hq⟩
    rw [Gr.aget x q (by show _ < 4; omega), bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases z : j / 64 = q.val
    · rw [ha, z, Residue.set_same _ _ _ (by show _ < 4; omega), hw, UScalar.val_or, Nat.testBit_or, ← z, k j hj, hu, ey, U64.size, U64.numBits,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hs, hp]
      by_cases z' : j = c.val
      · subst z'; rw [hr]; cases (g.val[256 * l.val + c.val]!).val.testBit b.val <;> simp; omega
      · have : (decide (j % 64 ≥ r.val) && ((g.val[256 * l.val + c.val]!).val.testBit b.val).toNat.testBit (j % 64 - r.val)) = false := by
          by_cases k : j % 64 ≥ r.val
          · rw [Nat.testBit_lt_two_pow ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow (by omega))), Bool.and_false]
          · simp [k]
        rw [this, Bool.and_false, Bool.or_false, show decide (j < c.val) = decide (j < c.val + 1) from decide_eq_decide.2 (by omega)]
    · rw [ha, Residue.set_other _ _ _ (Ne.symm z), k j hj, show decide (j < c.val) = decide (j < c.val + 1) from decide_eq_decide.2 (by omega)]
  · intro it it' x nx k
    simp only [firm.fit.bit_of_whole_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by rw [k j hj, decide_eq_true (show j < (256#usize : Usize).val from hj), Bool.true_and]⟩

end Refine.SeedEngineFirm.Proof.Fit
