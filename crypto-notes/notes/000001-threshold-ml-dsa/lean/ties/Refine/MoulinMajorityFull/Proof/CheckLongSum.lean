import Refine.MoulinMajorityFull.Proof.CheckField
import Rust.MoulinMajorityFull.Funs.EngineCheck
open Moulin Moulin.Engine moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {a b : U128} {A B k : ℕ} {u v : Moulin.Fp} {x : Kp} {y : U64} {s t : E4} {l : check.Long}

def Acc (B : ℕ) (x : U128) (u : Moulin.Fp) : Prop := x.val ≤ B ∧ (x.val : Moulin.Fp) = u
theorem wrap_add (ha : Acc A a u) (hb : Acc B b v) (h : A + B < 2 ^ 128) : Acc (A + B) (core.num.U128.wrapping_add a b) (u + v) := by
  have e : (core.num.U128.wrapping_add a b).val = a.val + b.val := by
    have := ha.1; have := hb.1
    rw [core.num.U128.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    simp only [UScalar.size, UScalarTy.numBits]; omega
  exact ⟨by have := ha.1; have := hb.1; omega, by rw [e, Nat.cast_add, ha.2, hb.2]⟩
theorem lift_add (ha : Acc A a u) (hb : Acc B b v) (h : A + B < 2 ^ 128) :
    lift (core.num.U128.wrapping_add a b) ⦃ r => Acc (A + B) r (u + v) ⦄ := by
  simp only [lift, spec_ok]; exact wrap_add ha hb h
theorem Acc.mono (h : Acc A a u) (e : A ≤ B) (e' : u = v) : Acc B a v := ⟨h.1.trans e, h.2.trans e'⟩
theorem acc_times {a b : U64} (ha : IsP a u) (hb : IsP b v) : field.Fp.times a b ⦃ r => Acc (2 ^ 88) r (u * v) ⦄ := fp_times ha hb
theorem part_add (s t : E4) (c : ℕ) : part (s + t) c = part s c + part t c := by
  unfold part nth; split <;> simp
theorem part_smul (u : Moulin.Fp) (s : E4) (c : ℕ) : part (u • s) c = part s c * u := by
  unfold part nth; split <;> simp [mul_comm]
theorem part_zero (c : ℕ) : part 0 c = 0 := by unfold part nth; split <;> simp

theorem long_default : check.Long.Insts.CoreDefaultDefault.default ⦃ r => LongIs 0 r 0 ⦄ := by
  unfold check.Long.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [bind_tc_ok, spec_ok, LongIs]
  rw [Array.repeat_val]
  exact Tab.replicate (n := 8) fun i _ => by
    have : (0#u128).val = 0 := rfl
    exact ⟨this.le.trans (Nat.zero_le _), by rw [part_zero]; exact Nat.cast_zero⟩
theorem along_spec {row : Array U64 8#usize} {g : ℕ → Moulin.Fp} (hr : Tab IsP row.val 8 g) (hx : Is4 x s) :
    check.along row x ⦃ r => Acc (2 ^ 91) r (∑ d ∈ range 8, g d * part s d) ⦄ := by
  have hx := is4_iff.1 hx
  unfold check.along check.along_loop
  refine span_loop _ (fun n (r : Kp × U128) => r.1 = x ∧ Acc (n * 2 ^ 88) r.2 (∑ d ∈ range n, g d * part s d)) _ _ _ _
    (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, r⟩ _ hi e ⟨rfl, h⟩
    have hi : i.val < 8 := hi
    simp only [check.along_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_array _ _ hr hi) fun _ a => spec_bind (tab_array _ _ hx hi) fun _ b => ?_
    refine spec_bind (acc_times a b) fun _ c => spec_bind (lift_add h c (by omega)) fun _ d => ?_
    exact (spec_ok _).2 ⟨_, rfl, rfl, d.mono (by omega) (sum_range_succ _ _).symm⟩
  · rintro it it' ⟨_, r⟩ e ⟨rfl, h⟩
    simp only [check.along_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.mono (by decide) rfl⟩
theorem add_scaled_spec (hl : LongIs k l t) (hx : Is4 x s) (hy : IsP y u) (hk : k ≤ 2 ^ 25) :
    check.Long.add_scaled l x y ⦃ r => LongIs (k + 1) r (t + u • s) ⦄ := by
  have hx := is4_iff.1 hx
  have hl : Tab (Acc (k * 2 ^ 91)) l.sums.val 8 (part t) := hl
  unfold check.Long.add_scaled check.Long.add_scaled_loop
  refine span_loop _ (fun n (r : check.Long × Kp) => r.2 = x ∧ Midway (Acc (k * 2 ^ 91)) (part t) (Acc ((k + 1) * 2 ^ 91))
    (part (t + u • s)) r.1.sums.val 8 n) _ _ _ _ (by simp) ⟨rfl, .zero hl⟩ ?_ ?_
  · rintro i it it' ⟨r, _⟩ _ hi e ⟨rfl, h⟩
    have hi : i.val < 8 := hi
    simp only [check.Long.add_scaled_loop.body, e, bind_tc_ok]
    refine spec_bind (mid_array _ _ h hi) fun _ a => spec_bind (tab_array _ _ hx hi) fun _ b => ?_
    refine spec_bind (acc_times b hy) fun _ c => spec_bind (lift_add a c (by omega)) fun _ d => ?_
    step as ⟨w, hw⟩
    exact ⟨_, rfl, rfl, by simpa [hw] using h.set rfl (d.mono (by omega) (by rw [part_add, part_smul]))⟩
  · rintro it it' ⟨r, _⟩ e ⟨rfl, h⟩
    simp only [check.Long.add_scaled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩
theorem add_under_spec {m : Array (Array U64 8#usize) 8#usize} {w : E4} (hl : LongIs k l t) (hx : Is4 x s) (hm : IsMatrix m w)
    (hk : k ≤ 2 ^ 25) : check.Long.add_under l x m ⦃ r => LongIs (k + 1) r (t + w * s) ⦄ := by
  obtain ⟨e, hm, he⟩ := hm
  have hl : Tab (Acc (k * 2 ^ 91)) l.sums.val 8 (part t) := hl
  unfold check.Long.add_under check.Long.add_under_loop
  refine span_loop _ (fun n (r : check.Long) => Midway (Acc (k * 2 ^ 91)) (part t) (Acc ((k + 1) * 2 ^ 91)) (part (t + w * s))
    r.sums.val 8 n) _ _ _ _ (by simp) (.zero hl) ?_ ?_
  · intro i it it' r _ hi en h
    have hi : i.val < 8 := hi
    simp only [check.Long.add_under_loop.body, en, bind_tc_ok]
    refine spec_bind (mid_array _ _ h hi) fun _ a => spec_bind (tab_array _ _ hm hi) fun _ b => ?_
    refine spec_bind (along_spec b hx) fun _ c => spec_bind (lift_add a c (by omega)) fun _ d => ?_
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simpa [hv] using h.set rfl (d.mono (by omega) (by rw [part_add, he s _ hi]))⟩
  · intro it it' r en h
    simp only [check.Long.add_under_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩
theorem long_reduced_spec (hl : LongIs k l t) (hk : k ≤ 2 ^ 26) : check.Long.reduced l ⦃ r => Is4 r t ⦄ := by
  have hl : Tab (Acc (k * 2 ^ 91)) l.sums.val 8 (part t) := hl
  unfold check.Long.reduced check.Long.reduced_loop
  refine spec_bind (span_loop _ (fun n (r : Array U64 8#usize) => Upto IsP r.val 8 n (part t)) (fun r => Tab IsP r.val 8 (part t))
    _ _ _ (by simp) (.zero (by simp)) ?_ ?_) fun r hr => (spec_ok _).2 (is4_iff.2 hr)
  · intro i it it' r _ hi e h
    have hi : i.val < 8 := hi
    simp only [check.Long.reduced_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_array _ _ hl hi) fun _ a => ?_
    refine spec_bind (fp_reduce_sum _ (by have := a.1; omega)) fun _ d => ?_
    rw [a.2] at d
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simpa [hv] using h.set rfl d⟩
  · intro it it' r e h
    simp only [check.Long.reduced_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩
end Refine.MoulinMajorityFull.Check
