import Refine.Gauss.Proof.Base
/-! # Sums of numbers in columns: the magnitude, the ladder and the offset -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-! ## Numbers -/
theorem num_not (f : ℕ → Bool) (n : ℕ) : num (fun t => !f t) n + num f n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_succ, num_succ, pow_succ]; cases f n <;> simp <;> omega
theorem num_three (f : ℕ → Bool) (j k : ℕ) (h : j + k ≤ 24) : num f 24 = num f j + 2 ^ j * (num (fun t => f (j + t)) k +
    2 ^ k * num (fun t => f (j + (k + t))) (24 - j - k)) := by
  rw [← num_add (fun t => f (j + t)), ← num_add, show j + (k + (24 - j - k)) = 24 by omega]
theorem num_shift {f g : ℕ → Bool} {l : ℕ} (hl : l + 4 ≤ 24) (h1 : ∀ b < l, f b = false) (h2 : ∀ c < 4, f (l + c) = g c)
    (h3 : ∀ b, l + 4 ≤ b → b < 24 → f b = false) : num f 24 = 2 ^ l * num g 4 := by
  rw [num_three f l 4 hl, num_false h1, num_congr h2, num_false fun t ht => h3 _ (by omega) (by omega)]; simp
theorem num_signed {f m : ℕ → Bool} {j : ℕ} {s : Bool} (hj : j ≤ 12) (h1 : ∀ b < j, f b = false)
    (h2 : ∀ b < 8, f (j + b) = (m b ^^ s)) (h3 : ∀ b, j + 8 ≤ b → b < 24 → f b = s) :
    num f 24 = if s then 2 ^ 24 - 2 ^ j * (num m 8 + 1) else 2 ^ j * num m 8 := by
  rw [num_three f j 8 (by omega), num_false h1, num_congr h2,
    num_congr (g := fun _ => s) fun t ht => h3 _ (by omega) (by omega)]
  cases s
  · rw [num_false (f := fun _ => false) fun _ _ => rfl]; simp
  · have a := num_not m 8
    have b := num_not (fun _ => false) (24 - j - 8)
    rw [num_false (f := fun _ => false) fun _ _ => rfl] at b
    simp only [Bool.xor_true, Bool.not_false, if_true] at a b ⊢
    generalize num (fun t => !m t) 8 = u at a ⊢
    generalize num (fun _ => true) (24 - j - 8) = v at b ⊢
    generalize num m 8 = w at a ⊢
    interval_cases j <;> omega
/-- The number of set bits among f 0 to f (m - 1). -/
def tally (f : ℕ → Bool) (m : ℕ) : ℕ := ∑ r ∈ range m, if f r then 1 else 0
theorem tally_le (f : ℕ → Bool) (m : ℕ) : tally f m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => unfold tally at ih ⊢; rw [sum_range_succ]; split_ifs <;> omega
/-- The ladder's sum over the first l levels. -/
def climbed (m : List ℕ) (bit : ℕ → Bool) (l : ℕ) : ℕ :=
  ∑ k ∈ range l, 2 ^ k * tally (fun i => bit ((m.take k).sum + i)) (m.getD k 0)
theorem list_sum (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem ladSum_climbed (m : List ℕ) (bit : ℕ → Bool) : ladSum m bit = climbed m bit m.length := by
  simp only [ladSum, climbed, tally, list_sum]
  push_cast; rfl
theorem take_succ (m : List ℕ) (l : ℕ) (h : l < m.length) : (m.take (l + 1)).sum = (m.take l).sum + m.getD l 0 := by
  rw [List.sum_take_succ _ _ h, List.getD_eq_getElem _ _ h]
theorem take_le (m : List ℕ) (l : ℕ) : (m.take l).sum ≤ m.sum := by
  rw [← List.sum_take_add_sum_drop m l]; omega
theorem take_small {B : Blk} (h : Narrow B) (l : ℕ) (hl : l ≤ B.m.length) : (B.m.take l).sum ≤ 14 * l := by
  induction l with
  | zero => simp
  | succ l ih => have := h.small l; rw [take_succ _ _ hl]; have := ih (by omega); omega

theorem col_lt (y : Number) (z : Col) : col y z < 2 ^ 24 := num_lt _ 24

/-! ## The functions -/
theorem add_spec (y x : Number) : sampler.add y x ⦃ r => ∀ z, col r z = (col y z + col x z) % 2 ^ 24 ⦄ := by
  unfold sampler.add sampler.add_loop
  refine range_loop _ 24 (fun i (r : Number × Four) => (∀ b, i ≤ b → r.1.val[b]! = y.val[b]!) ∧ ∀ z,
    num (fun b => fb r.1.val[b]! z) i + (if fb r.2 z then 2 ^ i else 0) =
      num (fun b => fb y.val[b]! z) i + num (fun b => fb x.val[b]! z) i) _ _ (y, sampler.ZERO) rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨u, c⟩ hi e ⟨h1, h2⟩
    simp only [sampler.add_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨p, hp⟩
    step with at_spec as ⟨q, hq⟩
    step as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step with put_spec as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨c1, hc1⟩
    refine ⟨_, rfl, fun b hb => ?_, fun z => ?_⟩
    · dsimp only; rw [ha1, if_neg (by omega)]; exact h1 b (by omega)
    · have k := h2 z
      dsimp only at k h1 ⊢
      rw [num_succ, num_succ, num_succ, num_congr (g := fun b => fb u.val[b]! z) fun t ht => by rw [ha1, if_neg (by omega)],
        ha1, if_pos rfl, ha, hc1, ha2, ha3, hs, ← h1 _ le_rfl, ← hp, ← hq, pow_succ]
      revert k
      cases fb p z <;> cases fb q z <;> cases fb c z <;> simp <;> omega
  · rintro it ⟨u, c⟩ e ⟨-, h⟩
    simp only [sampler.add_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun z => ?_⟩
    have k := h z
    have l := num_lt (fun b => fb u.val[b]! z) 24
    show num (fun b => fb u.val[b]! z) 24 = (num (fun b => fb y.val[b]! z) 24 + num (fun b => fb x.val[b]! z) 24) % 2 ^ 24
    dsimp only at k
    split_ifs at k <;> omega
theorem magnitude_low (planes : Planes) (L g : Usize) (entry : Array Four 104#usize) (below sign : Four) (j : Usize)
    (y : Number) (hL : L.val ≤ 60) (hg : g.val + 3 < L.val) (hj : j.val ≤ 12) :
    sampler.magnitude_loop0 ⟨0#usize, 8#usize⟩ planes L g entry below sign j y ⦃ r => (∀ b < j.val, r.val[b]! = y.val[b]!) ∧
      ∀ b < 8, ∀ z : Col, fb r.val[j.val + b]! z =
        ((if fb below z then plane planes z.2 (L.val * b + (g.val + z.1)) else fb entry.val[96 + b]! z) ^^ fb sign z) ⦄ := by
  unfold sampler.magnitude_loop0
  refine range_loop _ 8 (fun i (r : Number) => (∀ b < j.val, r.val[b]! = y.val[b]!) ∧
      ∀ b < i, ∀ z : Col, fb r.val[j.val + b]! z =
        ((if fb below z then plane planes z.2 (L.val * b + (g.val + z.1)) else fb entry.val[96 + b]! z) ^^ fb sign z))
    _ _ y rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    have hm : L.val * i.val ≤ 60 * 7 := Nat.mul_le_mul hL (by omega)
    simp only [sampler.magnitude_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨i3, e3⟩
    step with at_spec as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨m, hm⟩
    step as ⟨a4, ha4⟩
    step as ⟨i4, e4⟩
    step with put_spec as ⟨a5, ha5⟩
    refine ⟨_, rfl, fun b hb => ?_, fun b hb z => ?_⟩
    · rw [ha5, if_neg (by omega)]; exact h1 b hb
    · rw [ha5]
      split_ifs with k k' k'
      all_goals first
        | (have := h2 b (by omega) z; simp only [k', if_true, if_false, Bool.false_eq_true] at this; exact this)
        | skip
      all_goals
        obtain rfl : b = i.val := by omega
        rw [ha4, hm, ha3, ha, ha2, hx, ha1, e3, e2, e1, mul_one, add_assoc]
        simp [k']
  · rintro it u e h
    simp only [sampler.magnitude_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem magnitude_high (sign : Four) (k : Usize) (y : Number) (hk : k.val ≤ 24) :
    sampler.magnitude_loop1 ⟨k, 24#usize⟩ sign y
      ⦃ r => (∀ b < k.val, r.val[b]! = y.val[b]!) ∧ ∀ b, k.val ≤ b → b < 24 → r.val[b]! = sign ⦄ := by
  unfold sampler.magnitude_loop1
  refine range_loop _ 24 (fun i (r : Number) => k.val ≤ i ∧ (∀ b < k.val, r.val[b]! = y.val[b]!) ∧
    ∀ b, k.val ≤ b → b < i → r.val[b]! = sign) _ _ y rfl hk ⟨le_rfl, fun _ _ => rfl, fun b h h' => by dsimp only at h'; omega⟩ ?_ ?_
  · rintro i it it' u hi e ⟨h0, h1, h2⟩
    simp only [sampler.magnitude_loop1.body, e, bind_tc_ok]
    step with put_spec as ⟨a, ha⟩
    refine ⟨_, rfl, by omega, fun b hb => ?_, fun b hb hb' => ?_⟩
    · rw [ha, if_neg (by omega)]; exact h1 b hb
    · rw [ha]; split_ifs with k
      · rfl
      · exact h2 b hb (by omega)
  · rintro it u e h
    simp only [sampler.magnitude_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.2⟩
theorem magnitude_spec (planes : Planes) (L g : Usize) (entry : Array Four 104#usize) (below sign : Four) (j : Usize)
    (y : Number) (e : Col → ℕ) (hL : L.val ≤ 60) (hg : g.val + 3 < L.val) (hj : j.val ≤ 12)
    (he : ∀ b < 104, ∀ z, fb entry.val[b]! z = (e z).testBit b) (hy : ∀ b < j.val, ∀ z, fb y.val[b]! z = false) :
    sampler.magnitude planes L g entry below sign j y ⦃ r => ∀ z : Col, ∀ mag,
      mag = (if fb below z then index L.val (plane planes z.2) (g.val + z.1) else e z / 2 ^ 96 % 256) →
      col r z = if fb sign z then 2 ^ 24 - 2 ^ j.val * (mag + 1) else 2 ^ j.val * mag ⦄ := by
  unfold sampler.magnitude
  refine spec_bind (magnitude_low planes L g entry below sign j y hL hg hj) fun y1 ⟨h1, h2⟩ => ?_
  step as ⟨k, hk⟩
  refine spec_mono (magnitude_high sign k y1 (by omega)) fun r ⟨h3, h4⟩ z mag hm => ?_
  have : mag = num (fun b => if fb below z then plane planes z.2 (L.val * b + (g.val + z.1)) else fb entry.val[96 + b]! z) 8 := by
    rw [hm]; split_ifs
    · exact bitsNat_eq _ _ _
    · rw [show 256 = 2 ^ 8 from rfl, ← num_testBit]
      exact num_congr fun t ht => by rw [he _ (by omega), Nat.testBit_div_two_pow, add_comm]
  rw [this]
  exact num_signed hj (fun b hb => by rw [h3 b (by omega), h1 b hb, hy b hb])
    (fun b hb => by rw [h3 _ (by omega), h2 b hb]) fun b hb hb' => by rw [h4 b (by omega) hb']
theorem bump_spec (n : Array Four 4#usize) (x : Four) :
    sampler.bump n x ⦃ r => ∀ z, col r z = (col n z + if fb x z then 1 else 0) % 16 ⦄ := by
  unfold sampler.bump
  iterate 7 (step with at_spec as ⟨_, h⟩; subst h; step)
  intro z
  show num _ 4 = (num _ 4 + _) % 16
  simp only [num_succ, num_zero, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, *]
  cases fb n.val[0]! z <;> cases fb n.val[1]! z <;> cases fb n.val[2]! z <;> cases fb n.val[3]! z <;> cases fb x z <;> rfl
theorem ones_spec (planes : Planes) (p step m : Usize) (hm : m.val ≤ 14) (hr : ∀ r < m.val, p.val + step.val * r + 3 < 7616) :
    sampler.ones planes p step m
      ⦃ r => ∀ z : Col, col r z = tally (fun i => plane planes z.2 (p.val + step.val * i + z.1)) m.val ⦄ := by
  unfold sampler.ones sampler.ones_loop
  refine range_loop _ m.val (fun i (r : Array Four 4#usize) => ∀ z : Col,
    col r z = tally (fun i => plane planes z.2 (p.val + step.val * i + z.1)) i) _ _ _ rfl (by simp)
    (fun z => num_false fun t ht => by rw [repeat_at _ _ _ ht, fb_zero]) ?_ ?_
  · rintro i it it' u hi e h
    simp only [sampler.ones_loop.body, e, bind_tc_ok]
    have := hr _ hi
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    refine spec_bind (bump_spec u x) fun r k => ?_
    rw [spec_ok]
    refine ⟨_, rfl, fun z => ?_⟩
    have l := tally_le (fun i => plane planes z.2 (p.val + step.val * i + z.1)) (i.val + 1)
    rw [k, h, hx, e2, e1, mul_one]
    unfold tally at l ⊢
    rw [sum_range_succ] at l ⊢
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt l (by omega))
  · rintro it u e h
    simp only [sampler.ones_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem climb_spec (planes : Planes) (w : width.Width) (p step : Usize) (y : Number) (B : Blk) (hw : WidthIs w B)
    (hp : p.val ≤ 8000) (hs : step.val ≤ 60) (hr : ∀ r < B.m.sum, p.val + step.val * r + 3 < 7616) :
    sampler.climb planes w p step y ⦃ r => ∀ z : Col, (col r z : ℤ) =
      (col y z + ladSum B.m fun r => plane planes z.2 (p.val + step.val * r + z.1)) % 2 ^ 24 ⦄ := by
  unfold sampler.climb sampler.climb_loop
  have few := hw.fit.few
  refine range_loop _ B.m.length (fun i (r : Usize × Number) => r.1.val = p.val + step.val * (B.m.take i).sum ∧ ∀ z : Col,
    col r.2 z = (col y z + climbed B.m (fun r => plane planes z.2 (p.val + step.val * r + z.1)) i) % 2 ^ 24) _ _ (p, y)
    hw.levels (by simp) ⟨by simp, fun z => by
      show col y z = (col y z + 0) % 2 ^ 24
      rw [add_zero, Nat.mod_eq_of_lt (col_lt y z)]⟩ ?_ ?_
  · rintro l it it' ⟨q, u⟩ hl e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [sampler.climb_loop.body, e, Std.lift, bind_tc_ok]
    step with at_spec as ⟨i, hi⟩
    generalize hm : core.convert.num.FromUsizeU8.from i = m
    have hm' : m.val = B.m.getD l.val 0 := by rw [← hw.ladder _ (by omega), ← hi, ← hm]; simp
    have t1 := take_succ B.m l.val hl
    have t2 := take_le B.m (l.val + 1)
    have t3 := take_small hw.fit (l.val + 1) hl
    refine spec_bind (ones_spec planes q step m (hm' ▸ hw.fit.small _) fun r h => ?_) fun n hn => ?_
    · rw [h1, add_assoc p.val, ← mul_add]; exact hr _ (by omega)
    step with at_spec as ⟨a1, k1⟩
    step with put_spec as ⟨x1, j1⟩
    step with at_spec as ⟨a2, k2⟩
    step as ⟨i1, e1⟩
    step with put_spec as ⟨x2, j2⟩
    step with at_spec as ⟨a3, k3⟩
    step as ⟨i2, e2⟩
    step with put_spec as ⟨x3, j3⟩
    step with at_spec as ⟨a4, k4⟩
    step as ⟨i3, e3⟩
    step with put_spec as ⟨x4, j4⟩
    refine spec_bind (add_spec u x4) fun y1 hy => ?_
    refine spec_bind (wipe_fours n) fun _ _ => spec_bind (wipe_fours x4) fun _ _ => ?_
    have b1 : step.val * m.val ≤ 60 * 14 := Nat.mul_le_mul hs (hm' ▸ hw.fit.small _)
    have b2 : step.val * (B.m.take l.val).sum ≤ 60 * 168 := Nat.mul_le_mul hs (by omega)
    step as ⟨i4, e4⟩
    step as ⟨p1, e5⟩
    refine ⟨_, rfl, by dsimp only; rw [e5, e4, h1, t1, hm', mul_add, add_assoc], fun z => ?_⟩
    have away : ∀ b < 24, b < l.val ∨ l.val + 4 ≤ b → fb x4.val[b]! z = false := fun b hb hb' => by
      rw [j4, if_neg (by omega), j3, if_neg (by omega), j2, if_neg (by omega), j1, if_neg (by omega), repeat_at _ _ _ hb, fb_zero]
    have hx : col x4 z = 2 ^ l.val * col n z := by
      refine num_shift (by omega) (fun b hb => away b (by omega) (.inl hb)) (fun c hc => ?_) fun b hb hb' => away b hb' (.inr hb)
      rw [j4, j3, j2, j1, e3, e2, e1, k1, k2, k3, k4]
      interval_cases c <;> simp
    dsimp only
    rw [hy, h2, hx, hn, Nat.mod_add_mod, climbed, climbed, sum_range_succ, ← hm', h1, add_assoc]
    simp only [mul_add, add_assoc]
  · rintro it ⟨q, u⟩ e ⟨-, h⟩
    simp only [sampler.climb_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun z => ?_⟩
    rw [h z, ladSum_climbed, Int.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
theorem constant_spec (v : U32) : sampler.constant v ⦃ r => ∀ z, col r z = v.val % 2 ^ 24 ⦄ := by
  unfold sampler.constant sampler.constant_loop
  refine range_loop _ 24 (fun i (r : Number) => ∀ b < 24, ∀ z, fb r.val[b]! z = (decide (b < i) && v.val.testBit b)) _ _ _ rfl
    (by simp) (fun b hb z => by rw [repeat_at _ _ _ hb, fb_zero]; simp) ?_ ?_
  · rintro i it it' u hi e h
    simp only [sampler.constant_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have bit : v.val.testBit i.val = decide (i2.val = 1) := by
      have : i2.val = i1.val % 2 ^ 1 := by rw [e2]; exact Scalar.and_low (k := 1) rfl
      rw [this, e1, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, pow_one]
    split
    · rename_i k
      step with put_spec as ⟨a, ha⟩
      refine ⟨_, rfl, fun b hb z => ?_⟩
      rw [ha]; split_ifs with c
      · rw [c, bit, k]; simp
      · rw [h b hb]; congr 1; simp; omega
    · rename_i k
      rw [spec_ok]
      refine ⟨_, rfl, fun b hb z => ?_⟩
      rw [h b hb]
      by_cases c : b = i.val
      · have : i2.val ≠ 1 := fun e => k (UScalar.eq_of_val_eq e)
        rw [c, bit]; simp [this]
      · congr 1; simp; omega
  · rintro it u e h
    simp only [sampler.constant_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun z => ?_⟩
    rw [← num_testBit]
    exact num_congr fun t ht => by rw [h t ht]; simp [show t < 24 from ht]
end Refine.Gauss
