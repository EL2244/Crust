import Refine.GlazeJoined.Proof.Nonce.Words
/-! # The half table of the rounding, and the place of a word in it -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze.Normal (mass)

def weightAt (j : ℕ) : ℕ := (nats glaze.tables.ROUND.val)[j]!
theorem mass_mono {i j : ℕ} (h : i ≤ j) : mass i ≤ mass j := sum_le_sum_of_subset (range_mono (by omega))
theorem mass_zero : mass 0 = weightAt 224 := by simp [mass, weightAt]
theorem mass_next (j : ℕ) : mass (j + 1) = mass j + weightAt (((j + 1 : ℕ) : ℤ) - 224).natAbs := mass_succ j
attribute [local irreducible] mass weightAt
theorem mass_sym (i : ℕ) (h : i ≤ 447) : mass i + mass (447 - i) = mass 448 := by
  induction i with
  | zero => have := mass_next 447; have := mass_zero; norm_num at *; omega
  | succ i ih =>
    have a := mass_next i
    have b := mass_next (447 - (i + 1))
    rw [show 447 - (i + 1) + 1 = 447 - i by omega] at b
    rw [show (((447 - i : ℕ) : ℤ) - 224).natAbs = (((i + 1 : ℕ) : ℤ) - 224).natAbs by omega] at b
    have := ih (by omega)
    omega
theorem mass_small : mass 211 < 2 ^ 126 := by unfold mass glaze.tables.ROUND; decide +kernel
/-- The rounder holds the sums below the middle, and the total. -/
structure IsFast (r : nonce.Rounder) : Prop where
  small : ∀ i < 212, (r.high.val[i]!).val * 2 ^ 63 + (r.low.val[i]!).val = mass i ∧ (r.low.val[i]!).val < 2 ^ 63
  large : ∀ i < 12, (r.large.val[i]!).val = mass (212 + i)
  total : r.total.val = mass 448
theorem half64 : core.num.U64.MAX >>> 1#i32 ⦃ m => m.val = 2 ^ 63 - 1 ⦄ := by
  step as ⟨m, e⟩
  rw [e]; simp [core.num.U64.MAX, U64.rMax, Nat.shiftRight_eq_div_pow]

theorem new_spec : nonce.Rounder.new ⦃ r => IsFast r ⦄ := by
  have hR := REACH_val; have hS := SMALL_val
  have get (i : Usize) (x : U128) (hi : i.val < 225) (e : x = glaze.tables.ROUND.val[i.val]!) : x.val = weightAt i.val := by
    rw [e, weightAt, getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi)]; simp [nats]
  have loop : nonce.Rounder.new_loop ⟨0#usize, nonce.REACH⟩ (Array.repeat 212#usize 0#u64) (Array.repeat 212#usize 0#u64)
      (Array.repeat 12#usize 0#u128) 0#u128 ⦃ h l a s => (∀ i < 212, (h.val[i]!).val * 2 ^ 63 + (l.val[i]!).val = mass i ∧ (l.val[i]!).val < 2 ^ 63) ∧
        (∀ i < 12, (a.val[i]!).val = mass (212 + i)) ∧ s.val = mass 223 ⦄ := by
    unfold nonce.Rounder.new_loop
    refine index_loop _ (fun k (s : Std.Array U64 212#usize × Std.Array U64 212#usize × Std.Array U128 12#usize × U128) =>
      (∀ i < min k 212, (s.1.val[i]!).val * 2 ^ 63 + (s.2.1.val[i]!).val = mass i ∧ (s.2.1.val[i]!).val < 2 ^ 63) ∧
      (∀ i, 212 + i < k → (s.2.2.1.val[i]!).val = mass (212 + i)) ∧ s.2.2.2.val + weightAt ((k : ℤ) - 224).natAbs = mass k) _ _ _ _ (by simp)
      ⟨fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), (Nat.zero_add _).trans mass_zero.symm⟩ ?_ ?_
    · rintro i it it' ⟨h, l, a, s⟩ hi e ⟨a1, a2, a3⟩
      have hi : i.val < 224 := hR ▸ hi
      dsimp only at a1 a2 a3
      simp only [nonce.Rounder.new_loop.body, e, bind_tc_ok, lift]
      step as ⟨j, ej⟩
      step with read_spec glaze.tables.ROUND j (by simp; omega) as ⟨x, ex⟩
      have vx := get j x (by omega) ex
      rw [show j.val = ((i.val : ℤ) - 224).natAbs by omega] at vx
      have top := mass_le (j := i.val) (by omega)
      have hm := max128
      step as ⟨t, et⟩
      have vt : t.val = mass i.val := by omega
      have nx := mass_next i.val
      split_ifs with c
      · have c : i.val < 212 := by scalar_tac
        have := mass_mono (show i.val ≤ 211 by omega); have := mass_small
        step as ⟨u, eu⟩
        step with half64 as ⟨m, em⟩
        step as ⟨h', eh⟩
        step as ⟨l', el⟩
        refine ⟨_, rfl, fun k hk => ?_, fun k hk => a2 k (by omega), by dsimp only; push_cast at *; omega⟩
        dsimp only
        rw [eh, el, set_get _ _ _ _ (by simpa using c), set_get _ _ _ _ (by simpa using c)]
        split_ifs with d
        · rw [and_low (k := 63) em, c64, c64, eu, Nat.shiftRight_eq_div_pow, d]; simp; omega
        · exact a1 k (by omega)
      · have c : 212 ≤ i.val := by scalar_tac
        step as ⟨u, eu⟩
        step as ⟨a', ea⟩
        refine ⟨_, rfl, fun k hk => a1 k (by omega), fun k hk => ?_, by dsimp only; push_cast at *; omega⟩
        dsimp only
        rw [ea, set_get _ _ _ _ (by simp; omega)]
        split_ifs with d
        · rw [vt]; congr 1; omega
        · exact a2 k (by omega)
    · rintro it it' ⟨h, l, a, s⟩ e ⟨a1, a2, a3⟩
      simp only [nonce.Rounder.new_loop.body, e, bind_tc_ok]
      rw [hR] at a1 a2 a3
      have := mass_next 223
      refine (spec_ok _).2 ⟨_, rfl, fun i hi => a1 i (by omega), fun i hi => a2 i (by omega), ?_⟩
      dsimp only at a3 ⊢; norm_num at a3 this; omega
  unfold nonce.Rounder.new
  step with loop as ⟨h, l, a, s, a1, a2, a3⟩
  have b1 := mass_sym 223 (by omega); have b2 := mass_next 223; have b3 := mass_top; have hm := max128
  norm_num at b1 b2
  step as ⟨t, et⟩
  step with read_spec glaze.tables.ROUND 0#usize (by simp) as ⟨x, ex⟩
  have vx := get 0#usize x (by simp) ex
  simp only [show (0#usize).val = 0 from rfl] at vx
  step as ⟨u, eu⟩
  exact ⟨a1, a2, by dsimp only; omega⟩

theorem borrow_top (h l x y b : ℕ) (hh : h < 2 ^ 63) (hl : l < 2 ^ 63) (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (hb : b = (l + (2 ^ 64 - x)) % 2 ^ 64 / 2 ^ 63) :
    ((h + (2 ^ 64 - y)) % 2 ^ 64 + (2 ^ 64 - b)) % 2 ^ 64 / 2 ^ 63 = if h * 2 ^ 63 + l < y * 2 ^ 63 + x then 1 else 0 := by
  have e : b = if l < x then 1 else 0 := by split_ifs <;> omega
  rcases Nat.lt_trichotomy h y with c | c | c <;> split_ifs at e ⊢ <;> omega
theorem above_spec (r) (hr : IsFast r) (u : U128) : r.above u ⦃ c => c.val = (List.range 224).countP (u.val < mass ·) ⦄ := by
  have hR := REACH_val; have hS := SMALL_val
  unfold nonce.Rounder.above
  step as ⟨one, e1⟩
  have e1 : one.val = 2 ^ 126 := by rw [e1]; simp [U128.size, U128.numBits]
  step with under_spec as ⟨m, hm⟩
  simp only [lift, bind_tc_ok]
  have cut : (u ||| ~~~m).val = if u.val < 2 ^ 126 then u.val else 2 ^ 128 - 1 := by
    show (u.bv ||| ~~~m.bv).toNat = _
    rw [show m.bv = _ from hm, e1]; split_ifs
    · simp
    · exact (congrArg BitVec.toNat (BitVec.or_allOnes (x := u.bv))).trans BitVec.toNat_allOnes
  generalize u ||| ~~~m = w at cut ⊢
  step as ⟨s, es⟩
  step with half64 as ⟨k1, ek1⟩
  step with half64 as ⟨k2, ek2⟩
  have vh := and_low (x := UScalar.cast .U64 s) (k := 63) ek1
  have vl := and_low (x := UScalar.cast .U64 w) (k := 63) ek2
  rw [c64, es, Nat.shiftRight_eq_div_pow] at vh; rw [c64] at vl
  generalize UScalar.cast .U64 s &&& k1 = h at vh ⊢
  generalize UScalar.cast .U64 w &&& k2 = l at vl ⊢
  have lu := lt128 u
  have hv : h.val < 2 ^ 63 ∧ l.val < 2 ^ 63 ∧ h.val * 2 ^ 63 + l.val = if u.val < 2 ^ 126 then u.val else 2 ^ 126 - 1 := by
    split_ifs at cut ⊢ <;> omega
  clear vh vl cut
  have first : nonce.Rounder.above_loop0 ⟨0#usize, nonce.SMALL⟩ r h l 0#u64 ⦃ r' c => r' = r ∧ c.val = (List.range 212).countP (u.val < mass ·) ⦄ := by
    unfold nonce.Rounder.above_loop0
    refine index_loop _ (fun k (c : U64) => c.val = (List.range k).countP (u.val < mass ·)) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro i it it' c hi e a
      have hi : i.val < 212 := hS ▸ hi
      simp only [nonce.Rounder.above_loop0.body, e, bind_tc_ok, lift]
      step with read_spec r.low i (by simpa using hi) as ⟨x, ex⟩
      step as ⟨b, eb⟩
      step with read_spec r.high i (by simpa using hi) as ⟨y, ey⟩
      step as ⟨z, ez⟩
      obtain ⟨p1, p2⟩ := hr.small i.val hi
      rw [← ex, ← ey] at p1; rw [← ex] at p2
      have := mass_mono (show i.val ≤ 211 by omega); have := mass_small
      have lc : c.val ≤ i.val := by rw [a]; exact List.countP_le_length.trans (by simp)
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.countP_append, List.countP_singleton, ← a, core.num.U64.wrapping_add_val_eq, ez, size64]
      simp only [core.num.U64.wrapping_sub_val_eq, size64, Nat.shiftRight_eq_div_pow, decide_eq_true_eq] at eb ⊢
      rw [borrow_top _ _ _ _ _ hv.1 hv.2.1 p2 (by omega) eb, hv.2.2, p1]
      split_ifs <;> omega
    · rintro it it' c e a
      simp only [nonce.Rounder.above_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hS ▸ a⟩
  step with first as ⟨r', c, er, ec⟩
  subst er
  step as ⟨n, en⟩
  unfold nonce.Rounder.above_loop1
  refine index_loop _ (fun k (c : U64) => c.val = (List.range (212 + k)).countP (u.val < mass ·)) _ _ _ _ (by simp) ec ?_ ?_
  · rintro i it it' c hi e a
    have hi : i.val < 12 := by omega
    simp only [nonce.Rounder.above_loop1.body, e, bind_tc_ok, lift]
    step with read_spec r'.large i (by simpa using hi) as ⟨x, ex⟩
    have vx := hr.large i.val hi
    rw [← ex] at vx
    have o := (osub u x).2
    generalize core.num.U128.overflowing_sub u x = p at o ⊢
    obtain ⟨_, b⟩ := p
    simp only [uncurry_apply_pair, spec_ok]
    have lc : c.val ≤ 212 + i.val := by rw [a]; exact List.countP_le_length.trans (by simp)
    refine ⟨_, rfl, ?_⟩
    rw [← Nat.add_assoc, List.range_succ, List.countP_append, List.countP_singleton, ← a, core.num.U64.wrapping_add_val_eq, fromBool64, size64, ← vx]
    dsimp only at o
    simp only [decide_eq_true_eq, o]
    split_ifs <;> omega
  · rintro it it' c e a
    simp only [nonce.Rounder.above_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [a]; congr 2; omega⟩

theorem count_split (p : ℕ → Bool) (a b : ℕ) : (List.range (a + b)).countP p = (List.range a).countP p + (List.range b).countP fun i => p (a + i) := by
  rw [List.range_add, List.countP_append, List.countP_map]; rfl
theorem count_not (u n : ℕ) : (List.range n).countP (mass · ≤ u) + (List.range n).countP (u < mass ·) = n := by
  have := List.length_eq_countP_add_countP (fun i => decide (mass i ≤ u)) (l := List.range n)
  simpa using this.symm
theorem count_all {p : ℕ → Bool} {n : ℕ} (h : ∀ i < n, p i) : (List.range n).countP p = n := by
  rw [List.countP_eq_length.2 fun i hi => h i (List.mem_range.1 hi), List.length_range]
theorem count_none {p : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ¬ p i) : (List.range n).countP p = 0 :=
  List.countP_eq_zero.2 fun i hi => h i (List.mem_range.1 hi)
theorem count_flip (p : ℕ → Bool) (n : ℕ) : (List.range n).countP p = (List.range n).countP fun i => p (n - 1 - i) := by
  rw [← List.countP_reverse, List.range_eq_range', List.reverse_range', List.countP_map, ← List.range_eq_range']
  exact List.countP_congr fun i _ => by simp
theorem count_eq (u : ℕ) : (List.range 449).countP (mass · ≤ u) = if mass 448 ≤ u then 449 else if u < mass 223 then
    224 - (List.range 224).countP (u < mass ·) else 224 + (List.range 224).countP (mass 448 - 1 - u < mass ·) := by
  split_ifs with a b
  · exact count_all fun i hi => decide_eq_true ((mass_mono (by omega)).trans a)
  · rw [show 449 = 224 + 225 from rfl, count_split, count_none (n := 225) fun i _ => by
      have := mass_mono (show 223 ≤ 224 + i by omega); simp; omega]
    have := count_not u 224; omega
  · rw [show 449 = 224 + (224 + 1) from rfl, count_split, count_split, count_all fun i hi => by
      have := mass_mono (show i ≤ 223 by omega); simp; omega, count_none (n := 1) fun i hi => by
      rw [show 224 + (224 + i) = 448 by omega]; simpa using a, Nat.add_zero, count_flip]
    refine congrArg _ (List.countP_congr fun i hi => ?_)
    have hi := List.mem_range.1 hi
    have := mass_sym i (by omega)
    rw [show 224 + (224 - 1 - i) = 447 - i by omega]; simp; omega

theorem place_spec (r) (hr : IsFast r) (u : U128) : r.place u ⦃ p => p.val = (List.range 449).countP (mass · ≤ u.val) ⦄ := by
  have hR := REACH_val; have hS := SMALL_val
  unfold nonce.Rounder.place
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with read_spec r.large j (by simp; omega) as ⟨x, ex⟩
  have vx := hr.large j.val (by omega)
  rw [← ex, show 212 + j.val = 223 by omega] at vx
  step with under_spec as ⟨lower, hl⟩
  step with under_spec as ⟨named, hn⟩
  rw [vx] at hl; rw [hr.total] at hn
  simp only [lift, bind_tc_ok]
  have arg := hl.choose (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub r.total 1#u128) u) u
  rw [show ∀ a b : U128, a &&& ~~~lower ||| b &&& lower = b &&& lower ||| a &&& ~~~lower from fun a b => ueq (BitVec.or_comm _ _)] at arg
  rw [arg]
  step with above_spec r hr as ⟨a, ea⟩
  step with PLACES_spec as ⟨n, en⟩
  have la : a.val ≤ 224 := by rw [ea]; exact List.countP_le_length.trans (by simp)
  have m64 {m : U128} {c : Prop} [Decidable c] (h : Mask m c) : Mask (UScalar.cast .U64 m) c :=
    Mask.of_val (by rw [c64, h.val]; split_ifs <;> rfl)
  have v1 : (UScalar.cast .U64 nonce.REACH).val = 224 := by rw [UScalar.cast_val_eq, hR]; rfl
  have v2 : (UScalar.cast .U64 n).val = 449 := by rw [UScalar.cast_val_eq, en]; rfl
  rw [UScalar.val_or, (m64 hn).and_right, (m64 hn.not).and_right, v2, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq,
    (m64 hl).xor_val, (m64 hl).val, v1, size64, count_eq]
  have top := mass_top; have mm := mass_mono (show 223 ≤ 448 by omega)
  by_cases c1 : u.val < mass 448
  · by_cases c2 : u.val < mass 223
    · simp only [c1, c2, if_true, not_true, if_false, Nat.or_zero, Nat.not_le.2 c1] at ea ⊢
      rw [← ea]; simp only [UScalarTy.numBits]; omega
    · simp only [c1, c2, if_true, not_true, if_false, Nat.or_zero, Nat.not_le.2 c1] at ea ⊢
      rw [wsub, wsub, hr.total, show (1#u128).val = 1 from rfl, show (((mass 448 + (2 ^ 128 - 1)) % 2 ^ 128 + (2 ^ 128 - u.val)) % 2 ^ 128) =
        mass 448 - 1 - u.val by omega] at ea
      rw [← ea]; omega
  · simp [c1, Nat.not_lt.1 c1]

end Refine.GlazeJoined.Fast
