import Refine.GlazeSamples.Proof.Signed.Coin
import Refine.GlazeSamples.Proof.Signed.Row
import Refine.GlazeJoined.Proof.Prove.Short
import Refine.GlazeJoined.Proof.Prove.Loops
/-! # Products, the bound and the verdict of a trial -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sig
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (Flow Runs rounded roundedUp)
open Glaze.Argument (many)
open GlazeJoined (sizes)
open GlazeJoined.Rel (fits valueOf redraw read_part fold_kept valueOf_le runs_map)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

open GlazeJoined.Prover (signed_loop signed32 signed128 rounded_range rounded_abs shl128 series series_zero series_succ power_eq add128 sub128 add64 sub64 mul64 cast64 cast128 bmod_id bmod_id' and_low' or_zero or_neg not_sign bnd64 larger_spec)
open GlazeJoined.Prover (ints_get mem_ints sq_sum entry_le add32 mul32 cast32)
attribute [local irreducible] rounded power small Mldsa.read

def IsTest (t : glaze_joined.form.Test) : Prop := t.sigma.val = 3427648 ∧ t.bound.val = 838744748261826 ∧ t.z_bits.val = 25 ∧
  t.per_square.val = 87629727456289083434027389325180
theorem test_spec : relation.signed.TEST ⦃ IsTest ⦄ := by
  unfold relation.signed.TEST
  have x := exponent_val
  step as ⟨i, ei⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> decide
theorem near {ty} (a : List (IScalar ty)) {B : ℤ} (hB : 0 ≤ B) (h : ∀ x ∈ a, |x.val| ≤ B) (n : ℕ) : |(ints a)[n]!| ≤ B := by
  by_cases c : n < a.length
  · rw [ints_get _ _ c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg _ n (by simpa using c)]; simpa using hB
theorem inner_spec (a b : Slice I64) {A B : ℤ} (la : a.length = 59) (lb : b.length = 59) (hA : 0 ≤ A) (ha : ∀ x ∈ a.val, |x.val| ≤ A)
    (hb : ∀ x ∈ b.val, |x.val| ≤ B) (hAB : A * B ≤ 2 ^ 54) :
    relation.signed.inner a b ⦃ r => r.val = ∑ j ∈ range 59, (ints a.val)[j]! * (ints b.val)[j]! ∧ |r.val| ≤ 59 * (A * B) ⦄ := by
  unfold relation.signed.inner relation.signed.inner_loop
  have la : a.val.length = 59 := la
  have lb : b.val.length = 59 := lb
  generalize hP : A * B = P at hAB ⊢
  refine index_loop _ (fun k v => v.val = ∑ j ∈ range k, (ints a.val)[j]! * (ints b.val)[j]! ∧ |v.val| ≤ (k : ℤ) * P) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < 59 := by simpa [la] using hi
    simp only [relation.signed.inner_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have o : |u.val * w.val| ≤ P := by
      rw [abs_mul, ← hP]; exact mul_le_mul (ha _ (eu ▸ List.getElem_mem _)) (hb _ (ew ▸ List.getElem_mem _)) (abs_nonneg _) hA
    have m := mul64 u w (by omega)
    have k : (i.val : ℤ) * P ≤ 58 * 2 ^ 54 := mul_le_mul (by omega) hAB ((abs_nonneg _).trans o) (by norm_num)
    have o' := abs_le.1 o; have h2' := abs_le.1 h2
    have s := add64 v (core.num.I64.wrapping_mul u w) (by rw [m, abs_lt]; omega)
    refine ⟨_, rfl, ?_, by rw [s, m, abs_le]; push_cast; constructor <;> linarith⟩
    rw [s, m, sum_range_succ, h1, ints_get _ _ (by omega), ints_get _ _ (by omega), ← eu, ← ew]
  · rintro it it' v e h
    simp only [relation.signed.inner_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [Slice.len_val, Slice.length, la, Nat.cast_ofNat] using h⟩
theorem sq_eq (a : Slice I64) (la : a.length = 59) : ∑ j ∈ range 59, (ints a.val)[j]! * (ints a.val)[j]! = Glaze.sq (ints a.val) := by
  rw [sq_sum, show (ints a.val).length = 59 by simpa using la]; exact sum_congr rfl fun _ _ => (pow_two _).symm
theorem bounded_spec (z : Slice I64) (lz : z.length = 59) (hz : ∀ a ∈ z.val, |a.val| ≤ 2 ^ 24) :
    relation.signed.bounded z ⦃ b => b = true ↔ Glaze.sq (ints z.val) ≤ bound ⦄ := by
  unfold relation.signed.bounded
  step with inner_spec z z lz lz (by norm_num) hz hz (by norm_num) as ⟨n, en, _⟩
  step with test_spec as ⟨t, ht⟩
  rw [decide_eq_true_iff, IScalar.le_equiv, en, sq_eq z lz, ht.2.1, bound]

theorem times_spec (g : Slice I16) (x : Slice I32) (v : Slice I64) (lg : g.length = 59 * 391) (hg : ∀ a ∈ g.val, |a.val| ≤ 190) (lx : x.length = 391)
    (hx : Glaze.sq (ints x.val) ≤ 2 ^ 26) (lv : v.length = 59) :
    relation.signed.times g x v ⦃ r => ints r.val = times (ints g.val) (ints x.val) ∧ ∀ a ∈ r.val, |a.val| ≤ 2 ^ 25 ⦄ := by
  have big := @usize_big
  have rows := rows_val
  have lg : g.val.length = 59 * 391 := lg
  have lx : x.val.length = 391 := lx
  have lv : v.val.length = 59 := lv
  have G := near g.val (by norm_num) hg
  have A := entry_le (x := ints x.val) (B := 2 ^ 13) (by norm_num) (by simpa using hx)
  have row (j : ℕ) (hj : j < 59) (r : Slice I16) (hr : r.val.length = 391 ∧ ∀ t (h : t < r.val.length), r.val[t].val = (ints g.val)[391 * j + t]!) :
      relation.signed.times_loop0_loop0 ⟨0#usize, 391#usize⟩ x r 0#i32 ⦃ s => s.val = ∑ t ∈ range 391, (ints g.val)[391 * j + t]! * (ints x.val)[t]! ⦄ := by
    unfold relation.signed.times_loop0_loop0
    refine index_loop _ (fun k s => s.val = ∑ t ∈ range k, (ints g.val)[391 * j + t]! * (ints x.val)[t]! ∧ |s.val| ≤ (k : ℤ) * (190 * 2 ^ 13)) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2⟩
      have hi : i.val < 391 := hi
      have := hr.1
      simp only [relation.signed.times_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      have vu : u.val = (ints g.val)[391 * j + i.val]! := by rw [eu]; exact hr.2 _ _
      have vw : w.val = (ints x.val)[i.val]! := by rw [ew, ints_get _ _ (by omega)]
      have o : |u.val * w.val| ≤ 190 * 2 ^ 13 := by rw [abs_mul, vu, vw]; exact mul_le_mul (G _) (A _) (abs_nonneg _) (by norm_num)
      have m := mul32 (IScalar.cast .I32 u) w (by rw [cast32]; omega)
      rw [cast32] at m
      have o' := abs_le.1 o; have h2' := abs_le.1 h2
      have t := add32 s (core.num.I32.wrapping_mul (IScalar.cast .I32 u) w) (by rw [m, abs_lt]; omega)
      exact ⟨_, rfl, by rw [t, m, sum_range_succ, h1, vu, vw], by rw [t, m, abs_le]; omega⟩
    · rintro it it' s e h
      simp only [relation.signed.times_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.1⟩
  have few (j : ℕ) : |∑ t ∈ range 391, (ints g.val)[391 * j + t]! * (ints x.val)[t]!| ≤ 2 ^ 25 := by
    have c := sum_mul_sq_le_sq_mul_sq (range 391) (fun t => (ints g.val)[391 * j + t]!) fun t => (ints x.val)[t]!
    have s1 : ∑ t ∈ range 391, (ints g.val)[391 * j + t]! ^ 2 ≤ 391 * 190 ^ 2 :=
      (sum_le_card_nsmul _ _ _ fun t _ => sq_le_sq' (abs_le.1 (G _)).1 (abs_le.1 (G _)).2).trans (by simp)
    rw [sq_sum, show (ints x.val).length = 391 by simpa using lx] at hx
    refine abs_le.2 (abs_le_of_sq_le_sq' (c.trans ((mul_le_mul s1 hx (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num))) (by norm_num))
  unfold relation.signed.times relation.signed.times_loop0
  refine index_loop _ (fun k (r : Slice I64) => r.val.length = 59 ∧ ∀ j < k, (ints r.val)[j]! = ∑ t ∈ range 391, (ints g.val)[391 * j + t]! * (ints x.val)[t]!)
    _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [relation.signed.times_loop0.body, e, bind_tc_ok, lift, tested]
    step as ⟨p, ep⟩
    step as ⟨j1, e1⟩
    step as ⟨q, eq⟩
    step as ⟨u, u1, u2⟩
    step with row j.val (by omega) u ⟨by have : u.val.length = _ := u2; omega, fun t h => by
      have : u.val.length = _ := u2
      rw [ints_get _ _ (by omega)]
      simp only [u1, List.slice, List.getElem_take, List.getElem_drop]
      congr 2; omega⟩ as ⟨s, es⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simpa using h1, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | rfl
    · rw [← h2 n c, er]; simp [ints, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show j.val ≠ n by omega)]
    · rw [er, ints_get _ _ (by simp; omega), ← es, ← cast64 s]
      simp
  · rintro it it' r e ⟨h1, h2⟩
    simp only [relation.signed.times_loop0.body, e, bind_tc_ok]
    rw [rows] at h2
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [times, h1]) fun n a b => ?_, fun a m => ?_⟩
    · rw [← getElem!_pos _ n a, h2 n (by simpa [h1] using a)]; simp [times]
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m
      rw [← ints_get _ _ hn, h2 n (by omega)]; exact few n

theorem exponent_spec (x : I64) (h : |x.val| ≤ 2 ^ 60) : relation.signed.exponent x ⦃ r => r.val = ex x.val ∧ |r.val| ≤ 2 ^ 117 ∧ (0 ≤ x.val → 0 ≤ r.val) ⦄ := by
  unfold relation.signed.exponent
  simp only [lift, bind_tc_ok]
  have h := abs_le.1 h
  step as ⟨i, ei⟩
  have vi : i.val = x.val * 2 ^ 14 := by rw [ei, cast128, shl128 _ _ (by rw [abs_lt]; omega)]
  step with test_spec as ⟨t, ht⟩
  have p := ht.2.2.2
  have b := rounded_abs (x := i.val * t.per_square.val) (B := 2 ^ 117) (s := 64) (by omega) (by rw [vi, p, abs_le]; omega)
  step with Glaze.mul_shift_spec i t.per_square 64#u32 (by decide) (by decide) (show |rounded (i.val * t.per_square.val) 64| < _ by omega) as ⟨e, ee⟩
  replace ee : e.val = rounded (i.val * t.per_square.val) 64 := ee
  refine ⟨by rw [ee, vi, p, ex], ee ▸ b, fun q => ?_⟩
  rw [ee]; exact (rounded_range (B := 2 ^ 117) (by omega) (by rw [vi, p]; omega) (by rw [vi, p]; omega)).1
theorem room_spec : relation.signed.ROOM ⦃ r => r.val = 16 ⦄ := by
  unfold relation.signed.ROOM
  have x := exponent_val
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  rw [ek, ej, x, shl128 _ _ (by simp)]; simp
theorem neg_spec (a : I128) (h : |a.val| < 2 ^ 127) : core.num.I128.wrapping_neg a ⦃ r => r.val = -a.val ⦄ := by
  simp only [core.num.I128.wrapping_neg, spec_ok]
  show (-a.bv).toInt = _
  rw [BitVec.toInt_neg]; exact bmod_id (n := 127) (by rwa [abs_neg])
theorem chances_spec (z v : Slice I64) (lz : z.length = 59) (lv : v.length = 59) (hz : ∀ a ∈ z.val, |a.val| ≤ 2 ^ 27) (hv : ∀ a ∈ v.val, |a.val| ≤ 2 ^ 25) :
    relation.signed.chances z v ⦃ e w => let B := |∑ j ∈ range 59, (ints z.val)[j]! * (ints v.val)[j]!|; let lg1 := ex (2 * B - Glaze.sq (ints v.val)) - 16
      e.val = max lg1 0 ∧ w.val = rounded ((2 ^ 120 + small (2 * (ex (2 * B) + 16))) * power (min (max (-lg1) 0) (2 ^ 100))) 120 ∧ 0 ≤ w.val ∧ w.val ≤ 2 ^ 121 ⦄ := by
  unfold relation.signed.chances
  have c := chance_val; have x := exponent_val
  step with inner_spec v v lv lv (by norm_num) hv hv (by norm_num) as ⟨a, ea, ba⟩
  step with inner_spec z v lz lv (by norm_num) hz hv (by norm_num) as ⟨b, eb, bb⟩
  rw [sq_eq v lv] at ea
  rw [← ea, ← eb]
  have ba := abs_le.1 ba; have bb := abs_le.1 bb
  step as ⟨s, es⟩
  have vs : s.val = if b.val < 0 then -1 else 0 := by rw [es, shr_sign _ rfl]
  simp only [core.hint.black_box, lift, bind_tc_ok]
  have vx := sign_xor vs b
  have va : (core.num.I64.wrapping_sub (b ^^^ s) s).val = |b.val| := by
    rw [sub64 _ _ (by rw [vx, vs, abs_lt]; split <;> omega), vx, vs]
    split
    · rw [abs_of_neg ‹_›]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  generalize core.num.I64.wrapping_sub (b ^^^ s) s = m at va
  have bm : 0 ≤ |b.val| ∧ |b.val| ≤ 59 * (2 ^ 27 * 2 ^ 25) := ⟨abs_nonneg _, abs_le.2 bb⟩
  generalize |b.val| = B at va bm ⊢
  step as ⟨t, et⟩
  have vt : t.val = 2 * B := by rw [et, va, GlazeJoined.Prover.shl64 _ _ (by rw [abs_lt]; omega)]; omega
  have s1 := sub64 t a (by rw [abs_lt]; omega)
  step with exponent_spec _ (by rw [s1, abs_le]; omega) as ⟨e1, ee1, be1, _⟩
  step with room_spec as ⟨r1, er1⟩
  step with exponent_spec t (by rw [abs_le]; omega) as ⟨e2, ee2, be2, pe2⟩
  step with room_spec as ⟨r2, er2⟩
  have be1 := abs_le.1 be1; have be2 := abs_le.1 be2; have pe2 := pe2 (by omega)
  have ve := sub128 e1 r1 (by rw [abs_lt]; omega)
  have vh := add128 e2 r2 (by rw [abs_lt]; omega)
  generalize core.num.I128.wrapping_sub e1 r1 = e at ve
  generalize core.num.I128.wrapping_add e2 r2 = half at vh
  step with neg_spec e (by rw [abs_lt]; omega) as ⟨n1, en1⟩
  step with larger_spec n1 0#i128 as ⟨l1, el1⟩
  replace el1 : l1.val = max n1.val 0 := el1
  step with neg_spec l1 (by rw [abs_lt]; omega) as ⟨n2, en2⟩
  step as ⟨o, eo⟩
  have vo : o.val = 2 ^ 100 := by rw [eo, x, shl128 _ _ (by simp)]; simp
  step as ⟨no, eno⟩
  step with larger_spec n2 no as ⟨l2, el2⟩
  step with neg_spec l2 (by rw [abs_lt]; omega) as ⟨up, eup⟩
  step with larger_spec e 0#i128 as ⟨l3, el3⟩
  replace el3 : l3.val = max e.val 0 := el3
  step as ⟨h2, eh2⟩
  have v2 : h2.val = 2 * half.val := by rw [eh2, shl128 _ _ (by rw [abs_lt]; omega)]; omega
  step with small_spec h2 (by omega) as ⟨y, ey, y1, y2⟩
  step with one_spec as ⟨one, eone⟩
  step with power_spec up (by omega) as ⟨p, ep, p1, p2⟩
  have vy := add128 one y (by rw [abs_lt]; omega)
  have br := rounded_range (x := (core.num.I128.wrapping_add one y).val * p.val) (B := 2 ^ 121) (s := 120) (by omega) (mul_nonneg (by omega) p1)
    (mul_le_mul (by omega) p2 p1 (by omega))
  step with Glaze.mul_shift_spec (core.num.I128.wrapping_add one y) p relation.signed.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨w, ew⟩
  rw [c] at ew
  rw [← ew] at br
  rw [s1, vt] at ee1
  rw [vt] at ee2
  rw [← ee1, ← ee2]
  refine ⟨by rw [el3, ve, er1], ?_, br⟩
  rw [ew, vy, eone, ey, ep, v2, vh, er2, show up.val = min (max (-(e1.val - 16)) 0) (2 ^ 100) by omega]

theorem verdict (n : ℕ) (a b : Prop) [Decidable a] [Decidable b] (h : n ≤ 1) :
    (if ¬ b then if a then n else 0 else 0) % 2 ^ 1 = 1 ↔ n = 1 ∧ a ∧ ¬ b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> by_cases a <;> by_cases b <;> simp [*]
theorem keep_spec {f i} (d) (z v : Slice I64) (g : Gives d f i) (lz : z.length = 59) (lv : v.length = 59) (hz : ∀ a ∈ z.val, |a.val| ≤ 2 ^ 27)
    (hv : ∀ a ∈ v.val, |a.val| ≤ 2 ^ 25) :
    relation.signed.keep d z v ⦃ b d' => (b = true ↔ Keeps (ints z.val) (ints v.val) f i) ∧ Gives d' f (i + 48) ⦄ := by
  have c := chance_val
  unfold relation.signed.keep
  simp only [lift, bind_tc_ok]
  step with test_spec as ⟨t, ht⟩
  have bd := ht.2.1
  step with inner_spec z z lz lz (by norm_num) hz hz (by norm_num) as ⟨n, en, bn⟩
  rw [sq_eq z lz] at en
  have bn := abs_le.1 bn
  have s0 := sub64 t.bound n (by rw [abs_lt]; omega)
  generalize core.num.I64.wrapping_sub t.bound n = o at s0
  have loop : relation.signed.keep_loop ⟨0#usize, z.len⟩ z o ⦃ r => r.val < 0 ↔ o.val < 0 ∨ ∃ x ∈ ints z.val, 4 * sigma < |x| ⦄ := by
    unfold relation.signed.keep_loop
    refine index_loop _ (fun k r => r.val < 0 ↔ o.val < 0 ∨ ∃ x ∈ (ints z.val).take k, 4 * sigma < |x|) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj e a
      have hj : j.val < z.val.length := by simpa using hj
      simp only [relation.signed.keep_loop.body, e, bind_tc_ok, lift]
      step with test_spec as ⟨t1, ht1⟩
      have σ1 := ht1.1
      step as ⟨u, eu⟩
      step as ⟨x, ex⟩
      step with test_spec as ⟨t2, ht2⟩
      have σ2 := ht2.1
      step as ⟨u', eu'⟩
      step as ⟨x', ex'⟩
      have bx := abs_le.1 (hz x (by rw [ex]; exact List.getElem_mem hj))
      refine ⟨_, rfl, ?_⟩
      rw [or_neg, or_neg, a, sub64 _ _ (by rw [abs_lt]; omega), add64 _ _ (by rw [abs_lt, ex', ← ex]; omega), List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hj), ex', ← ex]
      simp only [ints, List.getElem_map, ← ex, Option.toList_some, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
        or_assoc, sigma, lt_abs]
      refine or_congr_right (or_congr_right ?_)
      omega
    · intro it it' r e a
      simp only [relation.signed.keep_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp)] at a
  step with loop as ⟨o1, e1⟩
  step with chances_spec z v lz lv hz hv as ⟨e, w, ee, ew, w1, w2⟩
  step with coin_spec d g e (by rw [ee]; exact le_max_right _ _) as ⟨k, d1, k1, g1, k2⟩
  step with wide_spec d1 g1 as ⟨y, d2, ey, g2⟩
  step as ⟨m, em⟩
  step as ⟨u, eu⟩
  have vu : u.val = y.val / 2 ^ 8 := by rw [eu, em, c, Nat.shiftRight_eq_div_pow]
  have ly := Glaze.Fx.lt128 y
  have vh : (UScalar.hcast .I128 u).val = u.val := by rw [Glaze.Fx.hcastI, Glaze.Fx.bmod128 (by rw [abs_lt]; omega)]
  have br := rounded_range (x := (UScalar.hcast .I128 u).val * w.val) (B := 2 ^ 121) (s := 120) (by omega) (mul_nonneg (by omega) w1)
    (by rw [mul_comm]; exact mul_le_mul w2 (by omega) (by omega) (by omega))
  step with Glaze.mul_shift_spec (UScalar.hcast .I128 u) w relation.signed.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨p, ep⟩
  rw [c] at ep
  rw [← ep] at br
  step with one_spec as ⟨one, eone⟩
  have sb := sub128 p one (by rw [abs_lt]; omega)
  step as ⟨q, eq⟩
  have vq : q.val = if p.val < 2 ^ 120 then -1 else 0 := by rw [eq, shr_sign _ rfl, sb, eone]; simp only [sub_neg]
  step as ⟨s, es⟩
  have vs : s.val = if o1.val < 0 then -1 else 0 := by rw [es, shr_sign _ rfl]
  have m1 := (mask_of_sign vq .U64).and_right k
  have m2 := (mask_of_sign (not_sign vs) .U64).and_right (k &&& IScalar.hcast .U64 q)
  simp only [core.hint.black_box, ct.open, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, by simpa [Nat.add_assoc] using g2⟩
  have v : (k &&& IScalar.hcast .U64 q &&& IScalar.hcast .U64 (~~~s) &&& 1#u64 = 1#u64) ↔ k.val = 1 ∧ p.val < 2 ^ 120 ∧ ¬ o1.val < 0 := by
    rw [UScalar.eq_equiv, and_low (k := 1) rfl, m2, m1, show (1#u64).val = 1 from rfl]
    exact verdict _ _ _ k1
  rw [decide_eq_true_iff, v, k2, e1, s0, ee, ep, vh, vu, ey, ew, en, bd, Keeps]
  simp only [and_assoc, not_or, not_exists, not_and, not_lt, sub_nonneg, bound, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

end Refine.GlazeSamples.Score.Sig
