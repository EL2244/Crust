import Refine.SeedEngine.Proof.Dot.Side
import Refine.SeedEngine.Proof.Short
/-! # Sums of products modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem red_get {l : List U32} (h : RedS l) (j : ℕ) : (l[j]!).val ≤ 1020 := by
  by_cases c : j < l.length
  · rw [getElem!_pos l j c]; exact Nat.le_of_lt_succ (h _ (List.getElem_mem c))
  · rw [getElem!_neg l j c]; exact Nat.zero_le _
theorem red_slice {l : List U32} (h : RedS l) (a b : ℕ) : RedS (l.slice a b) := fun x hx =>
  h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem red_of {l : List U32} (h : ∀ j < l.length, (l[j]!).val < 1021) : RedS l := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [← getElem!_pos l j hj]; exact h j hj
theorem mul_le {a b : List U32} (ha : RedS a) (hb : RedS b) (i j : ℕ) : (a[i]!).val * (b[j]!).val ≤ 1040400 :=
  Nat.mul_le_mul (red_get ha i) (red_get hb j)
/-- A product and a sum that fit a word. -/
theorem fma_val (s x y : U32) (h : s.val + x.val * y.val < 2 ^ 32) :
    (core.num.U32.wrapping_add s (core.num.U32.wrapping_mul x y)).val = s.val + x.val * y.val := by
  have z : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, z, Nat.mod_eq_of_lt (a := x.val * y.val) (by omega),
    Nat.mod_eq_of_lt h]

/-- The products of lane o over the terms from lo up to hi, with n lanes to a term. -/
def prods (a b : List U32) (n o lo hi : ℕ) : ℕ := ∑ t ∈ Ico lo hi, (a[t * n + o]!).val * (b[t * n + o]!).val
theorem prods_le {a b : List U32} (ha : RedS a) (hb : RedS b) (n o lo hi : ℕ) : prods a b n o lo hi ≤ (hi - lo) * 1040400 := by
  have := Finset.sum_le_card_nsmul (Ico lo hi) (fun t => (a[t * n + o]!).val * (b[t * n + o]!).val) 1040400 fun t _ => mul_le ha hb _ _
  rwa [Nat.card_Ico, smul_eq_mul] at this

theorem add_inner_spec (s : U32) (a b : Slice U32) (ha : RedS a.val) (hb : RedS b.val) (hl : a.val.length ≤ b.val.length)
    (hs : s.val + a.val.length * 1040400 < 2 ^ 32) :
    terms.dot.add_inner s a b ⦃ r => r.val = s.val + prods a.val b.val 1 0 0 a.val.length ⦄ := by
  unfold terms.dot.add_inner terms.dot.add_inner_loop
  refine index_loop _ (fun k (r : U32) => r.val = s.val + prods a.val b.val 1 0 0 k) _ _ _ s (by simp) (by simp [prods]) ?_ ?_
  · rintro t it it' r ht e p
    have ht : t.val < a.val.length := by simpa using ht
    simp only [terms.dot.add_inner_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [← getElem!_pos a.val _ ht] at hx
    rw [← getElem!_pos b.val _ (by omega)] at hy
    have e1 : prods a.val b.val 1 0 0 (t.val + 1) = prods a.val b.val 1 0 0 t.val + x.val * y.val := by
      rw [prods, sum_Ico_succ_top (Nat.zero_le _), hx, hy, Nat.mul_one, Nat.add_zero, prods]
    have := prods_le ha hb 1 0 0 (t.val + 1)
    simp only [lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [fma_val _ _ _ (by omega)]; omega⟩
  · rintro it it' r e p
    simp only [terms.dot.add_inner_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using p⟩

theorem add_lanes_spec (sum u v : Slice U32) (hu : RedS u.val) (hv : RedS v.val) (lu : u.val.length = sum.val.length)
    (lv : v.val.length = sum.val.length) (hs : ∀ o : ℕ, (sum.val[o]!).val + 1040400 < 2 ^ 32) :
    terms.dot.add_lanes sum u v ⦃ r => r.val.length = sum.val.length ∧
      ∀ o < sum.val.length, (r.val[o]!).val = (sum.val[o]!).val + (u.val[o]!).val * (v.val[o]!).val ⦄ := by
  unfold terms.dot.add_lanes terms.dot.add_lanes_loop
  refine spec_mono (write_loop (·.val) _ (fun o x => x.val = (sum.val[o]!).val + (u.val[o]!).val * (v.val[o]!).val) _ sum (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have hi : i.val < sum.val.length := by simpa using hi
    simp only [terms.dot.add_lanes_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    rw [← getElem!_pos s.val _ (by omega), p] at hx
    rw [← getElem!_pos u.val _ (by omega)] at hy
    rw [← getElem!_pos v.val _ (by omega)] at hz
    have := mul_le hu hv i.val i.val
    have := hs i.val
    simp only [lift, bind_tc_ok]
    step as ⟨s', hs'⟩
    exact ⟨_, core.num.U32.wrapping_add x (core.num.U32.wrapping_mul y z), rfl, by simp [hs'],
      by rw [fma_val x y z (by rw [hx, hy, hz]; omega), hx, hy, hz]⟩
  · rintro it it' s e
    simp [terms.dot.add_lanes_loop.body, e]
  · rintro r ⟨l, p, -⟩
    exact ⟨l, fun o ho => p o (by simpa using ho)⟩

theorem add_entries_spec (sum a b : Slice U32) (lo hi : Usize) (ha : RedS a.val) (hb : RedS b.val) (h : lo.val ≤ hi.val)
    (few : hi.val - lo.val ≤ 4000) (la : hi.val * sum.val.length ≤ a.val.length) (lb : hi.val * sum.val.length ≤ b.val.length)
    (top : hi.val < Usize.max) (hs : RedS sum.val) : terms.dot.add_entries sum a b lo hi ⦃ r => r.val.length = sum.val.length ∧
      ∀ o < sum.val.length, (r.val[o]!).val = (sum.val[o]!).val + prods a.val b.val sum.val.length o lo.val hi.val ⦄ := by
  unfold terms.dot.add_entries terms.dot.add_entries_loop
  have ln : sum.len.val = sum.val.length := by simp
  have := a.property
  refine index_loop _ (fun k (r : Slice U32) => lo.val ≤ k ∧ r.val.length = sum.val.length ∧
    ∀ o < sum.val.length, (r.val[o]!).val = (sum.val[o]!).val + prods a.val b.val sum.val.length o lo.val k) _ _ _ sum h
    ⟨le_rfl, rfl, by simp [prods]⟩ ?_ ?_
  · rintro t it it' s ht e ⟨h0, l, p⟩
    have hw := plane_le (w := sum.val.length) ht
    simp only [terms.dot.add_entries_loop.body, e, bind_tc_ok]
    rw [← ln] at hw la lb
    step as ⟨i, h1⟩
    step as ⟨i1, h2⟩
    have e2 : i1.val * sum.len.val = t.val * sum.len.val + sum.len.val := by rw [h2, Nat.add_mul, one_mul]
    step as ⟨i2, h3⟩
    step as ⟨u, g1, g2⟩
    step as ⟨i3, h4⟩
    step as ⟨i4, h5⟩
    have e5 : i4.val * sum.len.val = t.val * sum.len.val + sum.len.val := by rw [h5, Nat.add_mul, one_mul]
    step as ⟨i5, h6⟩
    step as ⟨v, g3, g4⟩
    have lu : u.val.length = sum.val.length := by have : u.val.length = _ := g2; omega
    have lv : v.val.length = sum.val.length := by have : v.val.length = _ := g4; omega
    refine spec_bind (add_lanes_spec s u v (g1 ▸ red_slice ha _ _) (g3 ▸ red_slice hb _ _) (by omega) (by omega) fun o => ?_)
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, by omega, fun o ho => ?_⟩
    · by_cases c : o < sum.val.length
      · have := prods_le ha hb sum.val.length o lo.val t.val
        have := red_get hs o
        rw [p o c]; omega
      · rw [getElem!_neg s.val o (by omega)]; decide
    · rw [r2 o (by omega), p o ho, g1, g3, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), h1, h4, ln,
        prods, prods, sum_Ico_succ_top h0, Nat.add_assoc]
  · rintro it it' s e ⟨-, p⟩
    simp only [terms.dot.add_entries_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

theorem add_terms_spec (sum a b : Slice U32) (lo hi : Usize) (ha : RedS a.val) (hb : RedS b.val) (h : lo.val ≤ hi.val)
    (few : hi.val - lo.val ≤ 4000) (la : hi.val * sum.val.length ≤ a.val.length) (lb : hi.val * sum.val.length ≤ b.val.length)
    (top : hi.val < Usize.max) (hs : RedS sum.val) : terms.dot.add_terms sum a b lo hi ⦃ r => r.val.length = sum.val.length ∧
      ∀ o < sum.val.length, (r.val[o]!).val = (sum.val[o]!).val + prods a.val b.val sum.val.length o lo.val hi.val ⦄ := by
  unfold terms.dot.add_terms
  dsimp only
  split
  · have one : sum.val.length = 1 := by scalar_tac
    rw [one] at la lb ⊢
    step as ⟨x, hx⟩
    step as ⟨u, g1, g2⟩
    step as ⟨v, g3, g4⟩
    have lu : u.val.length = hi.val - lo.val := g2
    have lv : v.val.length = hi.val - lo.val := g4
    rw [← getElem!_pos sum.val _ (by omega)] at hx
    have := red_get hs 0
    refine spec_bind (add_inner_spec x u v (g1 ▸ red_slice ha _ _) (g3 ▸ red_slice hb _ _) (by omega) (by rw [hx]; omega)) fun y hy => ?_
    step as ⟨r, hr⟩
    refine ⟨by simp [hr, one], fun o ho => ?_⟩
    obtain rfl : o = 0 := by omega
    have e : (r.val[0]!).val = y.val := by rw [hr]; simp [List.getElem!_eq_getElem?_getD, one]
    rw [e, hy, hx, lu, prods, prods, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [g1, g3, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega)]
    simp
  · exact add_entries_spec sum a b lo hi ha hb h few la lb top hs

theorem reduce_spec (sum : Slice U32) : terms.dot.reduce sum ⦃ r => r.val.length = sum.val.length ∧
    ∀ o < sum.val.length, (r.val[o]!).val = (sum.val[o]!).val % 1021 ⦄ := by
  unfold terms.dot.reduce terms.dot.reduce_loop
  refine spec_mono (write_loop (·.val) _ (fun o x => x.val = (sum.val[o]!).val % 1021) _ sum (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have hi : i.val < sum.val.length := by simpa using hi
    simp only [terms.dot.reduce_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [← getElem!_pos s.val _ (by omega), p] at hx
    refine spec_bind (fp.reduce_spec x) fun y hy => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, y, rfl, by simp [hs'], by rw [hy, hx]⟩
  · rintro it it' s e
    simp [terms.dot.reduce_loop.body, e]
  · rintro r ⟨l, p, -⟩
    exact ⟨l, fun o ho => p o (by simpa using ho)⟩

theorem sums_spec (W : Words64) (sum a b : Slice U32) (inner : Usize) (ha : RedS a.val) (hb : RedS b.val) (hi : Size inner)
    (la : a.val.length = inner.val * sum.val.length) (lb : b.val.length = inner.val * sum.val.length) (hz : ∀ o : ℕ, (sum.val[o]!).val = 0) :
    terms.dot.sums sum a b inner ⦃ r => r.val.length = sum.val.length ∧
      ∀ o < sum.val.length, (r.val[o]!).val = prods a.val b.val sum.val.length o 0 inner.val % 1021 ⦄ := by
  have M := umax W
  have room : fp.ROOM.val = 4000 := by simp [fp.ROOM, fp.MOST_ROOM]
  obtain ⟨i1, i2⟩ := hi
  unfold terms.dot.sums terms.dot.sums_loop
  step as ⟨n, hn⟩
  rw [room] at hn
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = sum.val.length ∧
    ∀ o < sum.val.length, (r.val[o]!).val = prods a.val b.val sum.val.length o 0 (min inner.val (4000 * k)) % 1021) _ _ _ sum (by simp)
    ⟨rfl, fun o _ => by rw [hz]; simp [prods]⟩ ?_ ?_
  · rintro k it it' s hk e ⟨l, p⟩
    simp only [terms.dot.sums_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    refine spec_bind (Pₘ := fun (x : Usize) => x.val = min inner.val (4000 * (k.val + 1))) ?_ fun stop hstop => ?_
    · split
      · rw [spec_ok]; scalar_tac
      · step as ⟨j2, hj2⟩
        step as ⟨j3, hj3⟩
        scalar_tac
    step as ⟨start, hstart⟩
    rw [room] at hstart
    have cut := Nat.mul_le_mul_right sum.val.length (show stop.val ≤ inner.val by omega)
    refine spec_bind (add_terms_spec s a b start stop ha hb (by omega) (by omega) (by rw [l]; omega) (by rw [l]; omega) (by omega)
      (red_of fun o ho => by rw [p o (by omega)]; omega)) fun s1 ⟨l1, p1⟩ => ?_
    refine spec_bind (reduce_spec s1) fun s2 ⟨l2, p2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, fun o ho => ?_⟩
    rw [p2 o (by omega), p1 o (by omega), p o ho, l, Nat.mod_add_mod, ← hstop, show min inner.val (4000 * k.val) = start.val by omega,
      prods, prods, prods, sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
  · rintro it it' s e ⟨l, p⟩
    simp only [terms.dot.sums_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun o ho => by rw [p o ho, show min inner.val (4000 * n.val) = inner.val by omega]⟩

end Refine.SeedEngine.Batch.Proof.Dots
