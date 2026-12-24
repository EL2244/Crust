import Refine.SeedEngine.Proof.Prime.Six
/-! # The star modulo P -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Residue

/-- The sum holds y, after n products of words up to P. -/
def Prime.Summed (n : ℕ) (y : Fp) (s : U128) : Prop := s.val ≤ n * (wideP * wideP) ∧ (s.val : Fp) = y
theorem Prime.Summed.add {n y s} (h : Prime.Summed n y s) (hn : n < 8192) (a b : U64) (ha : a.val ≤ wideP) (hb : b.val ≤ wideP) :
    Prime.Summed (n + 1) (y + resP a * resP b)
      (core.num.U128.wrapping_add s (core.num.U128.wrapping_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b))) := by
  have p := Nat.mul_le_mul ha hb
  have h1 := h.1
  have big : wideP * wideP < 2 ^ 98 := by decide
  have : n * (wideP * wideP) ≤ 8192 * 2 ^ 98 := Nat.mul_le_mul hn.le big.le
  rw [Prime.Summed, add_mul_wide _ _ _ (by omega), add_mul, one_mul]
  exact ⟨by omega, by rw [Nat.cast_add, Nat.cast_mul, h.2]; rfl⟩
/-- The term of lane b in coefficient i, for one pair of polynomials. -/
def Prime.term (x s : List U64) (i b : ℕ) : Fp := (if b + i < 256 then 1 else -1) * resP x[(b + i) % 256]! * resP s[b]!

theorem Prime.star_pair {n y} (x s : Slice U64) (i m : Usize) (sum : U128) (hx : RedP x.val) (hs : RedP s.val) (lx : x.val.length = 256)
    (ls : s.val.length = 256) (hi : i.val < 256) (hm : m.val = 256 - i.val) (hn : n + 256 ≤ 8192) (h : Prime.Summed n y sum) :
    prime.star_loop0_loop0_loop0 ⟨0#usize, m⟩ i sum x s ⦃ r => Prime.Summed (n + m.val) (y + ∑ b ∈ range m.val, Prime.term x.val s.val i.val b) r ⦄ ∧
    ∀ sum', Prime.Summed (n + m.val) (y + ∑ b ∈ range m.val, Prime.term x.val s.val i.val b) sum' →
      prime.star_loop0_loop0_loop1 ⟨m, 256#usize⟩ i sum' x s ⦃ Prime.Summed (n + 256) (y + ∑ b ∈ range 256, Prime.term x.val s.val i.val b) ⦄ := by
  refine ⟨?_, fun sum' h' => ?_⟩
  · unfold prime.star_loop0_loop0_loop0
    refine index_loop _ (fun k r => Prime.Summed (n + k) (y + ∑ b ∈ range k, Prime.term x.val s.val i.val b) r) _ _ _ _ (by simp)
      (by simpa using h) ?_ ?_
    · intro b it it' r hb e hr
      simp only [prime.star_loop0_loop0_loop0.body, e, lift, bind_tc_ok]
      step as ⟨p, hp⟩
      refine spec_bind (slice_at_spec x p (by omega)) fun u eu => spec_bind (slice_at_spec s b (by omega)) fun v ev => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := hr.add (by omega) u v (eu ▸ (redP_get hx _).le) (ev ▸ (redP_get hs _).le)
      rwa [sum_range_succ, ← add_assoc, ← add_assoc, Prime.term, if_pos (by omega), one_mul, Nat.mod_eq_of_lt (by omega), ← hp, ← eu, ← ev]
    · intro it it' r e hr
      simp only [prime.star_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · unfold prime.star_loop0_loop0_loop1
    refine index_loop _ (fun k r => m.val ≤ k ∧ Prime.Summed (n + k) (y + ∑ b ∈ range k, Prime.term x.val s.val i.val b) r) _ _ _ _
      (by show _ ≤ 256; omega) ⟨le_rfl, h'⟩ ?_ ?_
    · rintro b it it' r hb e ⟨lo, hr⟩
      have hb : b.val < 256 := hb
      simp only [prime.star_loop0_loop0_loop1.body, e, lift, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨p', hp'⟩
      refine spec_bind (slice_at_spec x p' (by omega)) fun u eu => spec_bind primeP_spec fun w hw =>
        spec_bind (slice_at_spec s b (by omega)) fun v ev => ?_
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      have lu : u.val < wideP := eu ▸ redP_get hx _
      have ew : (core.num.U64.wrapping_sub w u).val = wideP - u.val := by
        rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, hw]
        rw [wideP_eq] at lu ⊢; omega
      have := hr.add (by omega) (core.num.U64.wrapping_sub w u) v (by omega) (ev ▸ (redP_get hs _).le)
      rwa [sum_range_succ, ← add_assoc, ← add_assoc, Prime.term, if_neg (by omega), show (b.val + i.val) % 256 = p'.val by omega, ← eu, ← ev,
        show -1 * resP u = resP (core.num.U64.wrapping_sub w u) by
          rw [resP, resP, ew, Nat.cast_sub lu.le, ZMod.natCast_self]; ring]
    · rintro it it' r e ⟨-, hr⟩
      simp only [prime.star_loop0_loop0_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem Prime.star_sum (x s : Slice U64) (i p : Usize) (hx : RedP x.val) (hs : RedP s.val) (hp : p.val ≤ 32) (lx : 256 * p.val ≤ x.val.length)
    (ls : 256 * p.val ≤ s.val.length) (hi : i.val < 256) : prime.star_loop0_loop0 ⟨0#usize, p⟩ x s i 0#u128 ⦃
      Prime.Summed (256 * p.val) (starAt p.val (fun k => resP x.val[k]!) (fun k => resP s.val[k]!) 0 i.val) ⦄ := by
  unfold prime.star_loop0_loop0
  refine index_loop _ (fun k r => Prime.Summed (256 * k) (∑ l ∈ range k, ∑ b ∈ range 256, (if b + i.val < 256 then 1 else -1) *
    resP x.val[256 * (p.val * 0 + l) + (b + i.val) % 256]! * resP s.val[256 * l + b]!) r) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · intro l it it' r hl e hr
    simp only [prime.star_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step as ⟨a3, h3⟩
    step as ⟨x1, ex, lx1⟩
    step as ⟨a4, h4⟩
    step as ⟨a5, h5⟩
    step as ⟨a6, h6⟩
    step as ⟨s1, es, ls1⟩
    step as ⟨m, hm⟩
    have lx1 : x1.val.length = 256 := by have : x1.val.length = _ := lx1; omega
    have ls1 : s1.val.length = 256 := by have : s1.val.length = _ := ls1; omega
    have sub : ∀ {v : List U64} {a b}, RedP v → RedP (v.slice a b) := fun h y hy => h y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    obtain ⟨g1, g2⟩ := Prime.star_pair x1 s1 i m r (ex ▸ sub hx) (es ▸ sub hs) lx1 ls1 hi hm (by omega) hr
    refine spec_bind g1 fun r1 hr1 => ?_
    step as ⟨m', hm'⟩
    obtain rfl : m' = m := UScalar.eq_of_val_eq (by omega)
    refine spec_bind (g2 r1 hr1) fun r2 hr2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ, mul_add, mul_one]
    convert hr2 using 2
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    rw [Prime.term, ex, es, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), h1, h4, mul_zero, zero_add]
  · intro it it' r e hr
    simp only [prime.star_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

@[step] theorem starP_spec (x s : Slice U64) (count : Usize) (hx : RedP x.val) (hs : RedP s.val) (hp : s.val.length / 256 ≤ 32)
    (lx : 256 * (s.val.length / 256) ≤ x.val.length) (hc : count.val ≤ 256) : prime.star x s count ⦃ r => r.val.length = count.val ∧
      ∀ i < count.val, IsP r.val[i]! (starAt (s.val.length / 256) (fun k => resP x.val[k]!) (fun k => resP s.val[k]!) 0 i) ⦄ := by
  unfold prime.star
  step as ⟨out, ho⟩
  unfold prime.star_loop0
  refine index_loop _ (fun k r => r.val.length = count.val ∧
    ∀ i < k, IsP r.val[i]! (starAt (s.val.length / 256) (fun k => resP x.val[k]!) (fun k => resP s.val[k]!) 0 i)) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [prime.star_loop0.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    have ep : p.val = s.val.length / 256 := by simpa using ep
    refine spec_bind (Prime.star_sum x s i p hx hs (by omega) (by omega) (by omega) (by omega)) fun z hz => ?_
    have small : z.val < 2 ^ 110 := by
      have : 256 * p.val * (wideP * wideP) ≤ 8192 * (wideP * wideP) := Nat.mul_le_mul_right _ (by omega)
      exact (hz.1.trans this).trans_lt (by decide)
    refine spec_bind (reduceP z small) fun y hy => ?_
    rw [hz.2, ep] at hy
    step as ⟨o, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun j hj => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    by_cases c : j = i.val
    · subst c
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · have : (r.val.set i.val y)[j]! = r.val[j]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this]; exact h2 j (by omega)
  · intro it it' r e hr
    simp only [prime.star_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

end Refine.SeedEngine.Proof
