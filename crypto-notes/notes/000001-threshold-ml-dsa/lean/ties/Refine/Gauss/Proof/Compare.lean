import Refine.Gauss.Proof.Base
/-! # The comparison with the threshold, and the count of ties -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

theorem num_lt_succ (u v : ℕ → Bool) (t : ℕ) : decide (num u (t + 1) < num v (t + 1)) =
    (!u t && v t || !(u t ^^ v t) && decide (num u t < num v t)) := by
  have hu := num_lt u t
  have hv := num_lt v t
  rw [num_succ, num_succ]
  cases u t <;> cases v t <;> simp <;> omega
theorem num_eq_succ (u v : ℕ → Bool) (t : ℕ) : decide (num u (t + 1) = num v (t + 1)) =
    (decide (num u t = num v t) && !(u t ^^ v t)) := by
  have hu := num_lt u t
  have hv := num_lt v t
  rw [num_succ, num_succ]
  cases u t <;> cases v t <;> simp <;> omega
/-- Bit t of lo. -/
def loBit (L : ℕ) (X : ℕ → Bool) (g t : ℕ) : Bool :=
  (X (45 * L + t) ^^ X (45 * L + 60 + g + t)) ^^ X (46 * L + 119 + 2 * g + t)
theorem low_eq (L : ℕ) (X : ℕ → Bool) (g : ℕ) : low L X g = num (loBit L X g) 60 := bitsNat_eq (loBit L X g) id 60
/-- Bit t of hi 2^60 + lo. -/
def uBit (L : ℕ) (X : ℕ → Bool) (g t : ℕ) : Bool := if t < 60 then loBit L X g t else X (L * (9 + (t - 60)) + g)
theorem uBit_low (L : ℕ) (X : ℕ → Bool) (g : ℕ) : num (uBit L X g) 60 = low L X g :=
  (num_congr fun _ ht => if_pos ht).trans (low_eq L X g).symm
theorem uBit_high (L : ℕ) (X : ℕ → Bool) (g t : ℕ) : uBit L X g (60 + t) = X (L * (9 + t) + g) := by
  rw [uBit, if_neg (by omega), Nat.add_sub_cancel_left]
theorem uBit_all (L : ℕ) (X : ℕ → Bool) (g : ℕ) : num (uBit L X g) (60 + 36) = high L X g * 2 ^ 60 + low L X g := by
  rw [num_add, uBit_low, high, bitsNat_eq, num_congr fun t _ => uBit_high L X g t, add_comm, mul_comm]
theorem high_bits (e : ℕ) : num (fun t => e.testBit (60 + t)) 36 = e % 2 ^ 96 / 2 ^ 60 := by
  have h := num_add e.testBit 60 36
  have hl := num_lt e.testBit 60
  rw [num_testBit e (60 + 36)] at h
  show _ = e % 2 ^ (60 + 36) / 2 ^ 60
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]

@[step] theorem borrow_spec (u v below : Four) : sampler.borrow u v below
    ⦃ r => ∀ z, fb r z = (!fb u z && fb v z || !(fb u z ^^ fb v z) && fb below z) ⦄ := by
  unfold sampler.borrow
  step as ⟨a, h0⟩
  step as ⟨a1, h1⟩
  step as ⟨a2, h2⟩
  step as ⟨a3, h3⟩
  step as ⟨a4, h4⟩
  refine spec_mono (or_spec a1 a4) fun r hr z => ?_
  rw [hr, h4, h3, h2, h1, h0]

theorem compare_low_spec (planes : Planes) (L g : Usize) (entry : Array Four 104#usize) (e : Col → ℕ) (hL : L.val ≤ 60)
    (hg : g.val + 3 < L.val)
    (he : ∀ b < 104, ∀ z, fb entry.val[b]! z = (e z).testBit b) :
    sampler.compare_low planes L g entry
      ⦃ r => ∀ z : Col, fb r z = decide (low L.val (plane planes z.2) (g.val + z.1) < e z % 2 ^ 60) ⦄ := by
  unfold sampler.compare_low sampler.compare_low_loop
  refine range_loop _ 60 (fun t (r : Four) => ∀ z : Col, fb r z =
    decide (num (loBit L.val (plane planes z.2) (g.val + z.1)) t < num (e z).testBit t)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro t it it' r ht q hr
    simp only [sampler.compare_low_loop.body, q, bind_tc_ok]
    step as ⟨j0, d0⟩
    step as ⟨j1, d1⟩
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨a, ha⟩
    step as ⟨j2, d2⟩
    step as ⟨j3, d3⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨a1, ha1⟩
    step as ⟨p, hp⟩
    step as ⟨j4, d4⟩
    step as ⟨i5, e5⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step with at_spec as ⟨a4, ha4⟩
    step as ⟨r1, hr1⟩
    refine ⟨_, rfl, fun z => ?_⟩
    have eu : fb a3 z = loBit L.val (plane planes z.2) (g.val + z.1) t.val := by
      rw [ha3, hp, ha2, ha1, ha, loBit, Bool.xor_assoc, e5, e4, e3, e2, e1, e0, d4, d3, d2, d1, d0]
      rw [show 45 * L.val + t.val + z.1.val * 0 = 45 * L.val + t.val by omega,
        show 45 * L.val + 60 + g.val + t.val + z.1.val * 1 = 45 * L.val + 60 + (g.val + z.1.val) + t.val by omega,
        show 46 * L.val + 119 + 2 * g.val + t.val + z.1.val * 2 = 46 * L.val + 119 + 2 * (g.val + z.1.val) + t.val by omega]
    rw [hr1, num_lt_succ, hr, eu, ha4, he _ (by omega)]
  · rintro it r q hr
    simp only [sampler.compare_low_loop.body, q, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun z => by rw [hr, low_eq, num_testBit]⟩

theorem compare_high_spec (planes : Planes) (L g : Usize) (entry : Array Four 104#usize) (lo : Four) (e : Col → ℕ)
    (hL : L.val ≤ 60) (hg : g.val + 3 < L.val) (he : ∀ b < 104, ∀ z, fb entry.val[b]! z = (e z).testBit b)
    (hl : ∀ z : Col, fb lo z = decide (low L.val (plane planes z.2) (g.val + z.1) < e z % 2 ^ 60)) :
    sampler.compare_high planes L g entry lo ⦃ r => ∀ z : Col,
      fb r.1 z = decide (high L.val (plane planes z.2) (g.val + z.1) * 2 ^ 60 + low L.val (plane planes z.2) (g.val + z.1) < e z % 2 ^ 96) ∧
      fb r.2 z = decide (high L.val (plane planes z.2) (g.val + z.1) = e z % 2 ^ 96 / 2 ^ 60) ⦄ := by
  unfold sampler.compare_high sampler.compare_high_loop
  refine range_loop _ 36 (fun t (r : Four × Four) => ∀ z : Col,
    fb r.1 z = decide (num (uBit L.val (plane planes z.2) (g.val + z.1)) (60 + t) < num (e z).testBit (60 + t)) ∧
    fb r.2 z = decide (num (fun t => plane planes z.2 (L.val * (9 + t) + (g.val + z.1))) t =
      num (fun t => (e z).testBit (60 + t)) t)) _ _ (lo, sampler.ONES) rfl (by simp) (fun z => ?_) ?_ ?_
  · exact ⟨by show fb lo z = decide (num _ 60 < num _ 60); rw [hl, uBit_low, num_testBit], by simp⟩
  · rintro t it it' ⟨r, s⟩ ht q hr
    simp only [sampler.compare_high_loop.body, q, bind_tc_ok]
    step as ⟨i, e0⟩
    have hm : L.val * i.val ≤ 60 * 44 := Nat.mul_le_mul hL (by omega)
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨u, hu⟩
    step as ⟨i3, e3⟩
    step with at_spec as ⟨a, ha⟩
    step as ⟨r1, hr1⟩
    step as ⟨i4, e4⟩
    step with at_spec as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, fun z => ?_⟩
    have eu : fb u z = plane planes z.2 (L.val * (9 + t.val) + (g.val + z.1)) := by
      rw [hu, e2, e1, e0]; congr 1; simp; omega
    have hz := hr z
    dsimp only at hz ⊢
    rw [← add_assoc, num_lt_succ, num_eq_succ, uBit_high, hr1, hs1, ha3, ha2, ha1, ha, e3, e4, he _ (by omega), eu, hz.1, hz.2]
    exact ⟨rfl, rfl⟩
  · rintro it ⟨r, s⟩ q hr
    simp only [sampler.compare_high_loop.body, q, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun z => ?_⟩
    have hz := hr z
    rw [uBit_all, num_testBit, high_bits, ← bitsNat_eq (plane planes z.2) fun t => L.val * (9 + t) + (g.val + z.1)] at hz
    exact hz

theorem count_spec (t : sampler.Ties) (n : ℕ → ℕ) (h : TiesIs t n) (tie : U64) :
    sampler.Ties.count t tie ⦃ r => TiesIs r fun i => n i + if tie.val.testBit i then 1 else 0 ⦄ := by
  unfold sampler.Ties.count
  simp only [Std.lift, bind_tc_ok, spec_ok]
  intro i hi
  obtain ⟨h0, h1, h2⟩ := h i hi
  simp only [UScalar.val_and, UScalar.val_or, UScalar.val_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h0, h1, h2]
  by_cases d : tie.val.testBit i = true
  swap
  · simp [d]
  · simp only [d, if_true]
    by_cases a : n i % 2 = 1 <;> by_cases b : n i / 2 % 2 = 1 <;> by_cases c : 4 ≤ n i <;> simp [a, b, c] <;> omega
end Refine.Gauss
