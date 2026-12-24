import Refine.RimeEarned.Proof.FixedSet.Check.New
import Refine.RimeEarned.Proof.Spectrum
import Refine.RimeEarned.Proof.Test
/-! # The energy and the level of a sample -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {s : check.Sampled} {ρ : Row} {X : ℕ → ℤ} {z : R}
theorem Kept.k (h : Kept s ρ X) : ρ.l ≤ 7 ∧ ρ.k = ρ.l + 1 := by have := h.row.sizes.k; omega
theorem Kept.within (h : Kept s ρ X) : Within (256 * (ρ.l + (ρ.l + 1))) (2 ^ 18) X := fun p hp => by
  by_cases q : p < 256 * ρ.l
  · exact short_one h.row.1 h.short p q
  · have := short_two h.row.1 h.short (p - 256 * ρ.l) (by omega)
    rw [show 256 * ρ.l + (p - 256 * ρ.l) = p by omega] at this
    rw [abs_le]; push_cast; omega
theorem square_le (h : Kept s ρ X) (hz : Ball z) {p : ℕ} (hp : p < 256 * (ρ.l + (ρ.l + 1))) : |times z X p * times z X p| ≤ 2 ^ 48 :=
  (abs_mul_le (times_within hz h.within p hp) (times_within hz h.within p hp)).trans (by norm_num)
/-- The square of the shift at place number n of scored row r, where the scored rows start at polynomial a. -/
def squareAt (z : R) (X : ℕ → ℤ) (a m : ℕ) (v : List U8) (r n : ℕ) : ℤ :=
  times z X (256 * a + (256 * r + (v[m * r + n]!).val)) * times z X (256 * a + (256 * r + (v[m * r + n]!).val))
theorem squareAt_le (h : Kept s ρ X) (hz : Ball z) (v : List U8) {r : ℕ} (hr : r < ρ.l) (n : ℕ) :
    0 ≤ squareAt z X (ρ.l + 1) ρ.m v r n ∧ squareAt z X (ρ.l + 1) ρ.m v r n ≤ 2 ^ 48 :=
  ⟨mul_self_nonneg _, (le_abs_self _).trans (square_le h hz (by have : (v[ρ.m * r + n]!).val < 256 := UScalar.hBounds _; omega))⟩
theorem row_energy (h : Kept s ρ X) (u : samples.Sample) (hc : IsSparse u.c z) (t : I64) (ht : 0 ≤ t.val ∧ t.val ≤ 2 ^ 58)
    (r : Usize) (hr : r.val < ρ.l) : check.Sampled.level_loop0_loop0 s ⟨0#usize, s.row.m⟩ u t r s.two.val[r.val]!
      ⦃ w => w.1 = u ∧ w.2.val = t.val + ∑ n ∈ range ρ.m, squareAt z X (ρ.l + 1) ρ.m u.sets.val r.val n ⦄ := by
  have hm := h.row.sizes.m; have em := h.row.m
  have hk := h.k
  have b1 : ρ.m * r.val ≤ 41 * 6 := Nat.mul_le_mul hm.2 (by omega)
  unfold check.Sampled.level_loop0_loop0
  refine index_loop _ (fun k (y : I64) => y.val = t.val + ∑ n ∈ range k, squareAt z X (ρ.l + 1) ρ.m u.sets.val r.val n ∧ 0 ≤ y.val ∧
    y.val ≤ t.val + k * 2 ^ 48) _ _ _ _ (by simp) ⟨by simp, ht.1, by simp⟩ ?_ ?_
  · rintro n it it' y hn e ⟨h1, h2, h3⟩
    have := usize_big
    unfold check.Sampled.level_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (Usize.mul_spec (x := s.row.m) (y := r) (by rw [em]; omega)) fun i hi => ?_
    rw [em] at hi
    step as ⟨i1, hi1⟩
    refine spec_bind (aget u.sets i1 (by show _ < 287; omega)) fun v hv => spec_bind (row_spec hc v) fun row hrow => ?_
    have lv : v.val < 256 := v.hBounds
    refine spec_bind (coefficient_spec (f := fun j => X (256 * (ρ.l + 1) + (256 * r.val + j))) row _ hrow (fun j hj => turn_le hc.ball lv hj)
      fun j hj => Holds.at h.two hr hj) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ew : w.val = times z X (256 * (ρ.l + 1) + (256 * r.val + v.val)) := by
      rw [hw, times, show (256 * (ρ.l + 1) + (256 * r.val + v.val)) % 256 = v.val by omega,
        show (256 * (ρ.l + 1) + (256 * r.val + v.val)) / 256 = ρ.l + 1 + r.val by omega]
      exact sum_congr rfl fun j _ => by congr 2; ring
    have sq : squareAt z X (ρ.l + 1) ρ.m u.sets.val r.val n.val = w.val * w.val := by rw [squareAt, ← hi, ← hi1, ← hv, ← ew]
    have m := squareAt_le h hc.ball u.sets.val hr n.val
    rw [sq] at m
    have e1 := mul64 w w (by rw [abs_lt]; omega)
    rw [add64 _ _ (by rw [e1, abs_lt]; omega), e1, sum_range_succ, sq]
    push_cast
    omega
  · rintro it it' y e ⟨h1, -⟩
    unfold check.Sampled.level_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, em ▸ h1⟩
theorem rowSum_le (h : Kept s ρ X) (hz : Ball z) (v : List U8) {r : ℕ} (hr : r < ρ.l) :
    0 ≤ ∑ n ∈ range ρ.m, squareAt z X (ρ.l + 1) ρ.m v r n ∧ ∑ n ∈ range ρ.m, squareAt z X (ρ.l + 1) ρ.m v r n ≤ 2 ^ 54 := by
  have hm := h.row.sizes.m
  exact ⟨sum_nonneg fun n _ => (squareAt_le h hz v hr n).1,
    (sum_le_card_nsmul _ _ ((2 : ℤ) ^ 48) fun n _ => (squareAt_le h hz v hr n).2).trans (by simp; omega)⟩
theorem places_sum (f : ℕ → ℤ) (m k : ℕ) (v : List U8) :
    ((placesOf m k v).map f).sum = ∑ r ∈ range k, ∑ n ∈ range m, f (256 * (r + 1) + (v[m * r + n]!).val) := by
  induction k with
  | zero => simp [placesOf]
  | succ k ih =>
    rw [sum_range_succ, ← ih, placesOf, placesOf, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
theorem refined_spec (h : Kept s ρ X) (u : samples.Sample) (hc : IsSparse u.c z) :
    check.Sampled.level_loop0 s ⟨0#usize, alloc.vec.Vec.len s.two⟩ s.two u 0#i64
      ⦃ w => w.1 = u ∧ w.2.val = ∑ r ∈ range ρ.l, ∑ n ∈ range ρ.m, squareAt z X (ρ.l + 1) ρ.m u.sets.val r n ∧ 0 ≤ w.2.val ⦄ := by
  have hk := h.k
  have ln : (alloc.vec.Vec.len s.two).val = ρ.l := by rw [← h.two.1]; simp
  unfold check.Sampled.level_loop0
  refine index_loop _ (fun k (y : samples.Sample × I64) => y.1 = u ∧
    y.2.val = ∑ r ∈ range k, ∑ n ∈ range ρ.m, squareAt z X (ρ.l + 1) ρ.m u.sets.val r n ∧ 0 ≤ y.2.val ∧ y.2.val ≤ k * 2 ^ 54) _ _ _ _ (by simp)
    ⟨rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro r it it' ⟨u', y⟩ hr e ⟨rfl, h1, h2, h3⟩
    rw [ln] at hr
    dsimp only at h1 h2 h3
    unfold check.Sampled.level_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vget _ r (by rw [h.two.1]; exact hr)) fun x hx => ?_
    have := rowSum_le h hc.ball u'.sets.val hr
    rw [hx]
    refine spec_bind (row_energy h u' hc y ⟨h2, by omega⟩ r hr) fun ⟨u1, t⟩ ⟨e1, ht⟩ => (spec_ok _).2 ⟨_, rfl, e1, ?_⟩
    dsimp only at ht ⊢
    exact ⟨by rw [ht, h1, sum_range_succ], by omega, by push_cast; omega⟩
  · rintro it it' ⟨u', y⟩ e ⟨h0, h1, h2, -⟩
    unfold check.Sampled.level_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, ln ▸ h1, h2⟩
theorem level_spec (h : Kept s ρ X) {u y} (hu : IsSample ρ u y) : check.Sampled.level s u ⦃ r =>
    r.val ≤ 2 ^ 62 ∧ ∀ k : ℕ, k < r.val ↔ 2 ^ 36 * (k : ℤ) < ρ.energy (times y.1 X) y.2 ⦄ := by
  have hc := hu.c.1
  have hk := h.k
  have ha (j) (hj : j < 128) : (u.auto.val[j]!).val = auto y.1 j ∧ |auto y.1 j| ≤ 59 := ⟨(ints_get hu.auto).2 j hj, auto_le hc.ball j (by omega)⟩
  have lg := h.gram.1
  unfold check.Sampled.level
  refine spec_bind (refined_spec h u hc) fun ⟨u1, t⟩ ⟨e0, ht, t0⟩ => ?_
  dsimp only at e0 ht t0
  subst e0
  simp only [roots]
  step as ⟨g1, e1, l1⟩
  refine spec_bind (norm_of_spec _ g1 (G := gram X 0 ρ.l) ha (le_of_eq l1.symm) fun j hj => ⟨by
    rw [e1, get_slice _ _ _ (by simpa using hj), zero_add, (h.gram.2 j hj).1],
    gram_small (fun p hp => h.within _ (by omega)) (by omega) (by omega)⟩) fun one h1 => ?_
  step as ⟨g2, e2, l2⟩
  refine spec_bind (norm_of_spec _ g2 (G := gram X ρ.l 1) ha (by rw [e2]; simp [lg]) fun j hj => ⟨by
    rw [e2, get_drop]; exact (h.gram.2 j hj).2.1,
    gram_small (fun p hp => h.within _ (by omega)) (by norm_num) (by omega)⟩) fun zero h0 => ?_
  step as ⟨n, hn⟩
  have hn : n.val = 256 := hn
  step as ⟨g3, e3, l3⟩
  rw [hn] at e3
  refine spec_bind (norm_of_spec _ g3 (G := gram X (ρ.l + 1) ρ.l) ha (by rw [e3]; simp [lg]) fun j hj => ⟨by
    rw [e3, get_drop]; exact (h.gram.2 j hj).2.2,
    gram_small (fun p hp => h.within _ (by omega)) (by omega) (by omega)⟩) fun two h2 => ?_
  rw [← times_norm] at h1 h0 h2
  have p1 : 0 ≤ one.val := h1 ▸ sum_nonneg fun _ _ => sq_nonneg _
  have p0 : 0 ≤ zero.val := h0 ▸ sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ two.val := h2 ▸ sum_nonneg fun _ _ => sq_nonneg _
  have top (a : I64) : a.val < 2 ^ 63 := by scalar_tac
  have q1 := top one; have q0 := top zero; have q2 := top two; have q3 := top t
  simp only [lift, bind_tc_ok]
  refine spec_bind (weigh_spec h.row _ _ _ _ (by
    simp only [core.convert.num.FromI128I64.from_val_eq, abs_le]; omega)) fun E eE => ?_
  simp only [core.convert.num.FromI128I64.from_val_eq] at eE
  have bE : 0 ≤ E.val ∧ E.val ≤ 2 ^ 82 := by
    have := h.row.sizes.b; have := h.row.sizes.W
    have k (b : ℕ) (hb : b ≤ 2 ^ 16) {y : ℤ} (h0 : 0 ≤ y) (hy : y < 2 ^ 63) : 0 ≤ b * y ∧ b * y ≤ 2 ^ 79 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) h0, (mul_le_mul (show (b : ℤ) ≤ 2 ^ 16 by exact_mod_cast hb) hy.le h0 (by norm_num)).trans (by norm_num)⟩
    have := k ρ.b1 (by omega) p1 q1; have := k ρ.bW (by omega) p0 q0
    have := k ρ.bA (by omega) p2 q2; have := k (ρ.bB - ρ.bA) (by omega) t0 q3
    omega
  have eE : E.val = ρ.energy (times y.1 X) y.2 := by
    rw [eE, Row.energy, Exact.weight_sum h.row.sizes hu.sets.2.1 hu.sets.2.2, hu.sets.1, places_sum, h1, h0, h2, ht,
      show ρ.k - 1 = ρ.l by omega]
    have i1 (p : ℕ) : 256 * ρ.l + (256 + p) = 256 * (ρ.l + 1) + p := by omega
    have i2 (r v : ℕ) : 256 * ρ.l + (256 * (r + 1) + v) = 256 * (ρ.l + 1) + (256 * r + v) := by omega
    simp only [squareAt, pow_two, Nat.mul_zero, Nat.zero_add, Nat.mul_one, i1, i2, Int.add_assoc]
  step as ⟨a, ea⟩
  have ea : a.val = 2 ^ 36 := by
    rw [ea, Int.shiftLeft_eq, one_mul, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]; decide
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  rw [Signed.add128 _ _ (by rw [abs_lt]; omega), hv, ea, Int.shiftRight_eq_div_pow] at hw
  have ec : ((IScalar.hcast .U64 w).val : ℤ) = (E.val + (2 ^ 36 - 1)) / 2 ^ 36 := by
    rw [IScalar.hcast_val_eq, hw, show (2 : ℤ) ^ UScalarTy.U64.numBits = 2 ^ 64 from rfl]; omega
  refine ⟨by omega, fun k => ?_⟩
  rw [← eE]
  omega
end Refine.RimeEarned.FixedSet.Check
