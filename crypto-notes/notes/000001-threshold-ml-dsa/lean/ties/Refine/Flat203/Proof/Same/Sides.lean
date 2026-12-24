-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.MatrixSide
import Refine.Flat203.Proof.Same.Run
/-! # The sums over keys, and the tests on the rows -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Refine.Flat Refine.Flat.Tape Rust aggregate_flat_verify_203
open Aggregate.Flat (Digested eqR)

theorem vec_to {T : Type} (v : alloc.vec.Vec T) (e : Usize) (h : e.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := e } ⦃ s => s.val = v.val.take e.val ⦄ := by
  refine WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨e⟩ v.slice h) fun s hs => ?_
  exact hs.1.trans (by simp [List.slice]; rfl)
theorem vec_from {T : Type} (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a } ⦃ s => s.val = v.val.drop a.val ⦄ := by
  refine WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ v.slice h) fun s hs => ?_
  exact hs.1

variable [X : Ext] {dig : Bool} {S : Digested} {x : Points Fq Fp} {st : statement.held.Statement} {r : primes.Rounds}
  {R : Type} (rn : run.Runner R) (ru : R)

theorem StIs.slots_ok (h : StIs st dig S) : st.slots ⦃ _ => True ⦄ := by
  unfold statement.held.Statement.slots
  refine WP.spec_bind h.count_eq fun s hs => WP.spec_mono (h.pin.slots_spec s hs) fun _ _ => trivial

theorem held_matrix_side_spec (h : StIs st true S) (hr : RoundsIs r S.n 4 true (shownAt B S) x) :
    primes.held.matrix_side rn st r ru ⦃ o => IsG o (sideG B S x) ⦄ := by
  unfold primes.held.matrix_side sides.plain.digest_slots
  obtain ⟨h1, h2, h3, h4, -⟩ := hr.digest rfl
  have hn := h.pin.small
  have hf := h.few
  refine WP.spec_bind h.slots_ok fun i _ => ?_
  refine WP.spec_bind (fp_eq_table_spec r.digest.slot.deref (by simpa using h1) (by omega)) fun sl hs => ?_
  refine WP.spec_bind (ring_index_spec r.digit.deref r.digest.coefficient.deref (by simpa using h3) (by simpa using h2) le_rfl)
    fun pt hp => ?_
  refine WP.spec_bind (matrix_side_spec rn ru h sl.deref pt.deref (by simpa using hs) hf.1 (by simpa using hp) h4) fun m hm => ?_
  refine WP.spec_bind h.count_eq fun c hc => ?_
  refine WP.spec_bind (vec_from sl c (by rw [hs.1]; omega)) fun s5 h5 => ?_
  have := h.pin.slots.2
  refine WP.spec_mono (side_value_held (len := 2 ^ S.n - S.s) h.pin hr hm s5 (by rw [h5, hc]; exact hs.drop _) (by omega))
    fun o ho => ?_
  rw [sideG_eq B S x hf.1]
  exact ho

theorem over_digest_spec (h : StIs st dig S) (hr : RoundsIs r S.n 4 dig (shownAt B S) x) :
    primes.held.over_digest rn st r ru ⦃ o => ∃ a b, o = .Ok (a, b) ∧
      IsG a (if dig then sideG B S x else 1) ∧ IsG b (if dig then x.claim' else 0) ⦄ := by
  unfold primes.held.over_digest
  rw [h.pin.digested, bind_tc_ok]
  cases dig
  · simp only [Bool.false_eq_true, if_false]
    step with fp_ONE_spec as ⟨f, hf⟩
    exact ⟨_, _, rfl, hf, IsG.zero⟩
  · simp only [if_true]
    step with held_matrix_side_spec rn ru h hr as ⟨f, hf⟩
    step with digest_claim_held h hr as ⟨g, hg⟩
    rw [paired_eq]
    exact (WP.spec_ok _).2 ⟨_, _, rfl, hf, hg⟩

/-- What the public sums give, for weights on slots and a point on coefficients: they are returned exactly if yes holds. -/
def Clears (st : statement.held.Statement) (n : ℕ) (x : Points Fq Fp) (yes : Prop) (c₀ c₁ : Fq) : Prop :=
  ∀ slots xu : Slice fq.F, Pt IsF slots.val (2 ^ n) (eqR n x.xs) → Pt IsF xu.val 8 x.xu →
    primes.held.clear_sums rn st slots xu ru ⦃ o => match o with
      | .Ok c => yes ∧ IsF c.val[0]! c₀ ∧ IsF c.val[1]! c₁
      | .Err _ => ¬ yes ⦄
/-- The sums over F. -/
def RingIs (o : primes.held.OverRing) (S : Digested) (x : Points Fq Fp) (c₀ c₁ : Fq) : Prop :=
  Pt IsF o.keys.val 6 (column A S x.rho x.xs x.xu) ∧ IsF o.sum (∑ i ∈ range 256, omega x.rho x.xu i) ∧
    IsF o.clear.val[0]! c₀ ∧ IsF o.clear.val[1]! c₁ ∧ IsF o.set (signed S x)

variable {yes : Prop} {c₀ c₁ : Fq}
theorem over_ring_spec (h : StIs st dig S) (hr : RoundsIs r S.n 4 dig (shownAt B S) x) (hc : Clears rn ru st S.n x yes c₀ c₁) :
    primes.held.over_ring rn st r ru ⦃ o => match o with
      | .Ok o => yes ∧ RingIs o S x c₀ c₁
      | .Err _ => ¬ yes ⦄ := by
  unfold primes.held.over_ring sides.plain.ring_slots
  have hn := h.pin.small
  have hf := h.few
  refine WP.spec_bind h.slots_ok fun i _ => ?_
  refine WP.spec_bind (fq_eq_table_spec r.ring.slot.deref (by simpa using hr.xs) (by omega)) fun sl hs => ?_
  refine WP.spec_bind (key_side_spec rn ru h sl.deref r.transform.deref r.ring.coefficient.deref (by simpa using hs)
    (by simpa using hr.rho) (by simpa using hr.xu)) fun ks hk => ?_
  refine WP.spec_bind (hc sl.deref r.ring.coefficient.deref (by simpa using hs) (by simpa using hr.xu)) fun o ho => ?_
  rw [paired_eq]
  cases o with
  | Err e => simp only [bind_tc_ok, branch_err, residual_err]; exact (WP.spec_ok _).2 ho
  | Ok c =>
    simp only [bind_tc_ok, branch_ok]
    refine WP.spec_bind h.count_eq fun k hk' => ?_
    refine WP.spec_bind (vec_to sl k (by rw [hs.1]; omega)) fun s6 h6 => ?_
    refine WP.spec_bind (digest_total_spec s6 (by rw [h6, hk']; exact hs.take hf.1)) fun f hf' => ?_
    exact (WP.spec_ok _).2 ⟨ho.1, hk.1, hk.2, ho.2.1, ho.2.2, hf'⟩

theorem fits_eq (h : StIs st dig S) (hr : RoundsIs r S.n 4 dig (shownAt B S) x) : primes.held.fits st r = ok true := by
  have h8 : primes.COEFFICIENT_BITS = 8#usize := by simp [primes.COEFFICIENT_BITS]
  have h4 : primes.DIGIT_BITS = 4#usize := by simp [primes.DIGIT_BITS]
  have e1 : r.transform.len = 8#usize := UScalar.eq_of_val_eq (by simpa using hr.rho.1)
  have e2 : r.ring.coefficient.len = 8#usize := UScalar.eq_of_val_eq (by simpa using hr.xu.1)
  unfold primes.held.fits
  rw [h.pin.digested, h8, h4, e1, e2]
  cases dig
  · have e3 : r.digit.len = 0#usize := UScalar.eq_of_val_eq (by simp [(hr.plain (by simp)).2.2])
    simp [e3]
  · obtain ⟨-, h2, h3, -⟩ := hr.digest rfl
    have e3 : r.digit.len = 4#usize := UScalar.eq_of_val_eq (by simpa using h3.1)
    have e4 : r.digest.coefficient.len = 8#usize := UScalar.eq_of_val_eq (by simpa using h2.1)
    simp [e3, e4]

/-- The seven values from which the weights of the segments come. -/
def seven (S : Digested) (x : Points Fq Fp) (m : ℕ) : Fq :=
  if m < 5 then column A S x.rho x.xs x.xu m else if m = 5 then 0 - column A S x.rho x.xs x.xu 5
  else 0 - ∑ i ∈ range 256, omega x.rho x.xu i
/-- The weights and the value of the rows over F, in each form. -/
def wantOf (S : Digested) (x : Points Fq Fp) (c₀ c₁ : Fq) : pins.Form → ℕ × (ℕ → Fq) × Fq
  | .Whole => (12, S.weight A x.rho x.xs x.xu, wholeRing S x (S.weight A x.rho x.xs x.xu))
  | .Half => let w (m : ℕ) := if m < 5 then seven S x m else seven S x 6 * A.x ^ (m - 5)
    (11, w, x.claim + signed S x * 524091 * ∑ m ∈ range 5, w m - (seven S x 5 * c₀ + seven S x 6 * (c₁ * 523776) -
      (∑ k ∈ range 6, w (5 + k)) * (signed S x * 523777)))

theorem Z_val : planes.Z_OFFSET.val = 524091 := by simp [planes.Z_OFFSET]
theorem U_val : planes.U_OFFSET.val = 523777 := by simp [planes.U_OFFSET]
theorem W1_STEP_spec : primes.W1_STEP ⦃ r => r.val = 523776 ⦄ := by
  unfold primes.W1_STEP
  have := Q_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega

theorem ring_want_spec (form : pins.Form) {claim : fq.F} (hc : IsF claim x.claim) {o : primes.held.OverRing}
    (ho : RingIs o S x c₀ c₁) : primes.held.ring_want form claim o ⦃ w v =>
      Pt IsF w.val (wantOf S x c₀ c₁ form).1 (wantOf S x c₀ c₁ form).2.1 ∧ IsF v (wantOf S x c₀ c₁ form).2.2 ⦄ := by
  unfold primes.held.ring_want
  obtain ⟨hk, hs, h0, h1, hset⟩ := ho
  have hl := hk.1
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨t1, e5⟩
  have g5 : IsF t1 (column A S x.rho x.xs x.xu 5) := e5 ▸ hk.get (i := 5) (by omega)
  step with fq_sub_spec IsF.zero g5 as ⟨a5, g5'⟩
  step with fq_sub_spec IsF.zero hs as ⟨ms, g6⟩
  have h7 : Pt IsF (Array.make 7#usize [a0, a1, a2, a3, a4, a5, ms]).val 7 (seven S x) := by
    refine ⟨by simp, fun i hi => ?_⟩
    interval_cases i
    · exact e0 ▸ hk.get (i := 0) (by omega)
    · exact e1 ▸ hk.get (i := 1) (by omega)
    · exact e2 ▸ hk.get (i := 2) (by omega)
    · exact e3 ▸ hk.get (i := 3) (by omega)
    · exact e4 ▸ hk.get (i := 4) (by omega)
    · exact g5'
    · exact g6
  have hK := K_val
  have hL := L_val
  have hw : primes.ring_weights form (Array.make 7#usize [a0, a1, a2, a3, a4, a5, ms]) ⦃ w =>
      Pt IsF w.val (wantOf S x c₀ c₁ form).1 (wantOf S x c₀ c₁ form).2.1 ⦄ := by
    cases form
    · refine WP.spec_mono (ring_weights_whole _ h7) fun w hw => hw.congr fun m _ => ?_
      show _ = S.weight A x.rho x.xs x.xu m
      rcases lt_trichotomy m 5 with c | c | c
      · rw [if_pos (by omega), seven, if_pos c, weight_low A S _ _ _ c]
      · rw [c, if_pos (by omega), weight_five, seven, if_neg (by omega), if_pos rfl, zero_sub]
      · rw [if_neg (by omega), weight_high A S _ _ _ c, seven, if_neg (by omega), if_neg (by omega), zero_sub]
    · exact ring_weights_half _ h7
  refine WP.spec_bind hw fun w hw => ?_
  have hn : 11 ≤ (wantOf S x c₀ c₁ form).1 ∧ (wantOf S x c₀ c₁ form).1 ≤ 12 := by
    cases form <;> simp [wantOf]
  have hwl := hw.1
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = (wantOf S x c₀ c₁ form).1 - 6 := by rw [hi1, ← hwl, hK]; simp
  refine WP.spec_bind (vec_from w i1 (by omega)) fun s hs' => ?_
  have hlast : Pt IsF s.val 6 fun k => (wantOf S x c₀ c₁ form).2.1 ((wantOf S x c₀ c₁ form).1 - 6 + k) := by
    have := hw.drop i1.val
    rwa [← hs', hi1', show (wantOf S x c₀ c₁ form).1 - ((wantOf S x c₀ c₁ form).1 - 6) = 6 by omega] at this
  step with digest_total_spec s hlast as ⟨last, g7⟩
  refine WP.spec_bind (Pₘ := fun v => IsF v (match form with
    | .Whole => (∑ k ∈ range 6, (wantOf S x c₀ c₁ form).2.1 (6 + k)) * signed S x
    | .Half => seven S x 5 * c₀ + seven S x 6 * (c₁ * 523776) -
      (∑ k ∈ range 6, (wantOf S x c₀ c₁ form).2.1 (5 + k)) * (signed S x * 523777))) ?_ fun pb g8 => ?_
  · cases form
    · exact fq_mul_spec g7 hset
    · have : o.clear.val.length = 2 := by simp
      dsimp only
      step as ⟨f, ef⟩
      have gf : IsF f c₀ := by rw [ef, ← getElem!_pos]; exact h0
      step with fq_mul_spec g5' gf as ⟨f1, g1⟩
      step as ⟨f2, ef2⟩
      have gf2 : IsF f2 c₁ := by rw [ef2, ← getElem!_pos]; exact h1
      step with W1_STEP_spec as ⟨i2, hi2⟩
      step with fq_scale_spec gf2 i2 (by omega) as ⟨f3, g3⟩
      step with fq_mul_spec g6 g3 as ⟨f4, g4⟩
      step with fq_add_spec g1 g4 as ⟨f5, g5⟩
      step with fq_scale_spec hset planes.U_OFFSET (by rw [U_val]; omega) as ⟨f6, g6'⟩
      step with fq_mul_spec g7 g6' as ⟨f7, g7'⟩
      rw [hi2] at g5
      rw [U_val] at g7'
      exact fq_sub_spec g5 g7'
  · step with fq_scale_spec hset planes.Z_OFFSET (by rw [Z_val]; omega) as ⟨f, gf⟩
    refine WP.spec_bind (vec_to w mldsa.L (by omega)) fun s1 hs1 => ?_
    step with digest_total_spec s1 (by rw [hs1, hL]; exact hw.take (by omega)) as ⟨f1, g1⟩
    step with fq_mul_spec gf g1 as ⟨f2, g2⟩
    step with fq_add_spec hc g2 as ⟨f3, g3⟩
    step with fq_sub_spec g3 g8 as ⟨want, g9⟩
    refine ⟨hw, ?_⟩
    rw [Z_val] at g9
    cases form
    · refine ⟨g9.1.trans ?_, g9.2⟩
      simp only [wantOf, wholeRing]; push_cast; ring
    · exact g9

theorem sides_spec (h : StIs st dig S) (hr : RoundsIs r S.n 4 dig (shownAt B S) x) (hc : Clears rn ru st S.n x yes c₀ c₁) :
    primes.held.sides rn st r ru ⦃ o => match o with
      | .Ok sd => yes ∧ SidesIs sd dig S x (wantOf S x c₀ c₁ st.pin.form).1 (wantOf S x c₀ c₁ st.pin.form).2.1
        (wantOf S x c₀ c₁ st.pin.form).2.2
      | .Err _ => ¬ yes ⦄ := by
  unfold primes.held.sides
  simp only [fits_eq h hr, need_eq, bind_tc_ok, if_true, branch_ok]
  refine WP.spec_bind (over_ring_spec rn ru h hr hc) fun o ho => ?_
  refine WP.spec_bind (over_digest_spec rn ru h hr) fun _ ⟨a, b, e, ha, hb⟩ => ?_
  subst e
  rw [paired_eq]
  cases o with
  | Err e => simp only [bind_tc_ok, branch_err, residual_err]; exact (WP.spec_ok _).2 ho
  | Ok o =>
    simp only [bind_tc_ok, branch_ok]
    refine WP.spec_bind (ring_want_spec st.pin.form hr.claim ho.2) fun wv hw => ?_
    obtain ⟨w, v⟩ := wv
    have hd : ∃ n ≤ 4, ∃ q, Pt IsG r.digit.val n q ∧ (dig → n = 4 ∧ q = x.yg) := by
      cases dig
      · exact ⟨0, by omega, 0, (hr.plain (by simp)).2.2 ▸ Pt.nil, by simp⟩
      · exact ⟨4, le_rfl, _, (hr.digest rfl).2.2.1, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨n, hn, q, hq, hq'⟩ := hd
    refine WP.spec_bind (fp_eq_table_spec r.digit.deref (by simpa using hq) (by omega)) fun t ht => ?_
    refine (WP.spec_ok _).2 ⟨ho.1, hw.1, hw.2, fun d => ?_, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := hq' d
    exact ht

/-- The sides of the whole form never refuse. -/
theorem sides_whole_spec {R : Type} (rn : run.Runner R) (st : statement.held.Statement) (r : primes.Rounds) (run : R)
    (hst : StIs st dig S) (hf : st.pin.form = .Whole) (hw : st.w1.length = 0) (hr : RoundsIs r S.n 4 dig (shownAt B S) x) :
    primes.held.sides rn st r run ⦃ o => ∃ sd, o = .Ok sd ∧
      SidesIs sd dig S x 12 (S.weight A x.rho x.xs x.xu) (wholeRing S x (S.weight A x.rho x.xs x.xu)) ⦄ := by
  refine WP.spec_mono (sides_spec rn run (yes := True) (c₀ := 0) (c₁ := 0) hst hr fun slots xu _ hx =>
    WP.spec_mono (clear_none_spec rn st slots xu run hw hx) ?_) fun o ho => ?_
  · rintro _ ⟨c, rfl, hc⟩
    exact ⟨trivial, hc⟩
  · cases o with
    | Err e => exact absurd trivial ho
    | Ok sd => rw [hf] at ho; exact ⟨sd, rfl, ho.2⟩

/-- The test on the rows passes exactly if both sums are right. -/
theorem require_spec {sd : primes.held.Sides} {c : ℕ} {w : ℕ → Fq} {ring u : Fq} {v : Fp} (h : SidesIs sd dig S x c w ring)
    {a : fq.F} {b : fp.Fp} (ha : IsF a u) (hb : IsG b (if dig then v else 0)) : sd.require a b ⦃ o => match o with
    | .Ok _ => u = ring ∧ (dig → sideG B S x * v = x.claim')
    | .Err _ => ¬ (u = ring ∧ (dig → sideG B S x * v = x.claim')) ⦄ := by
  unfold primes.held.Sides.require
  obtain ⟨-, h1, -, h2, h3⟩ := h
  refine WP.spec_bind (fq_eq_spec ha h1) fun t ht => ?_
  rw [need_eq, bind_tc_ok]
  cases t
  · simp only [Bool.false_eq_true, if_false, branch_err, bind_tc_ok, residual_err]
    exact (WP.spec_ok _).2 fun c => by simp [c.1] at ht
  · simp only [if_true, branch_ok, bind_tc_ok]
    step with fp_mul_spec h2 hb as ⟨f, hf⟩
    refine WP.spec_bind (fp_eq_spec hf h3) fun t' ht' => ?_
    rw [need_eq]
    have hu : u = ring := ht.1 rfl
    refine (WP.spec_ok _).2 ?_
    cases t'
    · exact fun c => Bool.false_ne_true (ht'.2 (by cases dig; exact mul_zero _; exact c.2 rfl))
    · exact ⟨hu, fun d => by subst d; exact ht'.1 rfl⟩

end Refine.Flat203.Code
