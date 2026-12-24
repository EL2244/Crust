import Refine.MoulinHelped.Proof.Batch.Timing
import Refine.MoulinHelped.Proof.CompareMath
import Refine.MoulinHelped.Proof.Evals
import Refine.MoulinHelped.Proof.Key.Making
import Refine.MoulinHelped.Proof.Points
open Refine.Moulin Moulin
/-! # Numbers on shared bits, and their comparisons with public constants -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp}

/-- The number with these bits, where the weights repeat with the period. -/
theorem number_spec (bits : Slice U64) (p : Usize) {n : ℕ} {f : ℕ → Fp} (h : Fps bits.val n f) (hp : 0 < p.val) (hp' : p.val ≤ 62) :
    coins.number bits p ⦃ r => Fp1 r (∑ j ∈ range n, (2 : Fp) ^ (j % p.val) * f j) ⦄ := by
  unfold coins.number coins.number_loop
  have hl : (Slice.len bits).val = n := by simp [h.1]
  refine span_loop _ (fun i r => Fp1 r (∑ j ∈ range i, (2 : Fp) ^ (j % p.val) * f j)) _ _ _ _ (by simp) (by simpa using zero_fp)
    (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · unfold coins.number_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (fps_slice h i (hl ▸ hi)) fun x hx => ?_
    step as ⟨m, hm⟩
    have lt : m.val < 62 := by rw [hm]; have := Nat.mod_lt i.val hp; omega
    step as ⟨w, hw⟩
    have hw' : w.val = 2 ^ m.val := by
      have b : (2 : ℤ) ^ m.val < 2 ^ 62 := pow_lt_pow_right₀ (by norm_num) lt
      have b0 : (0 : ℤ) < 2 ^ m.val := by positivity
      rw [hw, Int.shiftLeft_eq, one_mul]
      exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
    refine spec_bind (from_p w hw') fun y hy => spec_bind (mul_spec _ _ _ _ hx hy) fun z hz => spec_bind (add_spec _ _ _ _ I hz) fun u hu => ?_
    refine (spec_ok _).2 ⟨u, rfl, fp1_congr hu ?_⟩
    rw [sum_range_succ, hm]; push_cast; ring
  · unfold coins.number_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hl ▸ I⟩

/-- The first place from x to y that holds 1, or y. -/
theorem first_one_spec (bits : Slice U64) (x y : Usize) {n : ℕ} {f : ℕ → Fp} (h : Fps bits.val n f) (hxy : x.val ≤ y.val) (hy : y.val ≤ n) :
    coins.first_one bits x y ⦃ r => x.val ≤ r.val ∧ r.val ≤ y.val ∧ (∀ i, x.val ≤ i → i < r.val → f i ≠ 1) ∧ (r.val < y.val → f r.val = 1) ⦄ := by
  unfold coins.first_one coins.first_one_loop
  step as ⟨d, hd⟩
  refine span_loop _ (fun i (r : Usize) => y.val - i ≤ r.val ∧ r.val ≤ y.val ∧ (∀ j, y.val - i ≤ j → j < r.val → f j ≠ 1) ∧ (r.val < y.val → f r.val = 1))
    _ _ _ _ (by simp) ⟨by simp, le_rfl, fun j a b => by simp at a; omega, fun a => by omega⟩ (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · unfold coins.first_one_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    refine spec_bind (fps_slice h v (by omega)) fun z hz => spec_bind (eq_p _ _ hz one_fp) fun b hb => ?_
    split
    · step as ⟨u', hu'⟩; step as ⟨v', hv'⟩
      have e' : v'.val = v.val := by omega
      exact ⟨v', rfl, by omega, by omega, fun j a b => by omega, fun _ => e' ▸ hb.1 ‹_›⟩
    · refine (spec_ok _).2 ⟨s, rfl, by omega, I.2.1, fun j a b => ?_, I.2.2.2⟩
      by_cases c : j = v.val
      · subst c; exact fun q => ‹¬ _› (hb.2 q)
      · exact I.2.2.1 j (by omega) b
  · unfold coins.first_one_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by omega, I.2.1, fun j a b => I.2.2.1 j (by omega) b, I.2.2.2⟩

/-- Whether each opened value is 0 or 1. -/
theorem are_bits_spec (v : Slice U64) {n : ℕ} {f : ℕ → Fp} (h : Fps v.val n f) :
    coins.are_bits v ⦃ r => r = true ↔ ∀ i < n, f i = 0 ∨ f i = 1 ⦄ := by
  unfold coins.are_bits coins.are_bits_loop
  have hl : (Slice.len v).val = n := by simp [h.1]
  refine span_loop _ (fun i (r : Bool) => r = true ↔ ∀ j < i, f j = 0 ∨ f j = 1) _ _ _ _ (by simp) (by simp)
    (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · unfold coins.are_bits_loop.body
    simp only [e, bind_tc_ok]
    split
    · have old := I.1 ‹_›
      refine spec_bind (fps_slice h i (hl ▸ hi)) fun x hx => spec_bind (eq_p _ _ hx zero_fp) fun b hb => ?_
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [Nat.forall_lt_succ_right]; exact ⟨fun _ => ⟨old, .inl (hb.1 ‹_›)⟩, fun _ => rfl⟩⟩
      · refine spec_bind (fps_slice h i (hl ▸ hi)) fun y hy => spec_bind (eq_p _ _ hy one_fp) fun c hc => ?_
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have : f i.val ≠ 0 := fun q => ‹¬ _› (hb.2 q)
        rw [hc, Nat.forall_lt_succ_right]
        exact ⟨fun q => ⟨old, .inr q⟩, fun q => q.2.resolve_left this⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun q => ‹¬ _› (I.2 fun j hj => q j (by omega))⟩
  · unfold coins.are_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hl ▸ I⟩

theorem on_digit_spec (f : Array I64 4#usize) (g : ℕ → ℤ) (hf : ∀ i < 4, f.val[i]!.val = g i) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (x y z : U64) {u v w : Fp} (hx : Fp1 x u) (hy : Fp1 y v) (hz : Fp1 z w) : coins.on_digit f x y z ⦃ r =>
      Fp1 r ((g 0 : Fp) + (g 1 - g 0) * u + (g 2 - g 0) * v + (g 0 - g 1 - g 2 + g 3) * w) ⦄ := by
  have ix (i : Usize) (hi : i.val < 4) : Array.index_usize f i ⦃ r => r.val = g i.val ⦄ := by
    step as ⟨r, e⟩
    rw [e, ← hf _ hi, getElem!_pos]
  have hb : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := fun i => by have := hg i; omega
  have g0 := hb 0; have g1 := hb 1; have g2 := hb 2; have g3 := hb 3
  unfold coins.on_digit
  refine spec_bind (ix 1#usize (by simp)) fun a1 (e1 : _ = g 1) => spec_bind (ix 0#usize (by simp)) fun a0 (e0 : _ = g 0) => ?_
  step as ⟨d1, f1⟩
  refine spec_bind (from_p d1 (k := g 1 - g 0) (by scalar_tac)) fun p hp => ?_
  refine spec_bind (ix 2#usize (by simp)) fun a2 (e2 : _ = g 2) => spec_bind (ix 0#usize (by simp)) fun a0' (e0' : _ = g 0) => ?_
  step as ⟨d2, f2⟩
  refine spec_bind (from_p d2 (k := g 2 - g 0) (by scalar_tac)) fun q hq => ?_
  refine spec_bind (ix 0#usize (by simp)) fun b0 (k0 : _ = g 0) => spec_bind (ix 1#usize (by simp)) fun b1 (k1 : _ = g 1) => ?_
  step as ⟨c1, m1⟩
  refine spec_bind (ix 2#usize (by simp)) fun b2 (k2 : _ = g 2) => ?_
  step as ⟨c2, m2⟩
  refine spec_bind (ix 3#usize (by simp)) fun b3 (k3 : _ = g 3) => ?_
  step as ⟨c3, m3⟩
  refine spec_bind (from_p c3 (k := g 0 - g 1 - g 2 + g 3) (by scalar_tac)) fun r hr => ?_
  refine spec_bind (ix 0#usize (by simp)) fun t0 (n0 : _ = g 0) => spec_bind (from_p t0 n0) fun s hs => spec_bind (mul_spec _ _ _ _ hp hx) fun s1 h1 =>
    spec_bind (add_spec _ _ _ _ hs h1) fun s2 h2 => spec_bind (mul_spec _ _ _ _ hq hy) fun s3 h3 =>
    spec_bind (add_spec _ _ _ _ h2 h3) fun s4 h4 => spec_bind (mul_spec _ _ _ _ hr hz) fun s5 h5 =>
    spec_mono (add_spec _ _ _ _ h4 h5) fun s6 h6 => fp1_congr h6 (by push_cast; ring)

/-- Segment j of comparison i. -/
def segAt (L : List (List (S × S))) (i j : ℕ) : S × S := (L.getD i []).getD j 0
/-- The comparisons c hold the segments L, on the points that a reads. Each has 23 places. -/
structure ComparesIs (a : S → Fp) (c : coins.Comparisons) (L : List (List (S × S))) : Prop where
  lengths : nats c.lengths.val = L.map List.length
  less : c.less.val.length = 23 * L.length
  equal : c.equal.val.length = 23 * L.length
  short : ∀ l ∈ L, l.length ≤ 23
  seg : ∀ i < L.length, ∀ j < (L.getD i []).length, Fp1 c.less.val[23 * i + j]! (a (segAt L i j).1) ∧
    Fp1 c.equal.val[23 * i + j]! (a (segAt L i j).2)
theorem compares_default : coins.Comparisons.Insts.CoreDefaultDefault.default ⦃ c => ComparesIs a c [] ⦄ := by
  have e : coins.Comparisons.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := by
    simp [coins.Comparisons.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  rw [e]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, by simp, by simp⟩
theorem digits_mul (i : Usize) (h : 23 * i.val ≤ Usize.max) : (coins.DIGITS * i : Result Usize) ⦃ r => r.val = 23 * i.val ⦄ := by
  have dg : coins.DIGITS.val = 23 := by unfold coins.DIGITS; rfl
  step as ⟨r, e⟩
  rw [e, dg]
/-- The comparison of the number x with k joins the list. -/
theorem push_spec (E : Evals a) {c L} (h : ComparesIs a c L) (bits pairs : Slice U64) (k : U64) (x : MoulinHelped.Num S) (h0 : 0 < x.g) (hg : x.g ≤ 23)
    (hb : Fps bits.val (2 * x.g) fun i => a (x.bits i)) (hp : Fps pairs.val x.g fun i => a (x.pairs i)) (room : L.length < 2 ^ 20) :
    coins.Comparisons.push c bits pairs k ⦃ c' => ComparesIs a c' (L ++ [x.segments k.val]) ⦄ := by
  have big := Rust.usize_big
  have dg : coins.DIGITS.val = 23 := by unfold coins.DIGITS; rfl
  have pl := hp.1
  unfold coins.Comparisons.push coins.Comparisons.push_loop
  let sg (m : ℕ) := (x.segments k.val).getD (min m (x.g - 1)) 0
  refine spec_bind (span_loop _ (fun n (s : coins.Comparisons) => s.lengths = c.lengths ∧ ∃ u v : List U64,
      s.less.val = c.less.val ++ u ∧
      s.equal.val = c.equal.val ++ v ∧
      Fps u n (fun m => a (sg m).1) ∧ Fps v n fun m => a (sg m).2)
    (fun s => s.lengths = c.lengths ∧ ∃ u v : List U64,
      s.less.val = c.less.val ++ u ∧
      s.equal.val = c.equal.val ++ v ∧
      Fps u 23 (fun m => a (sg m).1) ∧ Fps v 23 fun m => a (sg m).2) _ _ _ (by simp)
    ⟨rfl, [], [], by simp, by simp, Fps.nil _, Fps.nil _⟩ (fun n it it' s _ hn e ⟨I0, u, v, eu, ev, hu, hv⟩ => ?_) fun it it' s e I => ?_) ?_
  · unfold coins.Comparisons.push_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i3, h3⟩
    have em : core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i3 ⦃ r => r.val = min n.val i3.val ⦄ := by step*
    refine spec_bind em fun i4 h4 => ?_
    have p1 : i1.val = x.g - 1 := by scalar_tac
    have p3 : i3.val = x.g - 1 := by scalar_tac
    step as ⟨i, hi⟩
    have pi : i.val = x.g - 1 - min n.val (x.g - 1) := by omega
    step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨d, hd⟩
    have e8 : i8.val = k.val / 4 ^ i.val % 4 := by
      rw [h8, UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h7, Nat.shiftRight_eq_div_pow, h6, pow_mul]; rfl
    have l8 : i8.val < 4 := by omega
    have ed : d.val = (k.val / 4 ^ i.val % 4 : ℕ) := by
      rw [← e8, hd]
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 i8 (by scalar_tac)
    step as ⟨i9, h9⟩
    refine spec_bind (fps_slice hb i9 (by omega)) fun low hlow => ?_
    step as ⟨i10, h10⟩; step as ⟨i11, h11⟩
    refine spec_bind (fps_slice hb i11 (by omega)) fun high hhigh => ?_
    rw [h9] at hlow; rw [h11, h10] at hhigh
    simp only [Std.lift, bind_tc_ok]
    have cb : ∀ p : Bool, (IScalar.cast_fromBool .I64 p).val = if p then 1 else 0 := fun p => by cases p <;> rfl
    have sgn := segments_getD x k.val (j := min n.val (x.g - 1)) (by omega)
    simp only [← pi] at sgn
    generalize k.val / 4 ^ i.val % 4 = D at ed sgn e8
    have lu : s.less.val.length < Usize.max := by rw [eu, List.length_append, h.less, hu.1]; omega
    have lv : s.equal.val.length < Usize.max := by rw [ev, List.length_append, h.equal, hv.1]; omega
    refine spec_bind (fps_slice hp i (by omega)) fun f hf =>
      spec_bind (on_digit_spec _ (fun e => if e < D then 1 else 0) (fun e he => ?_) (fun e => by split_ifs <;> simp) _ _ _ hlow hhigh hf) fun f1 hf1 =>
      spec_bind (secret_push _ _ _ lu) fun s1 hs1 => spec_bind (fps_slice hp i (by omega)) fun f2 hf2 =>
      spec_bind (on_digit_spec _ (fun e => if e = D then 1 else 0) (fun e he => ?_) (fun e => by split_ifs <;> simp) _ _ _ hlow hhigh hf2) fun f3 hf3 =>
      spec_bind (secret_push _ _ _ lv) fun s2 hs2 => (spec_ok _).2 ⟨_, rfl, I0, u ++ [f1], v ++ [f3], ?_, ?_, hu.push (fp1_congr hf1 ?_), hv.push (fp1_congr hf3 ?_)⟩
    · interval_cases e <;> simp [Array.make, cb, ed] <;> omega
    · interval_cases e <;> simp [Array.make, cb, IScalar.eq_equiv, ed] <;> omega
    · rw [← List.append_assoc, ← eu]; exact hs1
    · rw [← List.append_assoc, ← ev]; exact hs2
    · simp only [sg, sgn, E.onDigit]; push_cast; rfl
    · simp only [sg, sgn, E.onDigit]; push_cast; rfl
  · unfold coins.Comparisons.push_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, dg ▸ I⟩
  · rintro s ⟨I0, u, v, eu, ev, hu, hv⟩
    have ll : c.lengths.val.length = L.length := by simpa [nats] using congrArg List.length h.lengths
    step as ⟨w, hw⟩
    have sl := segments_length x k.val
    refine ⟨?_, ?_, ?_, ?_, fun i hi j hj => ?_⟩
    · rw [hw, I0]; simp [nats, sl, pl] ; exact h.lengths
    · rw [eu]; simp [h.less, hu.1, mul_add]
    · rw [ev]; simp [h.equal, hv.1, mul_add]
    · intro l hl; rcases List.mem_append.1 hl with q | q
      exacts [h.short l q, by rw [List.mem_singleton.1 q, sl]; exact hg]
    · rw [eu, ev]
      by_cases q : i < L.length
      · have e : (L ++ [x.segments k.val]).getD i [] = L.getD i [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left q]
        rw [e] at hj
        have b := h.short _ (List.getD_eq_getElem L [] q ▸ List.getElem_mem q)
        rw [segAt, e, List.getElem!_append_left _ _ _ (by rw [h.less]; omega), List.getElem!_append_left _ _ _ (by rw [h.equal]; omega)]
        exact h.seg i q j hj
      · obtain rfl : i = L.length := by simp at hi; omega
        have e : (L ++ [x.segments k.val]).getD L.length [] = x.segments k.val := by simp [List.getD_eq_getElem?_getD]
        rw [e, sl] at hj
        rw [segAt, e, List.getElem!_append_right _ _ _ (by rw [h.less]; omega), List.getElem!_append_right _ _ _ (by rw [h.equal]; omega),
          h.less, h.equal, Nat.add_sub_cancel_left]
        have := hu.2 j (by omega); have := hv.2 j (by omega)
        simp only [sg, show min j (x.g - 1) = j by omega] at *
        exact ⟨‹_›, ‹_›⟩
theorem less_at {c L} (h : ComparesIs a c L) (p : Usize) {i j : ℕ} (hi : i < L.length) (hj : j < (L.getD i []).length) (e : p.val = 23 * i + j) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) c.less p ⦃ r => Fp1 r (a (segAt L i j).1) ⦄ := by
  have b := h.short _ (List.getD_eq_getElem L [] hi ▸ List.getElem_mem hi)
  have l1 := h.less
  refine spec_mono (vec_get c.less p (by omega)) fun r q => ?_
  rw [q, e]; exact (h.seg i hi j hj).1
theorem equal_at {c L} (h : ComparesIs a c L) (p : Usize) {i j : ℕ} (hi : i < L.length) (hj : j < (L.getD i []).length) (e : p.val = 23 * i + j) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) c.equal p ⦃ r => Fp1 r (a (segAt L i j).2) ⦄ := by
  have b := h.short _ (List.getD_eq_getElem L [] hi ▸ List.getElem_mem hi)
  have l1 := h.equal
  refine spec_mono (vec_get c.equal p (by omega)) fun r q => ?_
  rw [q, e]; exact (h.seg i hi j hj).2
theorem length_at {c L} (h : ComparesIs a c L) (i : Usize) (hi : i.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) c.lengths i ⦃ r => r.val = (L.getD i.val []).length ⦄ := by
  have ll : c.lengths.val.length = L.length := by simpa [nats] using congrArg List.length h.lengths
  refine spec_mono (vec_get c.lengths i (by omega)) fun r q => ?_
  have := congrArg (·.getD i.val 0) h.lengths
  rw [q, getElem!_pos _ _ (by omega), List.getD_eq_getElem _ _ hi]
  simpa [nats, List.getD_eq_getElem?_getD, hi, ll] using this
/-- The two bits of segment j of comparison i. -/
theorem segment_spec {c L} (h : ComparesIs a c L) (i j : Usize) (hi : i.val < L.length) (hj : j.val < (L.getD i.val []).length) :
    coins.Comparisons.segment c i j ⦃ r => Fps r.val 2 fun e => if e = 0 then a (segAt L i.val j.val).1 else a (segAt L i.val j.val).2 ⦄ := by
  have dg : coins.DIGITS.val = 23 := by unfold coins.DIGITS; rfl
  have b := h.short _ (List.getD_eq_getElem L [] hi ▸ List.getElem_mem hi)
  have l1 := h.less; have l2 := h.equal
  have := c.less.property
  unfold coins.Comparisons.segment
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (digits_mul i (by omega)) fun u hu => ?_
  step as ⟨u1, hu1⟩
  refine spec_bind (less_at h u1 hi hj (by omega)) fun f hf => ?_
  refine spec_bind (digits_mul i (by omega)) fun v hv => ?_
  step as ⟨v1, hv1⟩
  refine spec_bind (equal_at h v1 hi hj (by omega)) fun f1 hf1 => (spec_ok _).2 ⟨rfl, fun e he => ?_⟩
  interval_cases e
  exacts [hf, hf1]
/-- The products of one step of all comparisons. -/
theorem open_spec {W cap} (T : Timing a W cap) {c L} (h : ComparesIs a c L) {w l} (hw : W w l) (room : l.length + (L.flatMap roundClaims).length ≤ cap) :
    coins.Comparisons.open c w ⦃ w' => W w' (l ++ L.flatMap roundClaims) ⦄ := by
  have dg : coins.DIGITS.val = 23 := by unfold coins.DIGITS; rfl
  have ll : (alloc.vec.Vec.len c.lengths).val = L.length := by simpa [nats] using congrArg List.length h.lengths
  have l1 := h.less
  have := c.less.property
  rw [tests_length] at room
  unfold coins.Comparisons.open coins.Comparisons.open_loop0
  refine span_loop _ (fun i w' => W w' (l ++ (L.take i).flatMap roundClaims)) _ _ _ _ (by simp) (by simpa using hw)
    (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · rw [ll] at hi
    have b := h.short _ (List.getD_eq_getElem L [] hi ▸ List.getElem_mem hi)
    have us := usedBy_succ L hi; have ul := usedBy_le L (i.val + 1)
    unfold coins.Comparisons.open_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (length_at h i hi) fun n hn => ?_
    step as ⟨m, hm⟩
    unfold coins.Comparisons.open_loop0_loop0
    refine spec_bind (span_loop _ (fun j w' => W w' ((l ++ (L.take i.val).flatMap roundClaims) ++ (List.range j).flatMap (pairClaims (L.getD i.val []))))
      (fun w' => W w' (l ++ (L.take (i.val + 1)).flatMap roundClaims)) _ _ _ (by simp) (by simpa using I)
      (fun j jt jt' s _ hj e J => ?_) fun jt jt' s e J => ?_) fun w' q => (spec_ok _).2 ⟨w', rfl, q⟩
    · have pl := pairClaims_length (L.getD i.val []) j.val (by omega)
      unfold coins.Comparisons.open_loop0_loop0.body
      simp only [e, bind_tc_ok, secret_deref]
      refine spec_bind (digits_mul i (by omega)) fun u hu => ?_
      step as ⟨u1, hu1⟩; step as ⟨p, hp⟩
      refine spec_bind (equal_at h p hi (j := 2 * j.val) (by omega) (by omega)) fun f hf => ?_
      step as ⟨p1, hp1⟩
      refine spec_bind (less_at h p1 hi (j := 2 * j.val + 1) (by omega) (by omega)) fun f1 hf1 =>
        spec_bind (T.times s _ f f1 _ _ J (by rw [List.length_append, List.length_append, taken_length, pl]; omega) hf hf1) fun w1 hw1 => ?_
      step as ⟨u3, hu3⟩; step as ⟨u4, hu4⟩
      refine spec_bind (length_at h i hi) fun n' hn' => ?_
      split
      · have ne : 2 * j.val + 2 ≠ (L.getD i.val []).length := by scalar_tac
        refine spec_bind (equal_at h p hi (j := 2 * j.val) (by omega) (by omega)) fun f2 hf2 => ?_
        step as ⟨p2, hp2⟩
        refine spec_bind (equal_at h p2 hi (j := 2 * j.val + 1) (by omega) (by omega)) fun f3 hf3 =>
          spec_bind (T.times w1 _ f2 f3 _ _ hw1 (by simp only [List.length_append, taken_length, pl, List.length_singleton]; omega) hf2 hf3)
          fun w2 hw2 => (spec_ok _).2 ⟨w2, rfl, ?_⟩
        simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, pairClaims, if_neg ne, List.append_assoc,
          List.cons_append, List.nil_append, List.append_nil, segAt] using hw2
      · have eq : 2 * j.val + 2 = (L.getD i.val []).length := by scalar_tac
        refine (spec_ok _).2 ⟨w1, rfl, ?_⟩
        simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, pairClaims, if_pos eq, List.append_assoc,
          List.cons_append, List.nil_append, List.append_nil, segAt] using hw1
    · unfold coins.Comparisons.open_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨s, rfl, ?_⟩
      rw [flatMap_take_succ _ L [] hi, roundClaims_eq (L.getD i.val []), ← List.append_assoc, ← hn, ← hm]; exact J
  · unfold coins.Comparisons.open_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa [ll] using I⟩
/-- The pairs of segments of one comparison l, which lies at place p. -/
theorem join_one (E : Evals a) (l : List (S × S)) (s s1 : alloc.vec.Vec U64) (products : Slice U64) (r : List S) {n : ℕ} (m p d next : Usize)
    (hp : Fps products.val n fun i => a (r.getD i 0)) (hm : m.val = l.length) (hd : d.val = m.val / 2)
    (h1 : p.val + m.val ≤ s.val.length) (h2 : p.val + m.val ≤ s1.val.length) (hn : next.val + (m.val - 1) ≤ n)
    (old : ∀ j < m.val, Fp1 s.val[p.val + j]! (a (l.getD j 0).1) ∧ Fp1 s1.val[p.val + j]! (a (l.getD j 0).2)) :
    coins.Comparisons.join_loop0_loop0 ⟨0#usize, d⟩ s s1 products next m p ⦃ z => z.2.2.val = next.val + (m.val - 1) ∧
      z.1.val.length = s.val.length ∧ z.2.1.val.length = s1.val.length ∧
      (∀ x, x < p.val ∨ p.val + d.val ≤ x → z.1.val[x]! = s.val[x]! ∧ z.2.1.val[x]! = s1.val[x]!) ∧
      ∀ j < d.val, Fp1 z.1.val[p.val + j]! (a ((roundNext l ((r.drop next.val).take (l.length - 1))).getD j 0).1) ∧
        Fp1 z.2.1.val[p.val + j]! (a ((roundNext l ((r.drop next.val).take (l.length - 1))).getD j 0).2) ⦄ := by
  have := s.property; have := products.property; have pl := hp.1
  have rd : ∀ k < l.length - 1, ((r.drop next.val).take (l.length - 1)).getD k 0 = r.getD (next.val + k) 0 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  unfold coins.Comparisons.join_loop0_loop0
  refine span_loop _ (fun j (z : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => z.2.2.val = next.val + min (2 * j) (m.val - 1) ∧
      z.1.val.length = s.val.length ∧ z.2.1.val.length = s1.val.length ∧
      (∀ x, x < p.val ∨ p.val + j ≤ x → z.1.val[x]! = s.val[x]! ∧ z.2.1.val[x]! = s1.val[x]!) ∧
      ∀ k < j, Fp1 z.1.val[p.val + k]! (a ((roundNext l ((r.drop next.val).take (l.length - 1))).getD k 0).1) ∧
        Fp1 z.2.1.val[p.val + k]! (a ((roundNext l ((r.drop next.val).take (l.length - 1))).getD k 0).2)) _ _ _ _ (by simp)
    ⟨by simp, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, by simp⟩ (fun j it it' ⟨t, t1, nx⟩ _ hj e ⟨q0, q1, q2, q3, q4⟩ => ?_)
    fun it it' ⟨t, t1, nx⟩ e ⟨q0, q⟩ => ?_
  · dsimp only at q0 q1 q2 q3 q4
    unfold coins.Comparisons.join_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨x, y⟩; step as ⟨x1, y1⟩; step as ⟨x2, y2⟩; step as ⟨x3, y3⟩
    refine spec_bind (vec_get t x3 (by omega)) fun f hf => spec_bind (fps_slice hp nx (by omega)) fun f1 hf1 => ?_
    have ff : Fp1 f (a (l.getD (2 * j.val) 0).1) := by
      rw [hf, (q3 _ (by omega)).1, y3, y2]; exact (old _ (by omega)).1
    refine spec_bind (add_spec _ _ _ _ ff hf1) fun f2 hf2 => ?_
    step as ⟨x4, y4⟩
    refine spec_bind (vec_put t x4 (by omega)) fun ⟨_, bk⟩ hb => ?_
    dsimp only at hb ⊢
    have nxe : nx.val = next.val + 2 * j.val := by omega
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 × Bool × U64 => z.1 = bk f2 ∧ (z.2.1 = true ↔ 2 * j.val + 2 = m.val) ∧
      Fp1 z.2.2 (a (if 2 * j.val + 2 = l.length then 0 else r.getD (next.val + (2 * j.val + 1)) 0))) ?_ fun ⟨s2, last, f3⟩ ⟨w1, w2, w3⟩ => ?_
    · split
      · have k : 2 * j.val + 2 = m.val := by scalar_tac
        exact (spec_ok _).2 ⟨rfl, by simp [k], by rw [if_pos (hm ▸ k), E.zero]; exact zero_fp⟩
      · have k : 2 * j.val + 2 ≠ m.val := by scalar_tac
        have : nx.val + 1 ≤ Usize.max := by omega
        step as ⟨x5, y5⟩
        refine spec_bind (fps_slice hp x5 (by omega)) fun f4 hf4 => (spec_ok _).2 ⟨rfl, by simp [k], ?_⟩
        rw [if_neg (hm ▸ k), ← Nat.add_assoc, ← nxe, ← y5]; exact hf4
    dsimp only at w1 w2 w3 ⊢
    simp only [Std.uncurry_apply_pair]
    step as ⟨x5, y5⟩
    refine spec_bind (vec_put t1 x5 (by omega)) fun ⟨_, bk1⟩ hb1 => ?_
    dsimp only at hb1 ⊢
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 × Usize => z.1 = bk1 f3 ∧ z.2.val = if last then 1 else 2) ?_ fun ⟨s3, k⟩ ⟨w4, w5⟩ => ?_
    · split <;> exact (spec_ok _).2 ⟨rfl, by simp [*]⟩
    dsimp only at w4 w5 ⊢
    have kk : nx.val + k.val = next.val + min (2 * (j.val + 1)) (m.val - 1) := by
      cases last
      · have : 2 * j.val + 2 ≠ m.val := fun u => by simpa using w2.2 u
        simp at w5; omega
      · have := w2.1 rfl
        simp at w5; omega
    step as ⟨nx1, z1⟩
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [w1, w4, hb, hb1]
    refine ⟨by simp [q1], by simp [q2], fun x hx => ?_, fun k hk => ?_⟩
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_ne _ _ _ _ (by omega)]; exact q3 x (by omega)
    · by_cases u : k < j.val
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_ne _ _ _ _ (by omega)]; exact q4 k u
      · obtain rfl : k = j.val := by omega
        rw [List.set_getElem!_eq _ _ _ _ (by omega), List.set_getElem!_eq _ _ _ _ (by omega), roundNext_getD _ _ _ (by omega), if_pos (by omega)]
        refine ⟨fp1_congr hf2 (by rw [E.add, rd _ (by omega), nxe]), fp1_congr w3 ?_⟩
        split_ifs
        exacts [rfl, by dsimp only; rw [rd _ (by omega)]]
  · unfold coins.Comparisons.join_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at q0 ⊢; omega, q⟩
/-- The step on the products r, of which it takes the first. -/
theorem compares_join_spec (E : Evals a) {c L} (h : ComparesIs a c L) (products : Slice U64) (r : List S) {n : ℕ}
    (hp : Fps products.val n fun i => a (r.getD i 0)) (hn : (L.map fun l => l.length - 1).sum ≤ n) :
    coins.Comparisons.join c products ⦃ z => z.1.val = (L.map fun l => l.length - 1).sum ∧ ComparesIs a z.2 (joinAll L r) ⦄ := by
  have ll : (alloc.vec.Vec.len c.lengths).val = L.length := by simpa [nats] using congrArg List.length h.lengths
  have l1 := h.less
  have := c.less.property
  have := products.property
  have pl := hp.1
  unfold coins.Comparisons.join coins.Comparisons.join_loop0
  refine spec_bind (span_loop _ (fun i (z : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec Usize × Usize) =>
      z.2.2.2.val = usedBy L i ∧ ComparesIs a ⟨z.1, z.2.1, z.2.2.1⟩ ((joinAll L r).take i ++ L.drop i))
    (fun z => z.2.2.2.val = usedBy L L.length ∧ ComparesIs a ⟨z.1, z.2.1, z.2.2.1⟩ (joinAll L r)) _ _ _ (by simp)
    ⟨by simp [usedBy], by simpa using h⟩ (fun i it it' ⟨s, s1, v, next⟩ _ hi e ⟨I0, I⟩ => ?_) fun it it' ⟨s, s1, v, next⟩ e I => ?_) ?_
  · rw [ll] at hi
    dsimp only at I0 I
    have jl := joinAll_length L r
    have M : ((joinAll L r).take i.val ++ L.drop i.val).length = L.length := by simp [jl]; omega
    have Mi : ((joinAll L r).take i.val ++ L.drop i.val).getD i.val [] = L.getD i.val [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, jl, hi.le]
    have us := usedBy_succ L hi; have ul := usedBy_le L (i.val + 1)
    have b := h.short _ (List.getD_eq_getElem L [] hi ▸ List.getElem_mem hi)
    unfold coins.Comparisons.join_loop0.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (length_at I i (M ▸ hi)) fun m hm => spec_bind (digits_mul i (by omega)) fun p hp' => ?_
    rw [Mi] at hm
    step as ⟨d, hd⟩
    have s0 : s.val.length = 23 * L.length := M ▸ I.less
    have s10 : s1.val.length = 23 * L.length := M ▸ I.equal
    have old : ∀ j < m.val, Fp1 s.val[p.val + j]! (a ((L.getD i.val []).getD j 0).1) ∧ Fp1 s1.val[p.val + j]! (a ((L.getD i.val []).getD j 0).2) :=
      fun j hj => by have := I.seg i.val (M ▸ hi) j (by rw [Mi]; omega); rwa [segAt, Mi, ← hp'] at this
    refine spec_bind (join_one E (L.getD i.val []) s s1 products r m p d next hp hm hd (by omega) (by omega) (by omega) old)
      fun ⟨t, t1, next1⟩ ⟨q0, q1, q2, q3, q4⟩ => ?_
    dsimp only at q0 q1 q2 q3 q4 ⊢
    step as ⟨o, ho⟩
    let new := roundNext (L.getD i.val []) ((r.drop next.val).take ((L.getD i.val []).length - 1))
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 × alloc.vec.Vec U64 => z.1.val.length = s.val.length ∧ z.2.val.length = s1.val.length ∧
      (∀ x, x < p.val ∨ p.val + m.val ≤ x → z.1.val[x]! = s.val[x]! ∧ z.2.val[x]! = s1.val[x]!) ∧
      ∀ j < m.val - m.val / 2, Fp1 z.1.val[p.val + j]! (a (new.getD j 0).1) ∧ Fp1 z.2.val[p.val + j]! (a (new.getD j 0).2)) ?_
      fun ⟨u, u1⟩ ⟨w1, w2, w3, w4⟩ => ?_
    · split
      · have odd : m.val % 2 = 1 := by scalar_tac
        step as ⟨x2, y2⟩; step as ⟨x3, y3⟩
        refine spec_bind (vec_get t x3 (by omega)) fun f hf => ?_
        step as ⟨x4, y4⟩; step as ⟨x5, y5⟩
        refine spec_bind (vec_get t1 x5 (by omega)) fun f1 hf1 => ?_
        step as ⟨x6, y6⟩; step as ⟨x7, y7⟩
        refine spec_bind (vec_put t x7 (by omega)) fun ⟨_, bk⟩ hb => ?_
        step as ⟨x8, y8⟩; step as ⟨x9, y9⟩
        refine spec_bind (vec_put t1 x9 (by omega)) fun ⟨_, bk1⟩ hb1 => (spec_ok _).2 ?_
        dsimp only at hb hb1 ⊢
        rw [hb, hb1]
        refine ⟨by simp [q1], by simp [q2], fun x hx => ?_, fun j hj => ?_⟩
        · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_ne _ _ _ _ (by omega)]; exact q3 x (by omega)
        · by_cases k : j < m.val / 2
          · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_ne _ _ _ _ (by omega)]; exact q4 j (by omega)
          · rw [List.set_getElem!_eq _ _ _ _ (by omega), List.set_getElem!_eq _ _ _ _ (by omega), hf, hf1,
              (q3 _ (by omega)).1, (q3 _ (by omega)).2, roundNext_getD _ _ _ (by omega), if_neg (by omega),
              show x3.val = p.val + (m.val - 1) by omega, show x5.val = p.val + (m.val - 1) by omega, ← hm]
            exact old _ (by omega)
      · have even : m.val % 2 = 0 := by scalar_tac
        exact (spec_ok _).2 ⟨q1, q2, fun x hx => q3 x (by omega), fun j hj => q4 j (by omega)⟩
    dsimp only at w1 w2 w3 w4 ⊢
    step as ⟨x2, y2⟩; step as ⟨left, hl⟩
    have vl : v.val.length = L.length := by have := congrArg List.length I.lengths; rwa [nats, List.length_map, List.length_map, M] at this
    refine spec_bind (vec_put v i (by omega)) fun ⟨_, bk⟩ hb => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
    have nw : (joinAll L r).getD i.val [] = new := by rw [joinAll_getD L r _ hi, ← I0]
    have nl : new.length = m.val - m.val / 2 := by rw [roundNext_length, hm]
    have N : (joinAll L r).take (i.val + 1) ++ L.drop (i.val + 1) = ((joinAll L r).take i.val ++ L.drop i.val).set i.val new := by
      rw [List.take_succ_eq_append_getElem (by omega), ← nw, List.getD_eq_getElem _ _ (by omega), List.set_append_right _ _ (by simp),
        List.drop_eq_getElem_cons hi, List.length_take, show i.val - min i.val (joinAll L r).length = 0 by omega, List.set_cons_zero, List.append_assoc]
      rfl
    rw [N]
    refine ⟨?_, by simp only [List.length_set, M]; omega, by simp only [List.length_set, M]; omega, fun x hx => ?_, fun x hx j hj => ?_⟩
    · dsimp only at hb ⊢
      rw [hb, List.map_set, ← I.lengths, nats, List.map_set, nl]; congr 1; omega
    · rcases List.mem_or_eq_of_mem_set hx with q | q
      exacts [I.short x q, by rw [q, nl]; omega]
    · rw [List.length_set] at hx
      by_cases k : x = i.val
      · subst k
        have g : (((joinAll L r).take i.val ++ L.drop i.val).set i.val new).getD i.val [] = new := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hx]; rfl
        rw [g] at hj
        rw [segAt, g, ← hp']; exact w4 j (by omega)
      · have g : (((joinAll L r).take i.val ++ L.drop i.val).set i.val new).getD x [] = ((joinAll L r).take i.val ++ L.drop i.val).getD x [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm k), ← List.getD_eq_getElem?_getD]
        rw [g] at hj
        have b' := I.short _ (List.getD_eq_getElem _ [] hx ▸ List.getElem_mem hx)
        rw [segAt, g, (w3 _ (by omega)).1, (w3 _ (by omega)).2]
        exact I.seg x hx j hj
  · unfold coins.Comparisons.join_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ll ▸ I.1, ?_⟩
    have := I.2
    rwa [ll, List.drop_length, List.append_nil, ← joinAll_length L r, List.take_length] at this
  · rintro ⟨s, s1, v, next⟩ ⟨I0, I⟩
    exact (spec_ok _).2 ⟨usedBy_all L ▸ I0, I⟩
end Refine.Helped
