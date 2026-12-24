import Refine.Nunatak.Proof.AdderPlanes
/-! # The dealer's work, the halves and the steps of an evaluator -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Draw Shares Evaluator)

theorem zero_of_bits (x : U64) (h : ∀ t < 64, bit x.val t = 0) : x.val = 0 := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.zero_testBit]
  by_cases c : t < 64
  · have := h t c
    rw [bit_test] at this
    by_contra e
    rw [if_pos (by simpa using e)] at this
    exact absurd this (by decide)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by norm_num) (by show 64 ≤ t; omega)))
theorem at_pair (P : Planes) (p w : ℕ) {t : ℕ} (ht : t < 64) : bitAt P p (64 * w + t) = bit (wd P p w).val t := by
  rw [bitAt_wd, show (64 * w + t) / 64 = w by omega, show (64 * w + t) % 64 = t by omega]
theorem Sliced.wd {P : Planes} {n words : ℕ} {v : ℕ → ℕ} (h : Sliced P n words v) {p w t : ℕ} (hp : p < n) (hw : w < words)
    (ht : t < 64) : bit (wd P p w).val t = bit (v (64 * w + t)) p := by
  rw [← at_pair _ _ _ ht]; exact h.2 p hp _ (by omega)

/-- A loop over planes a..b that writes g i at word w of plane i. -/
theorem col_fill {β : Type} (body : Span × Planes → Result (ControlFlow (Span × Planes) β)) (fin : Planes → β) (g : ℕ → U64)
    (a b : Usize) (w n words : ℕ) (P : Planes) (hab : a.val ≤ b.val) (hP : Shaped P n words)
    (hs : ∀ (i : Usize) it it' (Q : Planes), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → Shaped Q n words →
      body (it, Q) ⦃ r => ∃ Q', r = cont (it', Q') ∧ Shaped Q' n words ∧
        ∀ p' w', w' < words → wd Q' p' w' = if p' = i.val ∧ w' = w then g i.val else wd Q p' w' ⦄)
    (hd : ∀ it it' Q, nextOf it = ok (none, it') → body (it, Q) ⦃ r => r = done (fin Q) ⦄) :
    loop body (⟨a, b⟩, P) ⦃ r => ∃ Q, r = fin Q ∧ Shaped Q n words ∧
      ∀ p' w', w' < words → wd Q p' w' = if (a.val ≤ p' ∧ p' < b.val) ∧ w' = w then g p' else wd P p' w' ⦄ := by
  refine index_loop body (fun k Q => a.val ≤ k ∧ Shaped Q n words ∧
    ∀ p' w', w' < words → wd Q p' w' = if (a.val ≤ p' ∧ p' < k) ∧ w' = w then g p' else wd P p' w') _ a b _ hab
    ⟨le_rfl, hP, fun p' w' _ => (if_neg (by omega)).symm⟩ ?_ ?_
  · rintro i it it' Q hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' Q h0 hi e h1) ?_
    rintro _ ⟨Q', rfl, s, h⟩
    refine ⟨_, rfl, by omega, s, fun p' w' hw => ?_⟩
    rw [h p' w' hw, h2 p' w' hw]
    split_ifs with c1 c2 c2 c3 c3 <;> first | rfl | omega | rw [c1.1]
  · rintro it it' Q e ⟨_, h1, h2⟩
    exact spec_mono (hd it it' Q e) fun _ h => ⟨_, h, Q, rfl, h1, h2⟩

theorem majority_spec (x y z : U64) :
    adder.majority x y z ⦃ r => ∀ t, bit r.val t = maj (bit x.val t) (bit y.val t) (bit z.val t) ⦄ := by
  simp only [adder.majority, lift, bind_tc_ok, spec_ok]
  intro t
  rw [bit_xor, bit_and, bit_and, bit_xor, maj]; ring

theorem sum_word_spec {side : Side} {words : ℕ} {iA iB : ℕ → ℕ} {ia ib : Planes} (w : Usize) (carry a : Planes)
    (ha : Sliced ia (shape side).n words iA) (hb : Sliced ib (shape side).n words iB) (hw : w.val < words)
    (s1 : Shaped carry (shape side).n words) (s2 : Shaped a (shape side).n words) :
    adder.sum_word side ia ib w carry a ⦃ c' a' => Shaped c' (shape side).n words ∧ Shaped a' (shape side).n words ∧
      ∀ p < (shape side).n, ∀ t < 64,
        bit (wd c' p w.val).val t = carries (bit (iA (64 * w.val + t))) (bit (iB (64 * w.val + t))) p ∧
        bit (wd a' p w.val).val t = aBits (iA (64 * w.val + t)) (iB (64 * w.val + t)) p ⦄ := by
  unfold adder.sum_word adder.sum_word_loop
  step with width_shape as ⟨n, en⟩
  refine index_loop _ (fun k (z : Planes × Planes × U64) => Shaped z.1 (shape side).n words ∧
    Shaped z.2.1 (shape side).n words ∧
    (∀ t < 64, bit z.2.2.val t = carries (bit (iA (64 * w.val + t))) (bit (iB (64 * w.val + t))) k) ∧
    ∀ p < k, ∀ t < 64, bit (wd z.1 p w.val).val t = carries (bit (iA (64 * w.val + t))) (bit (iB (64 * w.val + t))) p ∧
      bit (wd z.2.1 p w.val).val t = aBits (iA (64 * w.val + t)) (iB (64 * w.val + t)) p) _ _ _ _ (by simp)
    ⟨s1, s2, fun t _ => bit_zero t, by simp⟩ ?_ ?_
  · rintro i it it' ⟨c, x, k⟩ hi e ⟨u1, u2, hk, h⟩
    dsimp only at u1 u2 hk h
    rw [en] at hi
    simp only [adder.sum_word_loop.body, e, bind_tc_ok, lift]
    step with planes_set_spec u1 i w k hi hw as ⟨c1, v1, w1⟩
    step with planes_get_spec ha.1 i w hi hw as ⟨x1, e1⟩
    step with planes_get_spec hb.1 i w hi hw as ⟨x2, e2⟩
    step with planes_set_spec u2 i w _ hi hw as ⟨a1, v2, w2⟩
    step with planes_get_spec ha.1 i w hi hw as ⟨x3, e3⟩
    step with planes_get_spec hb.1 i w hi hw as ⟨x4, e4⟩
    step with majority_spec as ⟨k1, ek⟩
    refine ⟨_, rfl, v1, v2, fun t ht => ?_, fun p hp t ht => ?_⟩
    · show bit k1.val t = _
      rw [ek, e3, e4, ha.wd hi hw ht, hb.wd hi hw ht, hk t ht]; rfl
    · show bit (wd c1 p w.val).val t = _ ∧ bit (wd a1 p w.val).val t = _
      rw [w1 _ _ hw, w2 _ _ hw]
      by_cases c : p = i.val
      · rw [if_pos ⟨c, rfl⟩, if_pos ⟨c, rfl⟩, bit_xor, bit_xor, e1, e2, ha.wd hi hw ht, hb.wd hi hw ht, hk t ht, c]
        exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg (by omega)]; exact h p (by omega) t ht
  · rintro it it' ⟨c, x, k⟩ e ⟨u1, u2, _, h⟩
    simp only [adder.sum_word_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u1, u2, en ▸ h⟩

theorem products_spec (x y z : U64) (a : ℕ → ℕ → Bit) (h : ∀ t < 64, bit x.val t = a t 0 ∧ bit y.val t = a t 1 ∧ bit z.val t = a t 2) :
    adder.products_of x y z ⦃ r => ∀ j : Fin 4, ∀ t < 64, bit (r.val[j.val]!).val t = firstProducts (a t) j ⦄ := by
  simp only [adder.products_of, lift, bind_tc_ok, spec_ok]
  intro j t ht
  obtain ⟨h0, h1, h2⟩ := h t ht
  have e3 : bit (x &&& y &&& z).val t = a t 0 * a t 1 * a t 2 := by rw [bit_and, bit_and, h0, h1, h2]
  fin_cases j
  exacts [(bit_and x y t).trans (by rw [h0, h1]; rfl), (bit_and x z t).trans (by rw [h0, h2]; rfl),
    (bit_and y z t).trans (by rw [h1, h2]; rfl), e3]

open Classical in
theorem deal_spec (side : Side) (words : ℕ) (iA iB : ℕ → ℕ) (ia ib : Planes) (d : Draw) (m : Planes) (hw : words < 2 ^ 20)
    (ha : Sliced ia (shape side).n words iA) (hb : Sliced ib (shape side).n words iB) (hd : DrawOk side words d)
    (hm : Shaped m (shape side).b words) : adder.deal side ia ib d m ⦃ x => DealtOk side words x ∧ ∀ c < 64 * words, ∀ iC,
      dealtAt x c = (run (shape side) (iA c) (iB c) iC (seedA d c) (seedB m c)).dealer ⦄ := by
  have bd := shape_bounds side
  have ew := ha.1.1
  obtain ⟨d1, d2, d3, d4, -⟩ := hd
  unfold adder.deal adder.deal_loop0
  step with width_shape as ⟨n1, e1⟩
  step with planes_zero_spec n1 ia.words (cap (by omega) (ew ▸ hw)) as ⟨carry, s1, _⟩
  step with width_shape as ⟨n2, e2⟩
  step with planes_zero_spec n2 ia.words (cap (by omega) (ew ▸ hw)) as ⟨a, s2, _⟩
  step with width_shape as ⟨n3, e3⟩
  step with planes_zero_spec n3 ia.words (cap (by omega) (ew ▸ hw)) as ⟨p, s3, z3⟩
  step with planes_zero_spec 4#usize ia.words (cap (by simp) (ew ▸ hw)) as ⟨p1, s4, z4⟩
  step with precision_shape as ⟨b, eb⟩
  step with planes_zero_spec b ia.words (cap (by omega) (ew ▸ hw)) as ⟨p2, s5, z5⟩
  rw [e1, ew] at s1; rw [e2, ew] at s2; rw [e3, ew] at s3; rw [ew] at s4; rw [eb, ew] at s5
  let I (k : ℕ) (P P1 P2 : Planes) : Prop := Shaped P (shape side).n words ∧ Shaped P1 4 words ∧
    Shaped P2 (shape side).b words ∧ ∀ w < words, ∀ t < 64,
      (∀ i, bit (wd P i w).val t = if w < k ∧ 0 < i ∧ i < (shape side).n then
        carries (bit (iA (64 * w + t))) (bit (iB (64 * w + t))) i + bit (wd d.carry i w).val t else 0) ∧
      (∀ j : Fin 4, w < k → bit (wd P1 j w).val t =
        firstProducts (aBits (iA (64 * w + t)) (iB (64 * w + t))) j + bit (wd d.product j w).val t) ∧
      ∀ i, bit (wd P2 i w).val t = if w < k ∧ 3 ≤ i ∧ i < (shape side).b then
        (bit (wd d.mask i w).val t + bit (wd m i w).val t) * aBits (iA (64 * w + t)) (iB (64 * w + t)) i +
          bit (wd d.masked i w).val t else 0
  refine spec_bind (index_loop _ (fun k (z : Draw × Planes × Planes × Planes × Planes × Planes) => z.1 = d ∧
    Shaped z.2.1 (shape side).n words ∧ Shaped z.2.2.1 (shape side).n words ∧ I k z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (fun z => I words z.1 z.2.1 z.2.2) _ _ _ (by simp) ⟨rfl, s1, s2, s3, s4, s5, fun w _ t _ =>
      ⟨fun i => by rw [wd, z3, bit_zero, if_neg (by simp)], by simp, fun i => by rw [wd, z5, bit_zero, if_neg (by simp)]⟩⟩
    ?_ ?_) ?_
  · rintro w it it' ⟨d', c, x, P, P1, P2⟩ hw' e ⟨ed, u1, u2, u3, u4, u5, h⟩
    dsimp only at ed u1 u2 u3 u4 u5 h
    rw [ew] at hw'
    rw [ed]
    simp only [adder.deal_loop0.body, e, bind_tc_ok]
    step with sum_word_spec w c x ha hb hw' u1 u2 as ⟨c1, a1, v1, v2, hs⟩
    step with width_shape as ⟨n, en⟩
    unfold adder.deal_loop0_loop0
    refine spec_bind (col_fill _ (fun Q => (d, Q)) (fun i => wd c1 i w.val ^^^ wd d.carry i w.val) _ _ w.val _ _ P
      (by simp; omega) u3 ?_ ?_) ?_
    · intro i it it' Q _ hi e hQ
      simp only [adder.deal_loop0_loop0.body, e, bind_tc_ok, lift]
      step with planes_get_spec v1 i w (by omega) hw' as ⟨y1, f1⟩
      step with planes_get_spec d1 i w (by omega) hw' as ⟨y2, f2⟩
      step with planes_set_spec hQ i w _ (by omega) hw' as ⟨Q', r1, r2⟩
      exact ⟨_, rfl, r1, f1 ▸ f2 ▸ r2⟩
    · intro it it' Q e
      simp [adder.deal_loop0_loop0.body, e]
    rintro _ ⟨Q, rfl, q1, q2⟩
    step with planes_get_spec v2 0#usize w (by simp; omega) hw' as ⟨y0, f0⟩
    step with planes_get_spec v2 1#usize w (by simp; omega) hw' as ⟨y1, f1⟩
    step with planes_get_spec v2 2#usize w (by simp; omega) hw' as ⟨y2, f2⟩
    step with products_spec y0 y1 y2 (fun t => aBits (iA (64 * w.val + t)) (iB (64 * w.val + t))) (fun t ht =>
      ⟨f0 ▸ (hs 0 (by omega) t ht).2, f1 ▸ (hs 1 (by omega) t ht).2, f2 ▸ (hs 2 (by omega) t ht).2⟩) as ⟨pr, hp⟩
    unfold adder.deal_loop0_loop1
    refine spec_bind (col_fill _ (fun Q => (d, Q)) (fun i => pr.val[i]! ^^^ wd d.product i w.val) _ _ w.val _ _ P1
      (by simp) u4 ?_ ?_) ?_
    · intro i it it' Q _ hi e hQ
      simp only [adder.deal_loop0_loop1.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec as ⟨y1, f1⟩
      step with planes_get_spec d2 i w hi hw' as ⟨y2, f2⟩
      step with planes_set_spec hQ i w _ hi hw' as ⟨Q', r1, r2⟩
      exact ⟨_, rfl, r1, f1 ▸ f2 ▸ r2⟩
    · intro it it' Q e
      simp [adder.deal_loop0_loop1.body, e]
    rintro _ ⟨Q1, rfl, q3, q4⟩
    step with precision_shape as ⟨b', eb'⟩
    unfold adder.deal_loop0_loop2
    refine spec_bind (col_fill _ (fun Q => (d, Q)) (fun i => ((wd d.mask i w.val ^^^ wd m i w.val) &&& wd a1 i w.val) ^^^
      wd d.masked i w.val) _ _ w.val _ _ P2 (by simp; omega) u5 ?_ ?_) ?_
    · intro i it it' Q _ hi e hQ
      simp only [adder.deal_loop0_loop2.body, e, bind_tc_ok, lift]
      step with planes_get_spec d3 i w (by omega) hw' as ⟨y1, f1⟩
      step with planes_get_spec hm i w (by omega) hw' as ⟨y2, f2⟩
      step with planes_get_spec v2 i w (by omega) hw' as ⟨y3, f3⟩
      step with planes_get_spec d4 i w (by omega) hw' as ⟨y4, f4⟩
      step with planes_set_spec hQ i w _ (by omega) hw' as ⟨Q', r1, r2⟩
      exact ⟨_, rfl, r1, f1 ▸ f2 ▸ f3 ▸ f4 ▸ r2⟩
    · intro it it' Q e
      simp [adder.deal_loop0_loop2.body, e]
    rintro _ ⟨Q2, rfl, q5, q6⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, v1, v2, q1, q3, q5, fun w' hw'' t ht => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h w' hw'' t ht
    have one : (1#usize : Usize).val = 1 := rfl
    have three : (3#usize : Usize).val = 3 := rfl
    refine ⟨fun i => ?_, fun j hj => ?_, fun i => ?_⟩
    · show bit (wd Q i w').val t = _
      rw [q2 _ _ hw'']
      split_ifs with c1' c2 c2
      · rw [bit_xor, c1'.2, (hs i (by omega) t ht).1]
      · omega
      · rw [g1, if_pos (by omega)]
      · rw [g1, if_neg (by omega)]
    · show bit (wd Q1 j w').val t = _
      rw [q4 _ _ hw'']
      split_ifs with c1'
      · rw [bit_xor, c1'.2, hp j t ht]
      · exact g2 j (by have := j.2; simp at c1'; omega)
    · show bit (wd Q2 i w').val t = _
      rw [q6 _ _ hw'']
      split_ifs with c1' c2 c2
      · rw [bit_xor, bit_and, bit_xor, c1'.2, (hs i (by omega) t ht).2]
      · omega
      · rw [g3, if_pos (by omega)]
      · rw [g3, if_neg (by omega)]
  · rintro it it' ⟨d', c, x, P, P1, P2⟩ e ⟨_, _, _, h⟩
    simp only [adder.deal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ew ▸ h⟩
  rintro ⟨P, P1, P2⟩ ⟨u3, u4, u5, h⟩
  dsimp only at u3 u4 u5 h
  refine (spec_ok _).2 ⟨⟨u3, u4, u5, blank_of_wd fun i hi w hw' => zero_of_bits _ fun t ht => ?_,
    blank_of_wd fun i hi w hw' => zero_of_bits _ fun t ht => ?_⟩, fun c hc iC => funext fun l => ?_⟩
  · rw [(h w (u3.1 ▸ hw') t ht).1, if_neg (by omega)]
  · rw [(h w (u5.1 ▸ hw') t ht).2.2, if_neg (by omega)]
  obtain ⟨g1, g2, g3⟩ := h (c / 64) (by omega) (c % 64) (by omega)
  rw [Nat.div_add_mod] at g1 g2 g3
  have lt : c / 64 < words := by omega
  show _ = if Dealt _ l then _ else 0
  cases l with
  | carry i =>
    show bit (wd P i (c / 64)).val _ = _
    rw [g1]; exact if_congr ⟨fun h => h.2.1, fun h => ⟨lt, h, i.2⟩⟩ rfl rfl
  | first j =>
    rw [if_pos (by show j.val < firstCount _; rw [bd.2.2.2]; exact j.2)]
    exact g2 j lt
  | mask i => exact (if_neg id).symm
  | prod i =>
    show bit (wd P2 i (c / 64)).val _ = _
    rw [g3]
    refine if_congr ⟨fun h => ⟨bd.2.2.2 ▸ h.2.1, h.2.2⟩, fun h => ⟨lt, bd.2.2.2 ▸ h.1, h.2⟩⟩ ?_ rfl
    simp only [dealtValue, maskAt, dif_pos i.2]; rfl

/-- The halves of the bits of a: the index plus the halves of the carries. -/
theorem halves_loop {β : Type} (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) β))
    (fin : alloc.vec.Vec U64 → β) (u v : alloc.vec.Vec U64) (Z : Planes) {n words : ℕ} (hZ : Shaped Z n words)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U64), i.val < n * words → nextOf it = ok (some i, it') →
      x.val.length = n * words → body (it, x) ⦃ r => ∃ y : alloc.vec.Vec U64,
        y.val = x.val.set i.val (u.val[i.val]! ^^^ v.val[i.val]!) ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (fin x) ⦄) :
    loop body (⟨0#usize, Z.data.len⟩, Z.data) ⦃ r => ∃ y : alloc.vec.Vec U64, r = fin y ∧ y.val.length = n * words ∧
      ∀ j < n * words, y.val[j]! = u.val[j]! ^^^ v.val[j]! ⦄ := by
  refine spec_mono (vec_fill body id fin (fun j x => x = u.val[j]! ^^^ v.val[j]!) _ _ Z.data (by simp) (by simp) ?_ hd) ?_
  · intro i it it' x _ hi e lx _
    exact spec_mono (hs i it it' x (by simpa [hZ.2] using hi) e (lx.trans hZ.2)) fun _ ⟨y, h1, h2⟩ => ⟨_, y, rfl, h1, h2⟩
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact ⟨y, rfl, ly.trans hZ.2, fun j hj => hy j (by simp) (by simpa [hZ.2] using hj)⟩
theorem holds_of {side : Side} {words : ℕ} {v : ℕ → ℕ} {ia carry product mask masked Z : Planes} {y : alloc.vec.Vec U64}
    (one : Bit) (ha : Sliced ia (shape side).n words v) (s1 : Shaped carry (shape side).n words) (b1 : Blank carry 1)
    (s2 : Shaped product 4 words) (s3 : Shaped mask (shape side).b words) (s4 : Shaped masked (shape side).b words)
    (hZ : Z.words.val = words) (ly : y.val.length = (shape side).n * words)
    (hy : ∀ j < (shape side).n * words, y.val[j]! = ia.data.val[j]! ^^^ carry.data.val[j]!) :
    HoldsLocal side words (fun c => ⟨bit (v c), slots carry product mask masked c, one⟩)
      ⟨{ Z with data := y }, product, mask, masked⟩ := by
  have bd := shape_bounds side
  refine ⟨⟨hZ, ly⟩, s2, s3, s4, fun c hc => ⟨fun i hi => ?_, fun j => rfl, fun i _ hi => ?_⟩⟩
  · have lt : c / 64 < words := by omega
    show bit (y.val[i * Z.words.val + c / 64]!).val _ = bit (v c) i + carryAt _ i
    rw [hZ, hy _ (place_lt hi lt), bit_xor, ← ha.2 i hi c hc, bitAt, ha.1.1, carryAt]
    congr 1
    split
    · simp only [slots, bitAt, s1.1]
    · have := b1.wd (p := i) (by omega) (s1.1 ▸ lt)
      rw [wd, s1.1] at this
      rw [this, bit_zero]
  · simp only [maskAt, prodAt, dif_pos (show i < (shape side).n by omega)]
    exact ⟨rfl, rfl⟩

theorem shares_first_spec (side : Side) (words : ℕ) (iA : ℕ → ℕ) (ia : Planes) (d : Draw) (hw : words < 2 ^ 20)
    (ha : Sliced ia (shape side).n words iA) (hd : DrawOk side words d) : Shares.first side ia d ⦃ s =>
      HoldsLocal side words (fun c => ⟨bit (iA c), seedA d c, 1⟩) s ∧ s.mask = d.mask ∧ s.masked = d.masked ⦄ := by
  have bd := shape_bounds side
  have ew := ha.1.1
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  unfold adder.Shares.first adder.Shares.first_loop
  step with width_shape as ⟨n, en⟩
  step with planes_zero_spec n ia.words (cap (by omega) (ew ▸ hw)) as ⟨Z, sZ, _⟩
  rw [en, ew] at sZ
  refine spec_bind (halves_loop _ (fun y => (d, y)) ia.data d.carry.data Z sZ ?_ ?_) ?_
  · intro i it it' x hi e lx
    have := ha.1.2; have := d1.2
    simp only [adder.Shares.first_loop.body, e, bind_tc_ok, lift]
    step with vec_read as ⟨y1, f1⟩
    step with vec_read as ⟨y2, f2⟩
    step with vec_write as ⟨_, back, _, hb⟩
    exact ⟨_, by rw [hb, f1, f2], rfl⟩
  · intro it it' x e
    simp [adder.Shares.first_loop.body, e]
  rintro _ ⟨y, rfl, ly, hy⟩
  step with clone_planes as ⟨p, ep⟩
  step with clone_planes as ⟨p1, ep1⟩
  step with clone_planes as ⟨p2, ep2⟩
  rw [ep, ep1, ep2]
  exact ⟨holds_of 1 ha d1 d5 d2 d3 d4 sZ.1 ly hy, rfl, rfl⟩

theorem shares_second_spec (side : Side) (words : ℕ) (iB : ℕ → ℕ) (ib : Planes) (x : adder.Dealt) (m : Planes) (hw : words < 2 ^ 20)
    (ha : Sliced ib (shape side).n words iB) (hd : DealtOk side words x) (hm : Shaped m (shape side).b words) :
    Shares.second side ib x m ⦃ s => HoldsLocal side words (fun c => ⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩) s ∧
      s.mask = m ∧ s.masked = x.masked ⦄ := by
  have bd := shape_bounds side
  have ew := ha.1.1
  obtain ⟨d1, d2, d4, d5, -⟩ := hd
  unfold adder.Shares.second adder.Shares.second_loop
  step with width_shape as ⟨n, en⟩
  step with planes_zero_spec n ib.words (cap (by omega) (ew ▸ hw)) as ⟨Z, sZ, _⟩
  rw [en, ew] at sZ
  refine spec_bind (halves_loop _ (fun y => (x, y)) ib.data x.carry.data Z sZ ?_ ?_) ?_
  · intro i it it' z hi e lx
    have := ha.1.2; have := d1.2
    simp only [adder.Shares.second_loop.body, e, bind_tc_ok, lift]
    step with vec_read as ⟨y1, f1⟩
    step with vec_read as ⟨y2, f2⟩
    step with vec_write as ⟨_, back, _, hb⟩
    exact ⟨_, by rw [hb, f1, f2], rfl⟩
  · intro it it' x e
    simp [adder.Shares.second_loop.body, e]
  rintro _ ⟨y, rfl, ly, hy⟩
  step with clone_planes as ⟨p, ep⟩
  step with clone_planes as ⟨p1, ep1⟩
  step with clone_planes as ⟨p2, ep2⟩
  rw [ep, ep1, ep2]
  exact ⟨holds_of 0 ha d1 d5 d2 hm d4 sZ.1 ly hy, rfl, rfl⟩

/-! ## The first digit -/

/-- The table of the code. -/
def firstCarry (rho s : ℕ) : Bit := ([0, 128, 64, 224, 16, 152, 84, 254].getD rho 0 >>> s &&& 1 : ℕ)
/-- The first k of the three bits r are those of rho. -/
def spells (r : ℕ → Bit) (rho k : ℕ) : Bit := ∏ j ∈ Finset.range k, if rho >>> j &&& 1 = 1 then r j else 1 + r j
def coefOf (r : ℕ → Bit) (s k : ℕ) : Bit := ∑ rho ∈ Finset.range k, spells r rho 3 * firstCarry rho s
theorem coef_table (r : ℕ → Bit) : coefOf r 1 8 = r 0 * r 1 * r 2 ∧ coefOf r 2 8 = r 1 * r 2 ∧ coefOf r 3 8 = r 0 * r 2 ∧
    coefOf r 4 8 = r 2 ∧ coefOf r 5 8 = r 0 * r 1 ∧ coefOf r 6 8 = r 1 ∧ coefOf r 7 8 = r 0 := by
  simp only [coefOf, spells, Finset.sum_range_succ, Finset.prod_range_succ, Finset.range_zero, Finset.sum_empty,
    Finset.prod_empty]
  generalize r 0 = a; generalize r 1 = b; generalize r 2 = c
  revert a b c; decide

theorem coefficient_spec {P : Planes} {n words : ℕ} (h : Shaped P n words) (hn : 3 ≤ n) (w s : Usize) (hw : w.val < words)
    (hs : s.val < 8) : adder.coefficient P w s ⦃ c => ∀ t < 64, bit c.val t = coefOf (fun j => bit (wd P j w.val).val t) s.val 8 ⦄ := by
  unfold adder.coefficient adder.coefficient_loop0
  refine index_loop _ (fun k (c : U64) => ∀ t < 64, bit c.val t = coefOf (fun j => bit (wd P j w.val).val t) s.val k) _ _ _ _
    (by simp) (fun t _ => bit_zero t) ?_ ?_
  · intro rho it it' c hr e hc
    have hr' : rho.val < 8 := hr
    simp only [adder.coefficient_loop0.body, e, bind_tc_ok, lift]
    unfold adder.coefficient_loop0_loop0
    refine spec_bind (index_loop _ (fun k (x : U64) => ∀ t < 64, bit x.val t = spells (fun j => bit (wd P j w.val).val t) rho.val k)
      (fun x => ∀ t < 64, bit x.val t = spells (fun j => bit (wd P j w.val).val t) rho.val 3) _ _ _ (by simp)
      (fun t ht => by rw [bit_not _ ht]; simp [spells, bit_zero]) ?_ ?_) fun x hx => ?_
    · intro j it it' x hj e hx
      have hj' : j.val < 3 := hj
      simp only [adder.coefficient_loop0_loop0.body, e, bind_tc_ok, lift]
      step with planes_get_spec h j w (by omega) hw as ⟨b, eb⟩
      step as ⟨i, ei⟩
      · have := System.Platform.numBits_eq; omega
      have ec : (i &&& 1#usize = 1#usize) ↔ rho.val >>> j.val &&& 1 = 1 := by
        rw [← ei, UScalar.eq_equiv, UScalar.val_and]; rfl
      split
      · rename_i c
        rw [bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, fun t ht => ?_⟩
        rw [bit_and, hx t ht, spells, spells, Finset.prod_range_succ, if_pos (ec.1 c), eb]
      · rename_i c
        rw [bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, fun t ht => ?_⟩
        rw [bit_and, hx t ht, spells, spells, Finset.prod_range_succ, if_neg (mt ec.2 c), bit_not _ ht, eb]
    · intro it it' x e hx
      simp only [adder.coefficient_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
    step with Mldsa.read_spec as ⟨f, ef⟩
    have ef' : f.val = [0, 128, 64, 224, 16, 152, 84, 254].getD rho.val 0 := by
      rw [ef]; unfold adder.FIRST_CARRY
      generalize rho.val = k at hr'
      interval_cases k <;> rfl
    step as ⟨g, eg⟩
    refine ⟨_, rfl, fun t ht => ?_⟩
    have hm : Mask (core.num.U64.wrapping_sub 0#u64 (UScalar.cast .U64 (g &&& 1#u8))) (g.val &&& 1 = 1) := by
      refine mask_of_neg rfl ?_
      rw [U8.cast_U64_val_eq, UScalar.val_and]
      show g.val &&& 1 = _
      rw [Nat.and_one_is_mod]; split <;> omega
    rw [bit_xor, bit_and, hc t ht, hx t ht, bit_mask hm ht, coefOf, coefOf, Finset.sum_range_succ, firstCarry, ← ef', ← eg]
    congr 2
    rw [Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one g.val with e | e <;> simp [e]
  · intro it it' c e hc
    simp only [adder.coefficient_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hc⟩

/-- The half of monomial s. -/
def monoOf {n : ℕ} (L : Local n) : ℕ → Bit
  | 1 => L.a 0 | 2 => L.a 1 | 3 => L.half (.first 0) | 4 => L.a 2 | 5 => L.half (.first 1) | 6 => L.half (.first 2)
  | _ => L.half (.first 3)
theorem monomial_spec {side : Side} {words : ℕ} {L : ℕ → Local (shape side).n} {x : Shares} (h : HoldsLocal side words L x)
    (s w : Usize) (hw : w.val < words) :
    adder.Shares.monomial x s w ⦃ y => ∀ t < 64, bit y.val t = monoOf (L (64 * w.val + t)) s.val ⦄ := by
  have bd := shape_bounds side
  obtain ⟨s1, s2, -, -, h⟩ := h
  have a (i : Usize) (hi : i.val < 3) : adder.Planes.get x.a i w ⦃ y => ∀ t < 64, bit y.val t = (L (64 * w.val + t)).a i.val ⦄ :=
    spec_mono (planes_get_spec s1 i w (by omega) hw) fun y e t ht => by
      rw [e, ← at_pair _ _ _ ht]; exact (h _ (by omega)).1 _ (by omega)
  have p (i : Usize) (hi : i.val < 4) : adder.Planes.get x.product i w ⦃ y =>
      ∀ t < 64, bit y.val t = (L (64 * w.val + t)).half (.first ⟨i.val, hi⟩) ⦄ :=
    spec_mono (planes_get_spec s2 i w hi hw) fun y e t ht => by
      rw [e, ← at_pair _ _ _ ht]; exact (h _ (by omega)).2.1 ⟨i.val, hi⟩
  unfold adder.Shares.monomial
  split
  all_goals rename_i e
  any_goals rw [e]
  exacts [a _ (by simp), a _ (by simp), p _ (by simp), a _ (by simp), p _ (by simp), p _ (by simp),
    spec_mono (p 3#usize (by simp)) fun y h t ht => (h t ht).trans (by unfold monoOf; split <;> first | rfl | contradiction)]
theorem digit_sum {n : ℕ} (L : Local n) (r : ℕ → Bit) :
    ∑ s ∈ Finset.Ico 1 8, coefOf r s 8 * monoOf L s = L.firstDigit r 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := coef_table r
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7,
    monoOf, Local.firstDigit, Nat.reduceEqDiff, if_false]
  ring

/-! ## The evaluator -/

theorem lane_pair (v : List U64) (w : ℕ) {t : ℕ} (ht : t < 64) : laneAt v (64 * w + t) = bit (v[w]!).val t := by
  rw [laneAt, show (64 * w + t) / 64 = w by omega, show (64 * w + t) % 64 = t by omega]
theorem lanes {words : ℕ} {p : ℕ → Prop} (h : ∀ w < words, ∀ t < 64, p (64 * w + t)) : ∀ c < 64 * words, p c := fun c hc =>
  Nat.div_add_mod c 64 ▸ h _ (by omega) _ (by omega)
theorem firstDigit_congr' {n : ℕ} (L : Local n) {r r' : ℕ → Bit} (h : ∀ j < 3, r j = r' j) :
    L.firstDigit r 3 = L.firstDigit r' 3 := by
  simp only [Local.firstDigit, h 0 (by omega), h 1 (by omega), h 2 (by omega)]

theorem evaluator_new_spec (side : Side) (words : ℕ) (L : ℕ → Local (shape side).n) (r : ℕ → ℕ) (first : Bool) (s : Shares) (P : Planes)
    (hw : words < 2 ^ 20) (h1 : ∀ c, (L c).one = if first then 1 else 0) (hs : HoldsLocal side words L s)
    (hr : Sliced P (shape side).n words r) : Evaluator.new side first s P ⦃ e =>
      At side words L r e ∧ e.first = first ∧ e.shares = s ∧ e.r = P ∧ e.done.val = 0 ∧ Blank e.opened ((shape side).n - 3) ∧
      ∀ c < 64 * words, laneAt e.carry.val c = (L c).firstDigit (bit (r c)) 3 ⦄ := by
  have bd := shape_bounds side
  have ew := hr.1.1
  unfold adder.Evaluator.new adder.Evaluator.new_loop0
  step with zeros core.clone.CloneU64 (fun _ => rfl) as ⟨o, eo⟩
  have lo : o.val.length = words := by rw [eo, List.length_replicate, ew]
  refine spec_bind (vec_fill _ id id (fun w (u : U64) => ∀ t < 64,
    bit u.val t = (L (64 * w + t)).firstDigit (bit (r (64 * w + t))) 3) _ _ o (by simp) (by omega) ?_ ?_) ?_
  · intro w it it' x _ hw' e lx ex
    rw [ew] at hw'
    simp only [adder.Evaluator.new_loop0.body, e, bind_tc_ok, id]
    unfold adder.Evaluator.new_loop0_loop0
    refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U64) => 1 ≤ k ∧ ∃ u : U64, z.val = x.val.set w.val u ∧ ∀ t < 64,
      bit u.val t = ∑ j ∈ Finset.Ico 1 k, coefOf (fun j => bit (wd P j w.val).val t) j 8 * monoOf (L (64 * w.val + t)) j)
      (fun z => ∃ u : U64, z.val = x.val.set w.val u ∧ ∀ t < 64,
        bit u.val t = ∑ j ∈ Finset.Ico 1 8, coefOf (fun j => bit (wd P j w.val).val t) j 8 * monoOf (L (64 * w.val + t)) j)
      _ _ _ (by simp) ⟨le_rfl, x.val[w.val]!, ?_, fun t _ => ?_⟩ ?_ ?_) fun z ⟨u, h1, h2⟩ =>
        (spec_ok _).2 ⟨u, z, fun t ht => ?_, h1, rfl⟩
    · rw [getElem!_pos x.val w.val (by omega), List.set_getElem_self]
    · rw [ex, eo, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact bit_zero t
    · intro j it it' z hj e ⟨h0, u, ez, eu⟩
      have lz : w.val < z.val.length := by rw [ez]; simp; omega
      simp only [adder.Evaluator.new_loop0_loop0.body, e, bind_tc_ok, lift]
      step with coefficient_spec hr.1 (by omega) w j hw' hj as ⟨c, ec⟩
      step with monomial_spec hs j w hw' as ⟨y, ey⟩
      step with vec_write z w lz as ⟨old, back, eo', hb⟩
      have eo'' : old = u := by rw [eo', ez, set_at _ _ _ _ (by omega), if_pos rfl]
      refine ⟨_, rfl, by omega, _, by rw [hb, ez, List.set_set], fun t ht => ?_⟩
      rw [bit_xor, bit_and, eo'', eu t ht, ec t ht, ey t ht, Finset.sum_Ico_succ_top h0]
    · intro it it' z e hz
      simp only [adder.Evaluator.new_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hz.2⟩
    · rw [h2 t ht, digit_sum]
      exact firstDigit_congr' _ fun j hj => hr.wd (by omega) hw' ht
  · intro it it' y e
    simp [adder.Evaluator.new_loop0.body, e]
  rintro _ ⟨y, rfl, ly, hy, -⟩
  step with openings_shape as ⟨k, ek⟩
  step with planes_zero_spec k P.words (cap (by omega) (ew ▸ hw)) as ⟨Z, sZ, zZ⟩
  rw [ek, ew] at sZ
  exact ⟨⟨rfl, h1, hs, hr, ly.trans lo, sZ, by simp⟩, rfl, fun j _ => zZ j,
    lanes fun w hw' t ht => (lane_pair _ _ ht).trans (hy w (by simp) (by omega) t ht)⟩

theorem evaluator_share_spec (side : Side) (words : ℕ) (L : ℕ → Local (shape side).n) (r : ℕ → ℕ) (e : Evaluator)
    (h : At side words L r e) (hd : e.done.val < (shape side).n - 3) : e.share ⦃ v => v.val.length = words ∧ ∀ c < 64 * words,
      laneAt v.val c = (L c).sends (bit (r c)) (shape side) (3 + e.done.val) (laneAt e.carry.val c) ⦄ := by
  have bd := shape_bounds side
  obtain ⟨rfl, h1, ⟨s1, s2, s3, s4, hs⟩, hr, lc, -, -⟩ := h
  have ew := hr.1.1
  unfold adder.Evaluator.share adder.Evaluator.share_loop
  step with steps_shape as ⟨k, ek⟩
  step with zeros core.clone.CloneU64 (fun _ => rfl) as ⟨o, eo⟩
  have lo : o.val.length = words := by rw [eo, List.length_replicate, ew]
  refine spec_mono (vec_fill _ (fun y => (e.first, y)) id (fun w (u : U64) => ∀ t < 64, bit u.val t =
    (L (64 * w + t)).sends (bit (r (64 * w + t))) (shape e.side) (3 + e.done.val) (laneAt e.carry.val (64 * w + t)))
    _ _ o (by simp) (by omega) ?_ ?_) ?_
  · intro w it it' x _ hw' e' lx _
    rw [ew] at hw'
    simp only [adder.Evaluator.share_loop.body, e', bind_tc_ok, lift]
    refine spec_bind (Pₘ := fun z => z.1 = e.first ∧ z.2.1 = it' ∧ ∀ t < 64, bit z.2.2.val t =
      (L (64 * w.val + t)).sends (bit (r (64 * w.val + t))) (shape e.side) (3 + e.done.val)
        (laneAt e.carry.val (64 * w.val + t))) ?_ ?_
    · split
      · rename_i c
        have c' : e.done.val < k.val := c
        step with vec_read as ⟨y, ey⟩
        step as ⟨i, ei⟩
        step with planes_get_spec s3 i w (by omega) hw' as ⟨m, em⟩
        intro t ht
        rw [bit_xor, ey, em, ← at_pair _ _ _ ht, ei, ((hs _ (by omega)).2.2 _ (by omega) (by omega)).1, lane_pair _ _ ht,
          Local.sends, if_pos (by omega)]
      · rename_i c
        have c' : ¬ e.done.val < k.val := c
        step with precision_shape as ⟨b, eb⟩
        step as ⟨i3, e3⟩
        step as ⟨i, ei⟩
        have ei' : i.val = 3 + e.done.val := by omega
        have hk : (if e.first = true then adder.Planes.get ⟨e.r.words, e.r.data⟩ i w else ok 0#u64) ⦃ y => ∀ t < 64,
            bit y.val t = bit (r (64 * w.val + t)) i.val * (L (64 * w.val + t)).one ⦄ := by
          split
          · rename_i f
            exact spec_mono (planes_get_spec hr.1 i w (by omega) hw') fun y ey t ht => by
              rw [ey, hr.wd (by omega) hw' ht, h1, if_pos f, mul_one]
          · rename_i f
            exact (spec_ok _).2 fun t _ => by rw [h1, if_neg f, mul_zero]; exact bit_zero t
        refine spec_bind hk fun y ey => ?_
        step with planes_get_spec s1 i w (by omega) hw' as ⟨a, ea⟩
        step with vec_read as ⟨z, ez⟩
        intro t ht
        rw [bit_xor, bit_xor, ey t ht, ea, ez, ← at_pair _ _ _ ht, (hs _ (by omega)).1 _ (by omega), lane_pair _ _ ht,
          Local.sends, if_neg (by omega), if_pos (by omega), Local.top, ei']
        ring
    · rintro ⟨_, _, u⟩ ⟨rfl, rfl, hu⟩
      step with vec_write x w (by omega) as ⟨_, back, _, hb⟩
      exact ⟨u, _, hu, hb u, rfl⟩
  · intro it it' y e'
    simp [adder.Evaluator.share_loop.body, e']
  · rintro _ ⟨y, rfl, ly, hy, -⟩
    exact ⟨ly.trans lo, lanes fun w hw' t ht => (lane_pair _ _ ht).trans (hy w (by simp) (by omega) t ht)⟩

theorem next_carry_spec {side : Side} {words : ℕ} {L : ℕ → Local (shape side).n} {r : ℕ → ℕ} {e : Evaluator}
    (h : At side words L r e) (hd : e.done.val < (shape side).n - 3) (w : Usize) (v : U64) (hw : w.val < words) :
    e.next_carry w v ⦃ y => ∀ t < 64, bit y.val t = nextCarry (shape side) (L (64 * w.val + t)) (bit (r (64 * w.val + t)))
      (3 + e.done.val) (bit v.val t) (bit (e.carry.val[w.val]!).val t) ⦄ := by
  have bd := shape_bounds side
  obtain ⟨rfl, h1, ⟨s1, s2, s3, s4, hs⟩, hr, lc, -, -⟩ := h
  unfold adder.Evaluator.next_carry
  step with steps_shape as ⟨k, ek⟩
  simp only [lift, bind_tc_ok]
  have hm : Mask (core.num.U64.wrapping_sub 0#u64 (UScalar.cast_fromBool .U64 e.first)) (e.first = true) :=
    mask_of_neg rfl (by cases e.first <;> simp)
  have one (t : ℕ) (ht : t < 64) : bit (core.num.U64.wrapping_sub 0#u64 (UScalar.cast_fromBool .U64 e.first)).val t =
    (L (64 * w.val + t)).one := by rw [bit_mask hm ht, h1]
  split
  · rename_i c
    have c' : e.done.val < k.val := c
    step as ⟨i, ei⟩
    step with planes_get_spec hr.1 i w (by omega) hw as ⟨ri, er⟩
    step with planes_get_spec s1 i w (by omega) hw as ⟨a, ea⟩
    step with planes_get_spec s3 i w (by omega) hw as ⟨m, em⟩
    step with planes_get_spec s4 i w (by omega) hw as ⟨d, ed⟩
    intro t ht
    obtain ⟨g1, -, g2⟩ := hs (64 * w.val + t) (by omega)
    obtain ⟨g2, g3⟩ := g2 i (by omega) (by omega)
    rw [nextCarry, if_pos (by omega)]
    simp only [bit_xor, bit_and, one t ht, er, ea, em, ed, hr.wd (show i.val < _ by omega) hw ht, ← at_pair _ _ _ ht,
      g1 i (by omega), g2, g3, Local.step, ← ei]
    ring
  · rename_i c
    have c' : ¬ e.done.val < k.val := c
    step with precision_shape as ⟨b, eb⟩
    step as ⟨i3, e3⟩
    step as ⟨i, ei⟩
    have ei' : i.val = 3 + e.done.val := by omega
    step with planes_get_spec hr.1 i w (by omega) hw as ⟨ri, er⟩
    step with planes_get_spec hr.1 i w (by omega) hw as ⟨ri', er'⟩
    step with vec_read as ⟨z, ez⟩
    intro t ht
    rw [nextCarry, if_neg (by omega)]
    simp only [bit_xor, bit_and, bit_not _ ht, one t ht, er, er', ez, hr.wd (show i.val < _ by omega) hw ht,
      Local.topCarry, ← ei']
    ring

theorem evaluator_open_spec (side : Side) (words : ℕ) (L : ℕ → Local (shape side).n) (r : ℕ → ℕ) (e : Evaluator) (other : Slice U64)
    (h : At side words L r e) : e.open other ⦃ b e' =>
    if other.val.length = words ∧ e.done.val < (shape side).n - 3 then b = true ∧ At side words L r e' ∧
      e'.first = e.first ∧ e'.shares = e.shares ∧ e'.r = e.r ∧ e'.done.val = e.done.val + 1 ∧ ∀ c < 64 * words,
        let p := 3 + e.done.val
        let x := (L c).sends (bit (r c)) (shape side) p (laneAt e.carry.val c) + laneAt other.val c
        laneAt e'.carry.val c = nextCarry (shape side) (L c) (bit (r c)) p x (laneAt e.carry.val c) ∧
        ∀ j < (shape side).n - 3, bitAt e'.opened j c = if j = e.done.val then x else bitAt e.opened j c
    else b = false ∧ e' = e ⦄ := by
  have bd := shape_bounds side
  have ew := h.known.1.1
  have hk := h.kind
  have hdone := h.done
  unfold adder.Evaluator.open
  dsimp only
  split
  · rename_i c
    have : other.val.length ≠ words := by rw [← ew]; scalar_tac
    exact (spec_ok _).2 ((if_neg fun h => this h.1).mpr ⟨rfl, rfl⟩)
  rename_i c
  have lo : other.val.length = words := by rw [← ew]; scalar_tac
  step with openings_shape as ⟨k, ek⟩
  rw [hk] at ek
  split
  · rename_i c
    have : e.done.val = k.val := by rw [c]
    exact (spec_ok _).2 ((if_neg fun h => by omega).mpr ⟨rfl, rfl⟩)
  rename_i c
  have hd : e.done.val < (shape side).n - 3 := by
    have : e.done.val ≠ k.val := fun h => c (UScalar.eq_of_val_eq h)
    omega
  step with evaluator_share_spec side words L r e h hd as ⟨own, l1, hown⟩
  simp only [wiped_new, bind_tc_ok]
  unfold adder.Evaluator.open_loop
  let X (w : ℕ) : U64 := own.val[w]! ^^^ other.val[w]!
  let I (k : ℕ) (v : alloc.vec.Vec U64) (P : Planes) : Prop := v.val.length = words ∧ Shaped P ((shape side).n - 3) words ∧
    ∀ w < words, (∀ t < 64, bit (v.val[w]!).val t = if w < k then nextCarry (shape side) (L (64 * w + t)) (bit (r (64 * w + t)))
      (3 + e.done.val) (bit (X w).val t) (bit (e.carry.val[w]!).val t) else bit (e.carry.val[w]!).val t) ∧
      ∀ j, wd P j w = if j = e.done.val ∧ w < k then X w else wd e.opened j w
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U64 × Planes) => I k z.1 z.2) (fun z => I words z.1 z.2) _ _ _
    (by simp) ⟨h.carry, h.opened, fun w _ => ⟨fun t _ => rfl, fun j => (if_neg (by simp)).symm⟩⟩ ?_ ?_) ?_
  · rintro w it it' ⟨v, P⟩ hw e' ⟨u1, u2, hI⟩
    dsimp only at u1 u2 hI
    rw [ew] at hw
    simp only [adder.Evaluator.open_loop.body, e', wiped_read, bind_tc_ok, lift]
    step with vec_read as ⟨x1, f1⟩
    step with slice_read as ⟨x2, f2⟩
    step with planes_set_spec u2 e.done w _ hd hw as ⟨P', v1, v2⟩
    have hA : At side words L r ⟨e.side, e.first, e.shares, ⟨e.r.words, e.r.data⟩, v, P', e.done⟩ :=
      ⟨hk, h.one, h.shares, h.known, u1, v1, hdone⟩
    step with next_carry_spec hA hd w _ hw as ⟨y, ey⟩
    step with vec_write v w (by omega) as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, u1], v1, fun w' hw' => ⟨fun t ht => ?_, fun j => ?_⟩⟩
    · show bit ((back y).val[w']!).val t = _
      rw [hb, set_at _ _ _ _ (by omega)]
      by_cases c : w' = w.val
      · rw [if_pos c, if_pos (by omega), ey t ht, c, (hI _ hw).1 t ht, if_neg (lt_irrefl _), f1, f2]
      · rw [if_neg c, (hI _ hw').1 t ht]; exact if_congr (by omega) rfl rfl
    · show wd P' j w' = _
      rw [v2 _ _ hw', (hI _ hw').2 j, f1, f2]
      split_ifs with c1 c2 c2 c3 c3 <;> first | rfl | omega | rw [c1.2]
  · rintro it it' ⟨v, P⟩ e' hI
    simp only [adder.Evaluator.open_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ew ▸ hI⟩
  rintro ⟨v, P⟩ ⟨u1, u2, hI⟩
  dsimp only at u1 u2 hI
  step as ⟨d, ed⟩
  rw [if_pos ⟨lo, hd⟩]
  refine ⟨⟨hk, h.one, h.shares, h.known, u1, u2, by show d.val ≤ _; omega⟩, ed, lanes fun w hw t ht => ?_⟩
  have ex : (L (64 * w + t)).sends (bit (r (64 * w + t))) (shape side) (3 + e.done.val) (laneAt e.carry.val (64 * w + t)) +
      laneAt other.val (64 * w + t) = bit (X w).val t := by
    rw [← hown _ (by omega), lane_pair _ _ ht, lane_pair _ _ ht, bit_xor]
  rw [ex, lane_pair _ _ ht, lane_pair _ _ ht, (hI w hw).1 t ht, if_pos hw]
  refine ⟨rfl, fun j _ => ?_⟩
  rw [at_pair _ _ _ ht, at_pair _ _ _ ht, (hI w hw).2 j]
  by_cases c : j = e.done.val
  · rw [if_pos ⟨c, hw⟩, if_pos c]
  · rw [if_neg fun h => c h.1, if_neg c]

theorem evaluator_output_spec (side : Side) (words : ℕ) (L : ℕ → Local (shape side).n) (r : ℕ → ℕ) (e : Evaluator)
    (h : At side words L r e) : e.output ⦃ o => Shaped o ((shape side).n - (shape side).b) words ∧
    ∀ j < (shape side).n - (shape side).b, ∀ c < 64 * words, bitAt o j c = bitAt e.opened ((shape side).b - 3 + j) c ⦄ := by
  have bd := shape_bounds side
  have ew := h.known.1.1
  have ho := h.opened
  have hl := len_le e.opened.data
  unfold adder.Evaluator.output adder.Evaluator.output_loop0
  rw [h.kind]
  step with steps_shape as ⟨s, es⟩
  step with top_shape as ⟨k, ek⟩
  have hc : k.val * e.r.words.val ≤ Usize.max := by
    rw [ew]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) (ho.2 ▸ hl)
  step with planes_zero_spec k e.r.words hc as ⟨Z, sZ, _⟩
  rw [ek, ew] at sZ
  refine index_loop _ (fun n (P : Planes) => Shaped P ((shape side).n - (shape side).b) words ∧
    ∀ j < n, ∀ w < words, wd P j w = wd e.opened (s.val + j) w) _ _ _ _ (by simp) ⟨sZ, by simp⟩ ?_ ?_
  · intro j it it' P hj e' ⟨u, hP⟩
    simp only [adder.Evaluator.output_loop0.body, e', bind_tc_ok]
    unfold adder.Evaluator.output_loop0_loop0
    refine spec_bind (index_loop _ (fun n (Q : Planes) => Shaped Q ((shape side).n - (shape side).b) words ∧
      ∀ j' w, w < words → (j' < j.val ∨ j' = j.val ∧ w < n) → wd Q j' w = wd e.opened (s.val + j') w)
      (fun Q => Shaped Q ((shape side).n - (shape side).b) words ∧
        ∀ j' < j.val + 1, ∀ w < words, wd Q j' w = wd e.opened (s.val + j') w) _ _ _ (by simp)
      ⟨u, fun j' w hw h => hP j' (by simpa using h) w hw⟩ ?_ ?_) fun Q h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro w it it' Q hw e' ⟨u, hQ⟩
      rw [ew] at hw
      simp only [adder.Evaluator.output_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨i, ei⟩
      step with planes_get_spec ho i w (by omega) hw as ⟨x, ex⟩
      step with planes_set_spec u j w x (by omega) hw as ⟨Q', v1, v2⟩
      refine ⟨_, rfl, v1, fun j' w' hw' h => ?_⟩
      rw [v2 _ _ hw']
      split_ifs with c
      exacts [by rw [ex, ei, c.1, c.2], hQ j' w' hw' (by omega)]
    · intro it it' Q e' ⟨u, hQ⟩
      simp only [adder.Evaluator.output_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, u, fun j' hj' w hw => hQ j' w hw (by omega)⟩
  · intro it it' P e' ⟨u, hP⟩
    simp only [adder.Evaluator.output_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, u, fun j hj c hc => by rw [bitAt_wd, bitAt_wd, hP j (by omega) _ (by omega), es]⟩

end Refine.Nunatak
