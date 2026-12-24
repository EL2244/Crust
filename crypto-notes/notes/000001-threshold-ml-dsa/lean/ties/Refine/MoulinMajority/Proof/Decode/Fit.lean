import Refine.MoulinMajority.Proof.Decode.FitParts
/-! # The test of fit -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

theorem point_spec (s : U8) : decode.point I s ⦃ r => A.good r ∧ A.val r = (s.val : K) ⦄ := by
  unfold decode.point
  step with UScalar.hcast_inBounds_spec .I64 s (by scalar_tac) as ⟨i, e⟩
  refine spec_mono (A.small i (by scalar_tac) (by scalar_tac)) fun r h => ⟨h.1, ?_⟩
  rw [h.2, e, Int.cast_natCast]
theorem points_at_spec (listed : Slice U8) (places : Slice Usize) (hp : ∀ p ∈ places.val, p.val < listed.val.length) :
    decode.points_at I listed places ⦃ r => A.Good r.val ∧ r.val.map A.val = (placed listed.val places.val).map Nat.cast ⦄ := by
  unfold decode.points_at decode.points_at_loop
  refine span_loop _ (fun k w => A.Good w.val ∧ w.val.map A.val = (placed listed.val (places.val.take k)).map Nat.cast)
    _ _ _ _ (by simp) ⟨by simp [Arith.Good], by simp [placed]⟩ (fun k it it' w _ hk n ⟨h1, h2⟩ => ?_) fun it p n h => ?_
  · simp only [decode.points_at_loop.body, n, bind_tc_ok]
    have hk : k.val < places.val.length := by simpa using hk
    have hl : w.val.length ≤ k.val := by
      have := congrArg List.length h2; simp [placed] at this; omega
    step as ⟨p, hp'⟩
    have hpl : p.val < listed.val.length := hp' ▸ hp _ (List.getElem_mem _)
    step as ⟨s, hs⟩
    step with point_spec A s as ⟨t, ht, ht'⟩
    step as ⟨w', hw'⟩
    rw [hw']
    refine ⟨A.good_push h1 ht, ?_⟩
    rw [List.map_append, h2, List.take_add_one, List.getElem?_eq_getElem hk, ← hp']
    simp [placed, ht', hs, hpl]
  · simpa [decode.points_at_loop.body, n] using h

structure Table (y : ℕ → K) (n base : ℕ) (W : List (alloc.vec.Vec F)) : Prop where
  len : base + W.length = n
  rows : ∀ j (h : j < W.length), A.Good W[j].val ∧ W[j].val.length = base ∧ ∀ k < base, A.at W[j].val k = lag y base k (y (base + j))
theorem holds_at_spec {y : ℕ → K} (T : decode.Fit F) (ys : Slice F) (places : Slice Usize)
    (hT : Table A y places.val.length T.base.val T.weights.val) (hy : A.Good ys.val) (hp : ∀ p ∈ places.val, p.val < ys.val.length) :
    decode.Fit.holds_at I T ys places ⦃ b => (b = true ↔ ∀ j, T.base.val ≤ j → j < places.val.length →
      ∑ i ∈ range T.base.val, lag y T.base.val i (y j) * A.at ys.val ((places.val.map (·.val)).getD i 0) =
        A.at ys.val ((places.val.map (·.val)).getD j 0)) ⦄ := by
  unfold decode.Fit.holds_at decode.Fit.holds_at_loop
  have hlen := hT.len
  refine scan_loop _ (fun k => ∀ j, T.base.val ≤ j → j < T.base.val + k →
      ∑ i ∈ range T.base.val, lag y T.base.val i (y j) * A.at ys.val ((places.val.map (·.val)).getD i 0) =
        A.at ys.val ((places.val.map (·.val)).getD j 0)) _ _ _ (by simp) (fun j a b => by simp at b; omega)
    (fun k it it' _ hk n h => ?_) fun it n h => ?_
  · simp only [decode.Fit.holds_at_loop.body, n, bind_tc_ok]
    have hk : k.val < T.weights.val.length := by simpa using hk
    obtain ⟨r1, r2, r3⟩ := hT.rows _ hk
    step as ⟨w, hw⟩
    rw [← hw] at r1 r2 r3
    step with weighed_spec A (alloc.vec.Vec.deref w) ys places (by simpa using r1) hy (by simp; omega) hp as ⟨s, hs, hs'⟩
    have := places.property
    step as ⟨j, hj⟩
    step as ⟨p, hp'⟩
    have hpl : p.val < ys.val.length := hp' ▸ hp _ (List.getElem_mem _)
    step as ⟨u, hu⟩
    have gu : A.good u := hu ▸ hy _ (List.getElem_mem _)
    have e : (places.val.map (·.val)).getD (T.base.val + k.val) 0 = p.val := by
      simp [hp', ← hj, (by omega : j.val < places.val.length)]
    have key : s = u ↔ ∑ i ∈ range T.base.val, lag y T.base.val i (y (T.base.val + k.val)) *
        A.at ys.val ((places.val.map (·.val)).getD i 0) = A.at ys.val ((places.val.map (·.val)).getD (T.base.val + k.val) 0) := by
      rw [deref_val, r2, sum_congr rfl fun i hi => by rw [r3 i (mem_range.1 hi)]] at hs'
      rw [e, A.at_eq hpl, ← hu, ← hs']
      exact ⟨congrArg _, A.inj hs gu⟩
    simp only [A.ne, bind_tc_ok]
    split
    · rename_i hne
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun h' => (of_decide_eq_true hne) (key.2 (h' _ (by omega) (by omega)))
    · rename_i hne
      simp only [spec_ok, true_and]
      intro j' a b
      by_cases e' : j' = T.base.val + k.val
      · exact e' ▸ key.1 (by simpa using hne)
      · exact h j' a (by omega)
  · simp only [decode.Fit.holds_at_loop.body, n, bind_tc_ok]
    show ok (done true) ⦃ _ ⦄
    simp only [spec_ok, true_iff]
    exact fun j a b => h j a (by simp; omega)
theorem butOne_congr {y y' : ℕ → K} {n : ℕ} (h : ∀ k < n, y k = y' k) (i : ℕ) (x : K) : butOne y n i x = butOne y' n i x :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 (mem_of_mem_erase hk))]
theorem fit_table (xs : Slice F) (f : Usize) (hx : A.Good xs.val) (hi : Set.InjOn (A.at xs.val) (range xs.val.length))
    (hf : f.val < Usize.max) : decode.Fit.new I xs f ⦃ T => T.base.val = min xs.val.length (f.val + 1) ∧
      Table A (A.at xs.val) xs.val.length T.base.val T.weights.val ⦄ := by
  unfold decode.Fit.new
  step as ⟨f1, hf1⟩
  step as ⟨base, hbase⟩
  have hb : base.val = min xs.val.length (f.val + 1) := by scalar_tac
  step as ⟨b, hb1, hb2⟩
  have hbv : b.val = xs.val.take base.val := by simpa [List.slice] using hb1
  have hbl : b.val.length = base.val := by rw [hbv, List.length_take]; omega
  have gb : A.Good b.val := fun a ha => hx a (List.mem_of_mem_take (hbv ▸ ha))
  have hat : ∀ k < base.val, A.at b.val k = A.at xs.val k := fun k hk => by
    rw [A.at_eq (by omega), A.at_eq (by omega)]; simp [hbv]
  have l0 : decode.Fit.new_loop0 I ⟨0#usize, base⟩ b (alloc.vec.Vec.new F) ⦃ v => A.Good v.val ∧ v.val.length = base.val ∧
      ∀ k < base.val, A.at v.val k = (butOne (A.at b.val) b.val.length k (A.at b.val k))⁻¹ ⦄ := by
    unfold decode.Fit.new_loop0
    refine span_loop _ (fun k v => A.Good v.val ∧ v.val.length = k ∧
      ∀ j < k, A.at v.val j = (butOne (A.at b.val) b.val.length j (A.at b.val j))⁻¹) _ _ _ _ (by simp)
      ⟨by simp [Arith.Good], by simp, by simp⟩ (fun k it it' w _ hk n ⟨h1, h2, h3⟩ => ?_) fun it p n h => ?_
    · simp only [decode.Fit.new_loop0.body, n, bind_tc_ok]
      step as ⟨t, ht⟩
      have gt : A.good t := ht ▸ gb _ (List.getElem_mem _)
      have vt : A.val t = A.at b.val k.val := by rw [A.at_eq (by omega), ht]
      step with product_spec A b k t gb gt as ⟨p, hp, hp'⟩
      have nz : A.val p ≠ 0 := by
        rw [hp', vt]
        refine prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => ?_
        obtain ⟨j1, j2⟩ := mem_erase.1 hj
        have j2 := mem_range.1 j2
        rw [hat _ hk, hat _ (by omega)] at e
        exact j1 (hi (by simp; omega) (by simp; omega) e).symm
      step with A.inv _ hp nz as ⟨q, hq, hq'⟩
      step as ⟨w', hw'⟩
      rw [hw']
      refine ⟨A.good_push h1 hq, by simp [h2], ?_⟩
      rw [← h2] at h3 ⊢
      exact A.at_push h3 (by rw [hq', hp', h2, vt])
    · simpa [decode.Fit.new_loop0.body, n] using h
  step with l0 as ⟨inv, i1, i2, i3⟩
  have l1 : decode.Fit.new_loop1 I ⟨base, xs.len⟩ xs b inv (alloc.vec.Vec.new _) ⦃ W =>
      Table A (A.at xs.val) xs.val.length base.val W.val ⦄ := by
    unfold decode.Fit.new_loop1
    refine span_loop _ (fun k W => Table A (A.at xs.val) k base.val W.val) _ _ _ _ (by simp; omega)
      ⟨by simp, by simp⟩ (fun k it it' W _ hk n h => ?_) fun it p n h => ?_
    · simp only [decode.Fit.new_loop1.body, n, bind_tc_ok]
      have hk : k.val < xs.val.length := by simpa using hk
      have hl := h.len
      step as ⟨t, ht⟩
      have gt : A.good t := ht ▸ hx _ (List.getElem_mem _)
      step with weights_at_spec A b (alloc.vec.Vec.deref inv) t gb (by simpa using i1) gt (by simp; omega)
        (by simpa [hbl] using i3) as ⟨w, w1, w2, w3⟩
      step as ⟨W', hW'⟩
      rw [hW']
      refine ⟨by simp; omega, fun j hj => ?_⟩
      by_cases e : j < W.val.length
      · rw [List.getElem_append_left e]; exact h.rows j e
      · obtain rfl : j = W.val.length := by simp at hj; omega
        simp only [List.getElem_concat_length]
        refine ⟨w1, by omega, fun i hi => ?_⟩
        rw [w3 i (by omega), hl, A.at_eq hk, ← ht, hbl, lag, lag, butOne_congr hat, butOne_congr hat, hat i hi]
    · simpa [decode.Fit.new_loop1.body, n] using h
  step with l1 as ⟨W, hW⟩
  exact ⟨hb, hW⟩
theorem fit_new_spec (listed : List U8) (places : Slice Usize) (xs : Slice F) (f : Usize) (hs : Rising listed)
    (hp : Within listed.length places.val) (hx : A.Good xs.val) (hxs : xs.val.map A.val = (placed listed places.val).map Nat.cast)
    (hf : f.val < Usize.max) :
    decode.Fit.new I xs f ⦃ T => ∀ ys : Slice F, A.Good ys.val → ys.val.length = listed.length →
      decode.Fit.holds_at I T ys places ⦃ b => (b = true ↔ Fits f.val (placed listed places.val) (A.col listed ys.val)) ⦄ ⦄ := by
  have hn : xs.val.length = places.val.length := by simpa [placed] using congrArg List.length hxs
  have nd : (nums listed).Nodup := (List.pairwise_cons.1 hs).2.imp ne_of_lt
  have hpl : ∀ i (h : i < places.val.length), places.val[i].val < listed.length := fun i h => hp.2 _ (List.getElem_mem _)
  have hy : ∀ i (h : i < places.val.length), A.at xs.val i = ((listed[places.val[i].val]'(hpl i h)).val : K) := fun i h => by
    simp [Arith.at, hxs, placed, h, hpl i h]
  have hidx : ∀ p (h : p < listed.length), (nums listed).idxOf listed[p].val = p := fun p h => by
    have := nd.idxOf_getElem p (by simpa using h); simpa using this
  have hi : Set.InjOn (A.at xs.val) (range xs.val.length) := fun i hi j hj e => by
    have hi : i < places.val.length := by simpa [hn] using hi
    have hj : j < places.val.length := by simpa [hn] using hj
    rw [hy i hi, hy j hj] at e
    have e1 := A.apart (by simp; scalar_tac) (by simp; scalar_tac) e
    have e2 : places.val[i].val = places.val[j].val := by rw [← hidx _ (hpl i hi), e1, hidx]
    exact (hp.1.getElem_inj_iff).1 (UScalar.eq_of_val_eq e2)
  refine spec_mono (fit_table A xs f hx hi hf) fun T ⟨hb, hT⟩ ys gy ly => ?_
  refine spec_mono (holds_at_spec A T ys places (hn ▸ hT) gy fun p h => ly ▸ hp.2 p h) fun b h => ?_
  rw [h, hb, hn, fits_iff (hn ▸ hi)]
  refine exists_congr fun a => and_congr_right fun _ => ⟨fun h s hs => ?_, fun h i hi => ?_⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    have := h i hi
    rw [hy i hi] at this
    simpa [Arith.col, Arith.at, hi, hpl i hi, hidx] using this
  · have := h _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [hy i hi]
    simpa [Arith.col, Arith.at, hi, hpl i hi, hidx] using this
end Refine.Moulin.Plan
