import Refine.GyreHelpedBatch.Proof.CheckFold
/-! # Products, vectors and the claim at the coin -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable [Wide] {K lo len : ℕ} {x : check.Fold}
section
variable {A B : Type} [Inhabited A] [Inhabited B] {E : check.Entry A} {E' : check.Entry B} {R : A → Ext Fq → Prop} {R' : B → Ext Fq → Prop}
theorem add_products (hE : Lawful E R) (hE' : Lawful E' R') (h : IsFold K lo len x) (nodes : alloc.vec.Vec U32)
    (hn : nats nodes.val = List.range' lo (2 * K + 1 - 2 * lo)) (sums : alloc.vec.Vec (extension.Ext 16#usize)) (cu : alloc.vec.Vec A)
    (cv : alloc.vec.Vec B) {S U V : ℕ → Ext Fq} (l1 : sums.val.length = 2 * K + 1 - 2 * lo) (l2 : cu.val.length = 2 * K + 1 - 2 * lo)
    (l3 : cv.val.length = 2 * K + 1 - 2 * lo) (hs : ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin sums.val[j]! (S (lo + j)))
    (hu : ∀ j < 2 * K + 1 - 2 * lo, R cu.val[j]! (U (lo + j))) (hv : ∀ j < 2 * K + 1 - 2 * lo, R' cv.val[j]! (V (lo + j))) :
    check.products_loop0_loop0 E E' ⟨0#usize, nodes.len⟩ x.chunks nodes sums cu cv ⦃ s u v => u = cu ∧ v = cv ∧
      s.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin s.val[j]! (S (lo + j) + (U (lo + j)).mul (V (lo + j))) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := cast32 x.chunks (by rw [h.chunks]; omega)
  rw [h.chunks] at hk
  obtain ⟨n1, n2⟩ := nats_cell hn
  unfold check.products_loop0_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec A × alloc.vec.Vec B) => z.2.1 = cu ∧ z.2.2 = cv ∧
    z.1.val.length = 2 * K + 1 - 2 * lo ∧ ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K →
      IsCoin z.1.val[j]! (if j < k then S (lo + j) + (U (lo + j)).mul (V (lo + j)) else S (lo + j))) _ _ _ _ (by simp)
    ⟨rfl, rfl, l1, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨s, u, v⟩ hi e ⟨rfl, rfl, g1, g2⟩
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    dsimp only at *
    simp only [check.products_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index, Std.lift]
    step with vec_get nodes i (by omega) as ⟨c, hc⟩
    have ec : c.val = lo + i.val := hc ▸ n2 _ hi
    by_cases d : lo + i.val = K
    · rw [if_neg (by simp [hk, ec, d])]
      refine ⟨_, rfl, rfl, rfl, g1, fun j hj hK => ?_⟩
      have := g2 j hj hK
      simpa only [show j < i.val + 1 ↔ j < i.val by omega] using this
    · rw [if_pos (by simp [hk, ec, d])]
      step with vec_get s i (by omega) as ⟨a, ha⟩
      step with vec_get v i (by omega) as ⟨b, hb⟩
      step with vec_get u i (by omega) as ⟨b', hb'⟩
      step with hE.wide (hb' ▸ hu _ hi) as ⟨w, hw⟩
      step with hE'.times (hb ▸ hv _ hi) hw as ⟨m, hm⟩
      have g3 := g2 _ hi d
      rw [if_neg (lt_irrefl _), ← ha] at g3
      step with coin_plus g3 hm as ⟨t, ht⟩
      step with vec_set s i (by omega) as ⟨_, back, hback⟩
      refine ⟨_, rfl, rfl, rfl, by simp [hback, g1], fun j hj hK => ?_⟩
      rw [hback, get_set (by omega)]
      by_cases c : j = i.val
      · rw [if_pos c, if_pos (by omega), c, Ext.mul_comm']; exact ht
      · have := g2 j hj hK
        rw [if_neg c]
        simpa only [show j < i.val + 1 ↔ j < i.val by omega] using this
  · rintro it it' ⟨s, u, v⟩ e ⟨g0, g0', g1, g2⟩
    simp only [check.products_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, g0, g0', g1, fun j hj hK => ?_⟩
    have := g2 j hj hK
    rwa [if_pos (by simpa [n1] using hj)] at this
theorem products_spec (hE : Lawful E R) (hE' : Lawful E' R') (h : IsFold K lo len x) (u : Slice A) (v : Slice B) {U V : ℕ → Ext Fq}
    (lu : u.val.length = len) (lv : v.val.length = len) (hu : ∀ i < len, R u.val[i]! (U i)) (hv : ∀ i < len, R' v.val[i]! (V i))
    {a a' b b'} (ha : R a a') (hb : R' b b') : check.products E E' x u v (a, b) ⦃ o => Coins o.val (inners K lo len U V a' b') ⦄ := by
  have hn' := h.n
  have hle := h.entries_le
  unfold check.products check.products_loop0
  step with nodes_spec h as ⟨nodes, hn⟩
  step with column_new lawful_coin h as ⟨sums, s1, s2⟩
  step with column_new hE h as ⟨cu, u1, u2⟩
  step with column_new hE' h as ⟨cv, v1, v2⟩
  refine WP.spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec A × alloc.vec.Vec B) =>
    z.1.val.length = 2 * K + 1 - 2 * lo ∧ z.2.1.val.length = 2 * K + 1 - 2 * lo ∧ z.2.2.val.length = 2 * K + 1 - 2 * lo ∧
    ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin z.1.val[j]! (∑ p ∈ range k,
      (atNode K lo len U a' (.of ((lo + j : ℕ) : Fq)) p).mul (atNode K lo len V b' (.of ((lo + j : ℕ) : Fq)) p)))
    (fun s => s.val.length = 2 * K + 1 - 2 * lo ∧ ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin s.val[j]! (∑ p ∈ range (entries K lo len),
      (atNode K lo len U a' (.of ((lo + j : ℕ) : Fq)) p).mul (atNode K lo len V b' (.of ((lo + j : ℕ) : Fq)) p))) _ _ _ (by simp)
    ⟨s1, u1, v1, fun j hj _ => by simpa using s2 j hj⟩ ?_ ?_) fun s hs => at_shown_spec h s hs.1 (G := fun c : ℕ => ∑ p ∈ range (entries K lo len),
      (atNode K lo len U a' (.of (c : Fq)) p).mul (atNode K lo len V b' (.of (c : Fq)) p)) hs.2
  · rintro p it it' ⟨s, cu, cv⟩ hp e ⟨g1, g2, g3, g4⟩
    dsimp only at *
    simp only [check.products_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with read_spec hE h cu g2 u lu hu p (by omega) ha as ⟨c1, c1l, c1v⟩
    step with read_spec hE' h cv g3 v lv hv p (by omega) hb as ⟨d1, d1l, d1v⟩
    step with extend_spec hE h c1 c1l (f := fun c => chunk K len U a' c p.val) c1v as ⟨c2, c2l, c2v⟩
    step with extend_spec hE' h d1 d1l (f := fun c => chunk K len V b' c p.val) d1v as ⟨d2, d2l, d2v⟩
    step with add_products hE hE' h nodes hn s c2 d2 (S := fun c : ℕ => ∑ p ∈ range p.val,
      (atNode K lo len U a' (.of (c : Fq)) p).mul (atNode K lo len V b' (.of (c : Fq)) p))
      (U := fun c : ℕ => atNode K lo len U a' (.of (c : Fq)) p.val) (V := fun c : ℕ => atNode K lo len V b' (.of (c : Fq)) p.val)
      g1 c2l d2l g4 c2v d2v as ⟨s', c3, d3, e1, e2, k1, k2⟩
    subst e1 e2
    exact ⟨_, rfl, k1, c2l, d2l, fun j hj hK => by rw [sum_range_succ]; exact k2 j hj hK⟩
  · rintro it it' ⟨s, cu, cv⟩ e ⟨g1, -, -, g4⟩
    simp only [check.products_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1, hn' ▸ g4⟩
theorem weigh_column (hE : Lawful E R) (col : alloc.vec.Vec A) (w : Slice (extension.Ext 16#usize)) (n : Usize) {ρ} {f : ℕ → Ext Fq}
    (hn : n.val = K + 1 - lo) (lc : n.val ≤ col.val.length) (hc : ∀ i < K + 1 - lo, R col.val[i]! (f (lo + i)))
    (hw : Coins w.val (baseWeights K lo ρ)) : check.at_coin_loop0_loop0 E ⟨0#usize, n⟩ w col (extension.Ext.ZERO 16#usize) ⦃ c s =>
      c = col ∧ IsCoin s (interp lo (K + 1 - lo) f ρ) ⦄ := by
  rw [baseWeights_eq] at hw
  have lw : w.val.length = K + 1 - lo := by simpa using hw.length
  unfold check.at_coin_loop0_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec A × extension.Ext 16#usize) => z.1 = col ∧
    IsCoin z.2 (∑ b ∈ range k, (f (lo + b)).mul (nodeWeight lo (K + 1 - lo) (lo + b) ρ))) _ _ _ _ (by simp)
    ⟨rfl, by simpa using coin_zero⟩ ?_ ?_
  · rintro i it it' ⟨c, s⟩ hi e ⟨rfl, g⟩
    dsimp only at *
    simp only [check.at_coin_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get c i (by omega) as ⟨t, ht⟩
    step with slice_get w i (by omega) as ⟨l, hl⟩
    have k := hw.getD (i := i.val) (by omega)
    rw [← hl, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at k
    step with hE.times (ht ▸ hc _ (by omega)) k as ⟨m, hm⟩
    step with coin_plus g hm as ⟨s', hs⟩
    exact ⟨_, rfl, rfl, by rwa [sum_range_succ]⟩
  · rintro it it' ⟨c, s⟩ e ⟨g0, g⟩
    simp only [check.at_coin_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g0, by rw [interp_range]; rwa [hn] at g⟩
theorem at_coin_spec (hE : Lawful E R) (h : IsFold K lo len x) (v : Slice A) {V : ℕ → Ext Fq} (lv : v.val.length = len)
    (hv : ∀ i < len, R v.val[i]! (V i)) (w : Slice (extension.Ext 16#usize)) {ρ} (hw : Coins w.val (baseWeights K lo ρ)) {a a'}
    (ha : R a a') : check.at_coin E x v w a ⦃ o => Coins o.val (atCoin K lo len V a' ρ) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hn' := h.n
  have hle := h.entries_le
  have b := (nats_cell h.base).1
  unfold check.at_coin check.at_coin_loop0
  step with column_new hE h as ⟨col, c1, c2⟩
  refine index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec A) => z.2.val.length = 2 * K + 1 - 2 * lo ∧
    Coins z.1.val ((List.range k).map (atNode K lo len V a' ρ))) _ _ _ _ (by simp)
    ⟨c1, by simp [alloc.vec.Vec.with_capacity, Coins]⟩ ?_ ?_
  · rintro p it it' ⟨o, c⟩ hp e ⟨g1, g2⟩
    dsimp only at *
    have lo' : o.val.length = p.val := by simpa using g2.length
    simp only [check.at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with read_spec hE h c g1 v lv hv p (by omega) ha as ⟨d, dl, dv⟩
    step with weigh_column hE d w x.base.len (f := fun c => chunk K len V a' c p.val) (by simpa using b) (by simp; omega) dv hw
      as ⟨d', s, ed, hs⟩
    subst ed
    step as ⟨o', ho⟩
    exact ⟨_, rfl, dl, by rw [ho, List.range_succ, List.map_append]; exact g2.push hs⟩
  · rintro it it' ⟨o, c⟩ e ⟨-, g⟩
    simp only [check.at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [atCoin, ← hn']⟩
end

theorem shown_returns (h : IsFold K lo len x) : x.shown ⦃ _ => True ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have b := (nats_cell h.base).1
  have e := (nats_cell h.extra).1
  unfold check.Fold.shown check.Fold.shown_loop0 check.Fold.shown_loop1
  refine WP.spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length ≤ k) (fun o => o.val.length ≤ 17) _ _ _ (by simp)
    (by simp) ?_ ?_) fun o ho => index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length ≤ 17 + k) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' o hi e' g
    have hi : i.val < x.base.val.length := by simpa using hi
    simp only [check.Fold.shown_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, Std.lift]
    step as ⟨u, hu⟩
    split
    · step as ⟨u', hu'⟩
      step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho]; omega⟩
    · exact ⟨_, rfl, by omega⟩
  · intro it it' o e' g
    simp only [check.Fold.shown_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by simp at g; omega⟩
  · intro i it it' o hi e' g
    have hi : i.val < x.extra.val.length := by simpa using hi
    simp only [check.Fold.shown_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step as ⟨u, hu⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, by simp [ho]; omega⟩
  · intro it it' o e' g
    simp only [check.Fold.shown_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, trivial⟩
omit [Wide] in
theorem shownNodes_length (h1 : 1 ≤ K) (h3 : lo ≤ 1) : (shownNodes K lo).length = 2 * K - 2 * lo := by
  rw [shownNodes, show 2 * K + 1 - 2 * lo = (K - lo) + (1 + (K - lo)) by omega, ← List.range'_append_1, ← List.range'_append_1,
    List.filter_append, List.filter_append, List.filter_eq_self.2 (by simp; omega), List.filter_eq_self (l := List.range' _ (K - lo)).2 (by simp; omega)]
  simp [show lo + (K - lo) = K by omega]; omega
theorem claim_spec (h : IsFold K lo len x) (H : Slice (extension.Ext 16#usize)) {H' z z' r ρ} (hH : Coins H.val H')
    (lH : H'.length = (shownNodes K lo).length) (hz : IsCoin z z') (hr : IsCoin r ρ) :
    check.claim_at_coin x H z r ⦃ c => IsCoin c (claimAt K lo H' z' ρ) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := cast32 x.chunks (by rw [h.chunks]; omega)
  rw [h.chunks] at hk
  rw [shownNodes_length h1 h3] at lH
  have lH' := hH.length
  set Hs : ℕ → Ext Fq := fun c => H'.getD (if c < K then c - lo else c - lo - 1) 0 with hHs
  unfold check.claim_at_coin check.claim_at_coin_loop0 check.claim_at_coin_loop1 check.claim_at_coin_loop2
  step with nodes_spec h as ⟨nodes, hn⟩
  obtain ⟨n1, n2⟩ := nats_cell hn
  step with shown_returns h
  refine WP.spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (extension.Ext 16#usize) × Usize × extension.Ext 16#usize) =>
    s.1.val.length = k ∧ (∀ j < k, lo + j ≠ K → IsCoin s.1.val[j]! (Hs (lo + j))) ∧ s.2.1.val = (if lo + k ≤ K then k else k - 1) ∧
      IsCoin s.2.2 (z' - ∑ c ∈ Ico 1 (min K (lo + k)), Hs c))
    (fun s => s.1 = x ∧ s.2.1.val.length = 2 * K + 1 - 2 * lo ∧ (∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin s.2.1.val[j]! (Hs (lo + j))) ∧
      IsCoin s.2.2 (z' - ∑ c ∈ Ico 1 K, Hs c)) _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp, by simp, by rw [Ico_eq_empty (by simp; omega)]; simpa using hz⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, a, rest⟩ hi e ⟨g1, g2, g3, g4⟩
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    dsimp only at *
    have keep (t) (o') (ho : alloc.vec.Vec.val o' = o.val ++ [t]) (ht : lo + i.val ≠ K → IsCoin t (Hs (lo + i.val))) :
        o'.val.length = i.val + 1 ∧ ∀ j < i.val + 1, lo + j ≠ K → IsCoin o'.val[j]! (Hs (lo + j)) := by
      refine ⟨by simp [ho, g1], fun j hj hK => ?_⟩
      rw [ho]
      by_cases c : j < i.val
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega)]
        exact g2 j c hK
      · obtain rfl : j = o.val.length := by omega
        rw [getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, g1]
        exact ht (g1 ▸ hK)
    simp only [check.claim_at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, Std.lift]
    step with vec_get nodes i (by omega) as ⟨c, hc⟩
    have ec : c.val = lo + i.val := hc ▸ n2 _ hi
    by_cases d : lo + i.val = K
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [hk, ec, d]))]
      step as ⟨o', ho⟩
      obtain ⟨k1, k2⟩ := keep _ o' ho fun c => absurd d c
      refine ⟨_, rfl, k1, k2, by dsimp only; rw [g3, if_pos (by omega), if_neg (by omega)]; omega, ?_⟩
      rwa [show min K (lo + (i.val + 1)) = min K (lo + i.val) by omega]
    · rw [if_neg fun e => d (by rw [← ec, e, hk])]
      have ea : a.val = if lo + i.val < K then lo + i.val - lo else lo + i.val - lo - 1 := by
        rw [g3]; split_ifs <;> omega
      have la : a.val < H.val.length := by rw [ea]; split_ifs <;> omega
      have ha : IsCoin H.val[a.val]! (Hs (lo + i.val)) := by simpa only [hHs, ← ea] using hH.getD la
      step with slice_get H a la as ⟨t, ht⟩
      step as ⟨o', ho⟩
      obtain ⟨k1, k2⟩ := keep _ o' ho fun _ => ht ▸ ha
      step with vec_get nodes i (by omega) as ⟨c', hc'⟩
      obtain rfl : c' = c := hc'.trans hc.symm
      have next (a' : Usize) (h' : a'.val = a.val + 1) : a'.val = if lo + (i.val + 1) ≤ K then i.val + 1 else i.val + 1 - 1 := by
        rw [h', g3]; split_ifs <;> omega
      split
      · rename_i d1
        have d1 : 1 ≤ lo + i.val := by rw [← ec]; exact d1
        simp only [bind_assoc_eq]
        step with vec_get nodes i (by omega) as ⟨c'', hc''⟩
        obtain rfl : c'' = c' := hc''.trans hc.symm
        split
        · rename_i d2
          have d2 : lo + i.val < K := by rw [← ec, ← hk]; exact d2
          simp only [bind_assoc_eq]
          step with slice_get H a la as ⟨t', ht'⟩
          step with coin_minus g4 (ht' ▸ ha) as ⟨m, hm⟩
          step as ⟨a', ha'⟩
          refine ⟨_, rfl, k1, k2, next a' ha', ?_⟩
          have hm : IsCoin m (z' - ∑ c ∈ Ico 1 (min K (lo + i.val)), Hs c - Hs (lo + i.val)) := hm
          rw [show min K (lo + i.val) = lo + i.val by omega, sub_sub, ← sum_Ico_succ_top (a := 1) (b := lo + i.val) (by omega)] at hm
          rwa [show min K (lo + (i.val + 1)) = lo + i.val + 1 by omega]
        · rename_i d2
          have d2 : ¬ lo + i.val < K := by rw [← ec, ← hk]; exact d2
          simp only [bind_tc_ok, Std.uncurry_apply_pair]
          step as ⟨a', ha'⟩
          exact ⟨_, rfl, k1, k2, next a' ha', by rwa [show min K (lo + (i.val + 1)) = min K (lo + i.val) by omega]⟩
      · rename_i d1
        have d1 : ¬ 1 ≤ lo + i.val := by rw [← ec]; exact d1
        simp only [bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨a', ha'⟩
        refine ⟨_, rfl, k1, k2, next a' ha', ?_⟩
        rw [Ico_eq_empty (by omega)] at g4 ⊢
        exact g4
  · rintro it it' ⟨o, a, rest⟩ e ⟨g1, g2, -, g4⟩
    simp only [check.claim_at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have : nodes.len.val = 2 * K + 1 - 2 * lo := by simpa using n1
    rw [this] at g1 g2 g4
    exact ⟨_, rfl, rfl, g1, g2, by rwa [min_eq_left (by omega)] at g4⟩
  rintro ⟨x', vals, rest⟩ ⟨rfl, v1, v2, v3⟩
  dsimp only at v1 v2 v3
  simp only [Std.uncurry_apply_pair]
  set Hv : ℕ → Ext Fq := fun c => if c = K then z' - ∑ c' ∈ Ico 1 K, Hs c' else Hs c with hHv
  refine WP.spec_bind (index_loop _ (fun k (o : alloc.vec.Vec (extension.Ext 16#usize)) => o.val.length = 2 * K + 1 - 2 * lo ∧
    ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K ∨ j < k → IsCoin o.val[j]! (Hv (lo + j)))
    (fun o => o.val.length = 2 * K + 1 - 2 * lo ∧ ∀ j < 2 * K + 1 - 2 * lo, IsCoin o.val[j]! (Hv (lo + j))) _ _ _ (by simp)
    ⟨v1, fun j hj c => by
      have c : lo + j ≠ K := by simpa using c
      simpa only [hHv, if_neg c] using v2 j hj c⟩ ?_ ?_) fun o ho => ?_
  · rintro i it it' o hi e ⟨g1, g2⟩
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    simp only [check.claim_at_coin_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index, Std.lift]
    step with vec_get nodes i (by omega) as ⟨c, hc⟩
    have ec : c.val = lo + i.val := hc ▸ n2 _ hi
    by_cases d : lo + i.val = K
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [hk, ec, d]))]
      step with vec_set o i (by omega) as ⟨_, back, hb⟩
      refine ⟨_, rfl, by simp [hb, g1], fun j hj c => ?_⟩
      rw [hb, get_set (by omega)]
      split_ifs with f
      · simpa only [hHv, f, if_pos d] using v3
      · exact g2 j hj (by omega)
    · rw [if_neg fun e => d (by rw [← ec, e, hk])]
      exact ⟨_, rfl, g1, fun j hj c => g2 j hj (by omega)⟩
  · rintro it it' o e ⟨g1, g2⟩
    simp only [check.claim_at_coin_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1, fun j hj => g2 j hj (.inr (by simpa [n1] using hj))⟩
  step with lagrange_spec nodes.deref (by simpa using hn) (by omega) hr as ⟨w, hw⟩
  have lw : w.val.length = 2 * K + 1 - 2 * lo := by simpa using hw.length
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 16#usize) => IsCoin s (∑ b ∈ range k,
    (Hv (lo + b)).mul (nodeWeight lo (2 * K + 1 - 2 * lo) (lo + b) ρ))) (fun s => IsCoin s (claimAt K lo H' z' ρ)) _ _ _ (by simp)
    (by simpa using coin_zero) ?_ ?_) fun s hs => ?_
  · rintro i it it' s hi e g
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    simp only [check.claim_at_coin_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get o i (by omega) as ⟨t, ht⟩
    step with vec_get w i (by omega) as ⟨l, hl⟩
    have k := hw.getD (i := i.val) (by omega)
    rw [← hl, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at k
    step with coin_times (ht ▸ ho.2 _ hi) k as ⟨m, hm⟩
    step with coin_plus g hm as ⟨s', hs⟩
    exact ⟨_, rfl, by rwa [sum_range_succ]⟩
  · rintro it it' s e g
    simp only [check.claim_at_coin_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [show nodes.len.val = 2 * K + 1 - 2 * lo by simpa using n1, ← interp_range lo _ Hv] at g
    exact g
  · rw [wipe_any (fun _ => rfl)]
    simpa using hs
theorem folds : Folds := fun _ _ _ => ⟨fun k n m => fold_new k n m, fun _ h _ _ hr => ⟨on_node_spec h hr, base_weights_spec h hr,
  fun H _ _ _ hH lH hz => claim_spec h H hH lH hz hr, fun u _ _ _ hu lu ha =>
    ⟨fun w hw => at_coin_spec lawful_coin h u (hu.length.trans lu) (fun _ hi => hu.getD (by rw [hu.length, lu]; exact hi)) w hw ha,
    fun v _ _ _ hv lv hb => products_spec lawful_coin lawful_coin h u v (hu.length.trans lu) (hv.length.trans lv)
      (fun _ hi => hu.getD (by rw [hu.length, lu]; exact hi)) (fun _ hi => hv.getD (by rw [hv.length, lv]; exact hi)) ha hb⟩⟩⟩
end Refine.GyreHelpedBatch
