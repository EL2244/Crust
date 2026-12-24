import Refine.GyreHelpedBatch.Proof.CheckProducts
/-! # The first fold, read from the log -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

/-- Where show `t` starts among the pairs. -/
def startOf (l : List (Show Fq × Fq)) (t : ℕ) : ℕ := ((l.take t).map (·.1.pairs.length)).sum
theorem startOf_mono (l : List (Show Fq × Fq)) {s t : ℕ} (h : s ≤ t) : startOf l s ≤ startOf l t :=
  ((List.take_prefix_take_left h).sublist.map _).sum_le_sum (by simp)
theorem startOf_length (l : List (Show Fq × Fq)) : startOf l l.length = pairsOf l := by simp [startOf, pairsOf]
theorem joined_get (c : ℕ → Ext Fq) : ∀ (l : List (Show Fq × Fq)) (s i : ℕ), startOf l s ≤ i → i < startOf l (s + 1) →
    (l.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten.getD i 0 =
      (c s).scale ((l.flatMap fun x => x.1.pairs.map (·.1)).getD i 0)
  | [], _, _, _, h => by simp [startOf] at h
  | x :: l, 0, i, _, h => by
    have h : i < x.1.pairs.length := by simpa [startOf] using h
    simp [List.mapIdx_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  | x :: l, s + 1, i, h1, h2 => by
    have e (t : ℕ) : startOf (x :: l) (t + 1) = x.1.pairs.length + startOf l t := by simp [startOf]
    rw [e] at h1 h2
    have := joined_get (fun t => c (t + 1)) l s (i - x.1.pairs.length) (by omega) (by omega)
    rw [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simpa using this
theorem joined_length (c : ℕ → Ext Fq) : ∀ l : List (Show Fq × Fq),
    (l.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten.length = pairsOf l
  | [] => rfl
  | x :: l => by
    have := joined_length (fun t => c (t + 1)) l
    rw [List.mapIdx_cons, List.flatten_cons, List.length_append, this]; simp [pairsOf]
theorem lefts_length (l) (γ) : (lefts l γ).length = pairsOf l := joined_length (fun t => γ.pow (t + 1)) l
theorem rights_eq (l : List (Show Fq × Fq)) : rights l = (l.flatMap fun x => x.1.pairs.map (·.2)).map Ext.of := by
  simp [rights, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem sum_mapIdx' {A M : Type} [AddCommMonoid M] (d : A) : ∀ (l : List A) (f : ℕ → A → M),
    (l.mapIdx f).sum = ∑ t ∈ range l.length, f t (l.getD t d)
  | [], _ => by simp
  | a :: l, f => by simp [List.mapIdx_cons, sum_range_succ', sum_mapIdx' d l, add_comm]

variable [Wide] {x : check.Log} {l : List (Show Fq × Fq)} {c : extension.Ext 16#usize} {γ : Ext Fq}
omit [Wide] in
theorem IsLog.base (h : IsLog x l) {i : ℕ} (hi : i < pairsOf l) : IsBase x.ys.val[i]! ((rights l).getD i 0) := by
  have := h.ys.length
  have := h.lengths.2.1
  refine ⟨_, h.ys.getD (by omega), ?_⟩
  rw [rights_eq, List.getD_eq_getElem _ _ (by simp only [List.length_map]; omega), List.getElem_map, List.getD_eq_getElem]
theorem first_total_spec (h : IsLog x l) (hc : IsCoin c γ) : check.first_total x c ⦃ z => IsCoin z (total l γ) ⦄ := by
  obtain ⟨-, -, -, l4, l5⟩ := h.lengths
  simp only [check.first_total, check.Log.shows, check.first_total_loop, bind_tc_ok]
  refine index_loop _ (fun k (s : extension.Ext 16#usize × extension.Ext 16#usize) => IsCoin s.2 (γ.pow (k + 1)) ∧
    IsCoin s.1 (∑ t ∈ range k, (γ.pow (t + 1)).scale ((l.getD t (⟨[], 0⟩, 0)).2 - (l.getD t (⟨[], 0⟩, 0)).1.lin))) _ _ _ _ (by simp)
    ⟨by rwa [show γ.pow ((0#usize).val + 1) = γ from Ext.ev_injective (by simp)], by simpa using coin_zero⟩ ?_ ?_
  · rintro t it it' ⟨z, p⟩ ht e ⟨g1, g2⟩
    have ht : t.val < l.length := by simpa [l4] using ht
    dsimp only at g1 g2
    simp only [check.first_total_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get x.res t (by omega) as ⟨a, ha⟩
    step with vec_get x.lin t (by omega) as ⟨b, hb⟩
    have k1 : Is a (l.getD t.val (⟨[], 0⟩, 0)).2 := by
      have := h.res.get (i := t.val) (by simpa using ht)
      rw [List.getD_eq_getElem _ _ ht, ha]; simpa using this
    have k2 : Is b (l.getD t.val (⟨[], 0⟩, 0)).1.lin := by
      have := h.lin.get (i := t.val) (by simpa using ht)
      rw [List.getD_eq_getElem _ _ ht, hb]; simpa using this
    step with sub_is k1 k2 as ⟨d, hd⟩
    step with coin_scale g1 hd as ⟨m, hm⟩
    step with coin_plus g2 hm as ⟨z', hz⟩
    step with coin_times g1 hc as ⟨p', hp⟩
    exact ⟨_, rfl, hp, by rwa [sum_range_succ]⟩
  · rintro it it' ⟨z, p⟩ e ⟨-, g⟩
    simp only [check.first_total_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [show x.lin.len.val = l.length by simpa using l4] at g
    rwa [total, sum_mapIdx' (⟨[], 0⟩, 0)]

/-- The walk stands at a show that starts at `i` or before. -/
def Walks (l : List (Show Fq × Fq)) (γ : Ext Fq) (w : check.Walk) (i : ℕ) : Prop :=
  IsCoin w.gamma γ ∧ IsCoin w.power (γ.pow (w.show.val + 1)) ∧ startOf l w.show.val ≤ i ∧ w.show.val ≤ l.length - 1
omit [Wide] in
theorem Walks.mono {w i j} (h : Walks l γ w i) (hij : i ≤ j) : Walks l γ w j := ⟨h.1, h.2.1, h.2.2.1.trans hij, h.2.2.2⟩
omit [Wide] in
theorem walk_new (hc : IsCoin c γ) : check.Walk.new c ⦃ w => Walks l γ w 0 ⦄ := by
  simp only [check.Walk.new, WP.spec_ok]
  exact ⟨hc, by rwa [show γ.pow ((0#usize).val + 1) = γ from Ext.ev_injective (by simp)], by simp [startOf], by simp⟩
theorem left_spec (h : IsLog x l) (h1 : l.length ≤ 2 ^ 24) {w} (i : Usize) (hw : Walks l γ w i.val) :
    check.Walk.left w x i ⦃ e w' => IsCoin e ((lefts l γ).getD i.val 0) ∧ Walks l γ w' i.val ⦄ := by
  have := Wide.max
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have cell (t : ℕ) (ht : t < l.length) : x.starts.val[t]!.val = startOf l t := by
    have := congrArg (·[t]?) h.starts
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (l3 ▸ ht : t < x.starts.val.length), Option.map_some,
      List.getElem?_range ht, Option.some.injEq] at this
    rw [getElem!_pos _ t (l3 ▸ ht), this]; rfl
  simp only [check.Walk.left, check.Log.pairs, bind_tc_ok]
  split
  · rename_i d
    have d : pairsOf l ≤ i.val := by simpa [l1] using d
    simp only [WP.spec_ok]
    exact ⟨by rw [List.getD_eq_default _ _ (by rwa [lefts_length])]; exact coin_zero, hw⟩
  rename_i d
  have d : i.val < pairsOf l := by simpa [l1] using d
  have walk : check.Walk.left_loop w x i ⦃ s p g x' => x' = x ∧ Walks l γ ⟨s, p, g⟩ i.val ∧ i.val < startOf l (s.val + 1) ⦄ := by
    unfold check.Walk.left_loop
    refine loop.spec_decr_nat (fun w => l.length - w.show.val) (fun w => Walks l γ w i.val) _ _ _ ?_ hw
    rintro w ⟨g1, g2, g3, g4⟩
    have : w.show.val ≤ 2 ^ 24 := by omega
    simp only [check.Walk.left_loop.body, check.Log.shows, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨a, ha⟩
    split
    · rename_i c
      have c : w.show.val + 1 < l.length := by rw [← ha, ← l4]; simpa using c
      step as ⟨b, hb⟩
      step with vec_get x.starts b (by omega) as ⟨s, hs⟩
      have es : s.val = startOf l (w.show.val + 1) := by rw [hs, hb]; exact cell _ c
      split
      · rename_i c'
        step as ⟨n, hn⟩
        step with coin_times g2 g1 as ⟨p, hp⟩
        exact ⟨⟨g1, by dsimp only; rwa [hn], by dsimp only; rw [hn, ← es]; exact c', by dsimp only; omega⟩, by omega⟩
      · rename_i c'
        simp only [WP.spec_ok]
        exact ⟨trivial, ⟨g1, g2, g3, g4⟩, by rw [← es]; exact Nat.lt_of_not_le c'⟩
    · rename_i c
      have c : l.length ≤ w.show.val + 1 := by rw [← ha, ← l4]; simpa using c
      simp only [WP.spec_ok]
      exact ⟨trivial, ⟨g1, g2, g3, g4⟩, d.trans_le (startOf_length l ▸ startOf_mono l c)⟩
  step with walk as ⟨s, p, g, x', ex, k1, k2⟩
  subst ex
  step with vec_get x'.xs i (by omega) as ⟨a, ha⟩
  step with coin_scale k1.2.1 (ha ▸ h.xs.getD (by omega)) as ⟨e, he⟩
  exact ⟨by rwa [lefts, joined_get (fun t => γ.pow (t + 1)) l s.val i.val k1.2.2.1 k2], k1⟩
theorem first_left_spec (h : IsLog x l) (h1 : l.length ≤ 2 ^ 24) (h2 : pairsOf l ≤ 2 ^ 28) (hc : IsCoin c γ) :
    check.first_left x c ⦃ u => Coins u.val (lefts l γ) ⦄ := by
  have := Wide.max
  have l1 := h.lengths.1
  simp only [check.first_left, check.Log.pairs, check.first_left_loop, bind_tc_ok]
  step with walk_new (l := l) hc as ⟨w, hw⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec (extension.Ext 16#usize) × check.Walk) => Walks l γ s.2 k ∧
    Coins s.1.val ((List.range k).map ((lefts l γ).getD · 0))) _ _ _ _ (by simp) ⟨hw, by simp [alloc.vec.Vec.with_capacity, Coins]⟩ ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨g1, g2⟩
    have hi : i.val < pairsOf l := by simpa [l1] using hi
    dsimp only at g1 g2
    have : o.val.length = i.val := by simpa using g2.length
    simp only [check.first_left_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with left_spec h h1 i g1 as ⟨a, w', k1, k2⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, k2.mono (by omega), by rw [ho, List.range_succ, List.map_append]; exact g2.push k1⟩
  · rintro it it' ⟨o, w⟩ e ⟨-, g⟩
    simp only [check.first_left_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [show x.xs.len.val = (lefts l γ).length by simpa [lefts_length] using l1] at g
    convert g using 1
    exact List.ext_getElem (by simp) fun i a b => by simp [a]
variable {K len : ℕ} {f : check.Fold}
theorem first_column_spec (h : IsLog x l) (h1 : l.length ≤ 2 ^ 24) (hf : IsFold K 1 (pairsOf l) f) (p : Usize) (hp : p.val ≤ 2 ^ 28) {w}
    (hw : Walks l γ w (p.val * K)) (col : alloc.vec.Vec (extension.Ext 16#usize)) (lc : col.val.length = 2 * K + 1 - 2 * 1) :
    check.first_column x f p w col ⦃ w' c => Walks l γ w' ((p.val + 1) * K) ∧ c.val.length = 2 * K + 1 - 2 * 1 ∧
      ∀ i < K + 1 - 1, IsCoin c.val[i]! (chunk K (pairsOf l) ((lefts l γ).getD · 0) 0 (1 + i) p.val) ⦄ := by
  have := Wide.max
  obtain ⟨k1, k2, -, -⟩ := hf.range
  have hk := hf.chunks
  have : p.val * f.chunks.val ≤ 2 ^ 28 * 16 := Nat.mul_le_mul hp (by omega)
  unfold check.first_column check.first_column_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (s : check.Walk × alloc.vec.Vec (extension.Ext 16#usize)) => 1 ≤ k ∧ Walks l γ s.1 (p.val * K + k - 1) ∧
    s.2.val.length = 2 * K + 1 - 2 * 1 ∧ ∀ i < k - 1, IsCoin s.2.val[i]! (chunk K (pairsOf l) ((lefts l γ).getD · 0) 0 (1 + i) p.val))
    _ _ _ _ (by simp; omega) ⟨by simp, by simpa using hw, lc, by simp⟩ ?_ ?_
  · rintro j it it' ⟨w, s⟩ hj e ⟨g0, g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [check.first_column_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e4 : i3.val = p.val * K + j.val - 1 := by rw [e3, e2, e1, hk]
    step with left_spec h h1 i3 (e4 ▸ g1) as ⟨a, w', ka, kw⟩
    step as ⟨i4, e5⟩
    step with vec_set s i4 (by omega) as ⟨_, back, hb⟩
    refine ⟨_, rfl, by omega, kw.mono (by omega), by simp [hb, g2], fun n hn => ?_⟩
    rw [hb, get_set (by omega)]
    split_ifs with d
    · rw [chunk, if_neg (show ¬ 1 + n = 0 by omega), show p.val * K + (1 + n) - 1 = i3.val by omega]
      split_ifs with d'
      · exact ka
      · rwa [List.getD_eq_default _ _ (by rw [lefts_length]; omega)] at ka
    · exact g3 n (by omega)
  · rintro it it' ⟨w, s⟩ e ⟨-, g1, g2, g3⟩
    simp only [check.first_column_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hn, hk] at g1 g3
    exact ⟨_, rfl, g1.mono (by rw [add_mul]; omega), g2, g3⟩
theorem first_at_coin_spec (h : IsLog x l) (h1 : l.length ≤ 2 ^ 24) (hf : IsFold K 1 (pairsOf l) f) (hc : IsCoin c γ)
    (w : Slice (extension.Ext 16#usize)) {ρ} (hw : Coins w.val (baseWeights K 1 ρ)) :
    check.first_at_coin f x c w ⦃ o => Coins o.val (atCoin K 1 (pairsOf l) ((lefts l γ).getD · 0) 0 ρ) ⦄ := by
  have := Wide.max
  obtain ⟨k1, k2, -, -⟩ := hf.range
  have hk := hf.chunks
  have hn' := hf.n
  have hle := hf.entries_le
  unfold check.first_at_coin check.first_at_coin_loop0
  step with walk_new (l := l) hc as ⟨wk, hwk⟩
  step with column_new lawful_coin hf as ⟨col, c1, c2⟩
  refine index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × check.Walk × alloc.vec.Vec (extension.Ext 16#usize)) =>
    Walks l γ z.2.1 (k * K) ∧ z.2.2.val.length = 2 * K + 1 - 2 * 1 ∧
    Coins z.1.val ((List.range k).map (atNode K 1 (pairsOf l) ((lefts l γ).getD · 0) 0 ρ))) _ _ _ _ (by simp)
    ⟨by simpa using hwk, c1, by simp [alloc.vec.Vec.with_capacity, Coins]⟩ ?_ ?_
  · rintro p it it' ⟨o, wk, col⟩ hp e ⟨g0, g1, g2⟩
    dsimp only at g0 g1 g2
    have lo' : o.val.length = p.val := by simpa using g2.length
    simp only [check.first_at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with first_column_spec h h1 hf p (by omega) g0 col g1 as ⟨wk', d, dw, dl, dv⟩
    have same : check.first_at_coin_loop0_loop0 ⟨0#usize, f.chunks⟩ w d (extension.Ext.ZERO 16#usize) =
      check.at_coin_loop0_loop0 extension.Ext16.Insts.Gyre_helpedCheckEntry ⟨0#usize, f.chunks⟩ w d (extension.Ext.ZERO 16#usize) := rfl
    rw [same]
    step with weigh_column lawful_coin d w f.chunks (f := fun c => chunk K (pairsOf l) ((lefts l γ).getD · 0) 0 c p.val) (by omega)
      (by omega) dv hw as ⟨d', s, ed, hs⟩
    subst ed
    step as ⟨o', ho⟩
    exact ⟨_, rfl, dw, dl, by rw [ho, List.range_succ, List.map_append]; exact g2.push hs⟩
  · rintro it it' ⟨o, wk, col⟩ e ⟨-, -, g⟩
    simp only [check.first_at_coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [atCoin, ← hn']⟩
theorem add_scaled {lo len : ℕ} {x : check.Fold} (h : IsFold K lo len x) (nodes : alloc.vec.Vec U32)
    (hn : nats nodes.val = List.range' lo (2 * K + 1 - 2 * lo)) (sums : alloc.vec.Vec (extension.Ext 16#usize)) (cu : alloc.vec.Vec (extension.Ext 16#usize))
    (cv : alloc.vec.Vec U32) {S U V : ℕ → Ext Fq} (l1 : sums.val.length = 2 * K + 1 - 2 * lo) (l2 : cu.val.length = 2 * K + 1 - 2 * lo)
    (l3 : cv.val.length = 2 * K + 1 - 2 * lo) (hs : ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin sums.val[j]! (S (lo + j)))
    (hu : ∀ j < 2 * K + 1 - 2 * lo, IsCoin cu.val[j]! (U (lo + j))) (hv : ∀ j < 2 * K + 1 - 2 * lo, IsBase cv.val[j]! (V (lo + j))) :
    check.first_products_loop0_loop0 ⟨0#usize, nodes.len⟩ x.chunks nodes sums cu cv ⦃ s u v => u = cu ∧ v = cv ∧
      s.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin s.val[j]! (S (lo + j) + (U (lo + j)).mul (V (lo + j))) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := cast32 x.chunks (by rw [h.chunks]; omega)
  rw [h.chunks] at hk
  obtain ⟨n1, n2⟩ := nats_cell hn
  unfold check.first_products_loop0_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec U32) => z.2.1 = cu ∧ z.2.2 = cv ∧
    z.1.val.length = 2 * K + 1 - 2 * lo ∧ ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K →
      IsCoin z.1.val[j]! (if j < k then S (lo + j) + (U (lo + j)).mul (V (lo + j)) else S (lo + j))) _ _ _ _ (by simp)
    ⟨rfl, rfl, l1, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨s, u, v⟩ hi e ⟨rfl, rfl, g1, g2⟩
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    dsimp only at *
    simp only [check.first_products_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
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
      step with vec_get u i (by omega) as ⟨b', hb'⟩
      step with vec_get v i (by omega) as ⟨b, hb⟩
      refine WP.spec_bind (lawful_word.times (hb ▸ hv _ hi) (hb' ▸ hu _ hi)) fun m hm => ?_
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
    simp only [check.first_products_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, g0, g0', g1, fun j hj hK => ?_⟩
    have := g2 j hj hK
    rwa [if_pos (by simpa [n1] using hj)] at this
theorem first_products_spec (h : IsLog x l) (h1 : l.length ≤ 2 ^ 24) (hf : IsFold K 1 (pairsOf l) f) (hc : IsCoin c γ) :
    check.first_products f x c ⦃ o => Coins o.val (inners K 1 (pairsOf l) ((lefts l γ).getD · 0) ((rights l).getD · 0) 0 0) ⦄ := by
  have hn' := hf.n
  have hle := hf.entries_le
  set U : ℕ → Ext Fq := ((lefts l γ).getD · 0)
  set V : ℕ → Ext Fq := ((rights l).getD · 0)
  unfold check.first_products check.first_products_loop0
  step with nodes_spec hf as ⟨nodes, hn⟩
  step with column_new lawful_coin hf as ⟨sums, s1, s2⟩
  step with column_new lawful_coin hf as ⟨cu, u1, u2⟩
  step with column_new lawful_word hf as ⟨cv, v1, v2⟩
  step with walk_new (l := l) hc as ⟨wk, hwk⟩
  refine WP.spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (extension.Ext 16#usize) × alloc.vec.Vec (extension.Ext 16#usize) ×
      alloc.vec.Vec U32 × check.Walk) => Walks l γ z.2.2.2 (k * K) ∧
    z.1.val.length = 2 * K + 1 - 2 * 1 ∧ z.2.1.val.length = 2 * K + 1 - 2 * 1 ∧ z.2.2.1.val.length = 2 * K + 1 - 2 * 1 ∧
    ∀ j < 2 * K + 1 - 2 * 1, 1 + j ≠ K → IsCoin z.1.val[j]! (∑ p ∈ range k,
      (atNode K 1 (pairsOf l) U 0 (.of ((1 + j : ℕ) : Fq)) p).mul (atNode K 1 (pairsOf l) V 0 (.of ((1 + j : ℕ) : Fq)) p)))
    (fun s => s.val.length = 2 * K + 1 - 2 * 1 ∧ ∀ j < 2 * K + 1 - 2 * 1, 1 + j ≠ K → IsCoin s.val[j]!
      (∑ p ∈ range (entries K 1 (pairsOf l)),
      (atNode K 1 (pairsOf l) U 0 (.of ((1 + j : ℕ) : Fq)) p).mul (atNode K 1 (pairsOf l) V 0 (.of ((1 + j : ℕ) : Fq)) p))) _ _ _ (by simp)
    ⟨by simpa using hwk, s1, u1, v1, fun j hj _ => by simpa using s2 j hj⟩ ?_ ?_) fun s hs => at_shown_spec hf s hs.1
      (G := fun c : ℕ => ∑ p ∈ range (entries K 1 (pairsOf l)),
      (atNode K 1 (pairsOf l) U 0 (.of (c : Fq)) p).mul (atNode K 1 (pairsOf l) V 0 (.of (c : Fq)) p)) hs.2
  · rintro p it it' ⟨s, cu, cv, wk⟩ hp e ⟨g0, g1, g2, g3, g4⟩
    dsimp only at g0 g1 g2 g3 g4
    simp only [check.first_products_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with first_column_spec h h1 hf p (by omega) g0 cu g2 as ⟨wk', c1, cw, c1l, c1v⟩
    step with read_spec lawful_word hf cv g3 x.ys.deref (w := V) (by simpa using h.lengths.2.1) (fun i hi => by rw [deref_val]; exact h.base hi) p
      (by omega) isBase_zero as ⟨d1, d1l, d1v⟩
    step with extend_spec lawful_coin hf c1 c1l (f := fun c => chunk K (pairsOf l) U 0 c p.val) c1v as ⟨c2, c2l, c2v⟩
    step with extend_spec lawful_word hf d1 d1l (f := fun c => chunk K (pairsOf l) V 0 c p.val) d1v as ⟨d2, d2l, d2v⟩
    step with add_scaled hf nodes hn s c2 d2 (S := fun c : ℕ => ∑ p ∈ range p.val,
      (atNode K 1 (pairsOf l) U 0 (.of (c : Fq)) p).mul (atNode K 1 (pairsOf l) V 0 (.of (c : Fq)) p))
      (U := fun c : ℕ => atNode K 1 (pairsOf l) U 0 (.of (c : Fq)) p.val) (V := fun c : ℕ => atNode K 1 (pairsOf l) V 0 (.of (c : Fq)) p.val)
      g1 c2l d2l g4 c2v d2v as ⟨s', c3, d3, e1, e2, k1, k2⟩
    subst e1 e2
    exact ⟨_, rfl, cw, k1, c2l, d2l, fun j hj hK => by rw [sum_range_succ]; exact k2 j hj hK⟩
  · rintro it it' ⟨s, cu, cv, wk⟩ e ⟨-, g1, -, -, g4⟩
    simp only [check.first_products_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1, hn' ▸ g4⟩
theorem joins : Joins := fun x _ h h1 h2 _ _ hc => ⟨first_total_spec h hc, first_left_spec h h1 h2 hc, fun _ _ hf =>
  ⟨first_products_spec h h1 hf hc, fun w _ hw => ⟨first_at_coin_spec h h1 hf hc w hw,
    at_coin_spec lawful_word hf x.ys.slice h.lengths.2.1 (fun _ hi => h.base hi) w hw isBase_zero⟩⟩⟩
end Refine.GyreHelpedBatch
