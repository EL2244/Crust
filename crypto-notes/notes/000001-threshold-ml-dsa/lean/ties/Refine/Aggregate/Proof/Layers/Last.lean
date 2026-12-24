import Refine.Aggregate.Proof.Layers.MathLast
import Refine.Aggregate.Proof.Layers.Sizes
open Refine.Aggregate.Math.Layers aggregate_verify.outer.keccak_layers aggregate_verify.outer.lincheck

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
variable {F E : Type} [Field E] {I : aggregate_verify.subfield.Fe F} {φ : F → E}
variable {ly : Layout}

theorem cast_u8 (k : U8) : (UScalar.cast .Usize k).val = k.val := by simp
theorem cast_u32 (k : U32) : (UScalar.cast .Usize k).val = k.val := by simp

@[step] theorem kind_j_spec (k : U8) : kind_j k ⦃ j => j.val = kindJ k.val ⦄ := by
  unfold kind_j
  step as ⟨i, hi, _⟩
  simp only [lift, bind_tc_ok, spec_ok, cast_u8, ← kindJ_bits]
  simp [hi]

@[step] theorem kind_cls_spec (k : U8) : kind_cls k ⦃ c => c.val = kindCls k.val ∧ c.val < 4 ⦄ := by
  have e : (UScalar.cast .Usize (k &&& 3#u8)).val = k.val % 4 := by rw [cast_u8, ← kind_low_bits]; simp
  unfold kind_cls kindCls
  simp only [lift, bind_tc_ok, spec_ok, e, true_and]
  omega

@[step] theorem jf_spec (h : FeOk I φ) (rj : F) (j : Usize) : aggregate_verify.outer.lincheck.jf I rj j ⦃ x => φ x = jfR (φ rj) j.val ⦄ := by
  unfold aggregate_verify.outer.lincheck.jf jfR
  split
  · rw [if_pos (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]
    step*

@[step] theorem lin_class_banks_spec (sz : Sizes) (hs : SizesOk sz ly) (cls : Usize) (hc : cls.val < 4) :
    class_banks sz cls ⦃ r => r.end.val ≤ 2 ^ ly.lf ∧
      Ico r.start.val r.end.val = if cls.val < 4 then banks ly cls.val else ∅ ⦄ :=
  class_banks_spec sz hs cls hc

omit [Field E] in
theorem words_length (φ : F → E) (l : List (aggregate_verify.outer.keccak_layers.Carried F)) : (words φ l).length = l.length := by simp [words, cars]
omit [Field E] in
theorem words_getElem (φ : F → E) (l : List (aggregate_verify.outer.keccak_layers.Carried F)) (i : ℕ) (h : i < l.length) :
    (words φ l)[i]'(by rw [words_length]; exact h) = (car φ l[i]).1 := by simp [words, cars]

@[step] theorem constants_spec (h : FeOk I φ) (rz : Array F 6#usize)
    (c : Slice (aggregate_verify.outer.keccak_layers.Carried F)) (hc : ∀ x ∈ words φ c.val, Math.Layers.Small x) :
    aggregate_verify.outer.lincheck.constants I rz c ⦃ ck => tab φ ck.val = (words φ c.val).foldl
      (ckStep fun w => ∑ z : Fin 64, eqv 6 (tab φ rz.val) z * bitOf w z) fun _ => 0 ⦄ := by
  unfold aggregate_verify.outer.lincheck.constants
  step as ⟨lam, hlam⟩
  step as ⟨z, hz⟩
  unfold constants_loop
  apply range_loop _ _ (fun k (ck : Array F 8#usize) => tab φ ck.val = ((words φ c.val).take k).foldl
      (ckStep fun w => ∑ z : Fin 64, eqv 6 (tab φ rz.val) z * bitOf w z) fun _ => 0)
  · intro it it' ck hk hn
    simp only [constants_loop.body, hn, bind_tc_ok]
    refine ⟨ck, rfl, ?_⟩
    rw [hk, List.take_of_length_le (by simp [words_length])]
  · intro k it it' ck hk hI hn
    have hk' : k.val < c.val.length := by simpa using hk
    simp only [constants_loop.body, hn, bind_tc_ok]
    step as ⟨x, hx⟩
    have hs := hc _ (List.getElem_mem (by rw [words_length]; exact hk'))
    rw [foldl_take _ _ _ _ (by rw [words_length]; exact hk'), ← hI]
    rw [words_getElem φ _ _ hk', ← hx] at hs ⊢
    obtain ⟨kind, src, cc, origin⟩ := x
    have hkind : kind.val < 8 := hs.1
    cases src with
    | Col col => exact (spec_ok _).2 (.inl ⟨ck, rfl, rfl⟩)
    | Const w =>
      simp only [lift, bind_tc_ok]
      have ec := cast_u8 kind
      step as ⟨t, back, ht, hb⟩
      step as ⟨t1, ht1⟩
      step as ⟨t2, ht2⟩
      step as ⟨t3, ht3⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [hb, Array.set_val_eq, tab_set φ _ _ _ (by simp; omega), ht3, ht2, ht1, ht, tab_getElem φ, ec]
      simp only [ckStep, car, Sum.elim_inr]
      congr 3
      exact sum_congr rfl fun z _ => by rw [hlam z z.2]
  · simp
  · simpa using tab_replicate_zero φ 8 z hz

@[step] theorem add_constants_spec [CharP E 2] (h : FeOk I φ) (sz : Sizes) (hs : SizesOk sz ly) (rj : F)
    (rb : Slice F) (ck : Array F 8#usize) (claim : F) (hr : rb.length = ly.lf) :
    add_constants I sz rj rb ck claim ⦃ c => φ c = knownLoop (φ claim) (φ rj)
      (fun cls => if cls < 4 then ∑ b ∈ banks ly cls, eqv ly.lf (tab φ rb.val) b else 0) (tab φ ck.val) 8 ⦄ := by
  unfold add_constants
  step as ⟨w, hw, hw'⟩
  rw [hr] at hw hw'
  unfold add_constants_loop
  apply range_loop_u8 _ _ (fun k c => φ c = knownLoop (φ claim) (φ rj)
      (fun cls => if cls < 4 then ∑ b ∈ banks ly cls, eqv ly.lf (tab φ rb.val) b else 0) (tab φ ck.val) k)
  · intro it it' c hc hn
    simp only [add_constants_loop.body, hn, bind_tc_ok]
    exact ⟨c, rfl, hc⟩
  · intro k it it' c hk hc hn
    simp only [add_constants_loop.body, hn, bind_tc_ok, lift]
    have ec := cast_u8 k
    step with index_tab φ ck as ⟨t, ht⟩
    step as ⟨z, hz⟩
    step as ⟨b, hb⟩
    rw [ht, hz, ec] at hb
    rw [knownLoop, ← hc]
    split
    · rename_i hb'
      rw [if_neg (hb.1 hb')]
      step as ⟨cls, hcls, hcls'⟩
      step as ⟨r, h1, h2⟩
      step with class_sum_spec h hs.fits cls.val r w _ _ h1 h2 hw hw' as ⟨f, hf⟩
      step as ⟨j, hj⟩
      step as ⟨t2, ht2⟩
      step as ⟨t3, ht3⟩
      step with index_tab φ ck as ⟨t4, ht4⟩
      step as ⟨t5, ht5⟩
      step as ⟨c1, hc1⟩
      refine .inl ⟨c1, rfl, ?_⟩
      rw [hc1, ht5, ht4, ht3, ht2, hf, hj, hcls, ec]
      rfl
    · rename_i hb'
      rw [if_pos (by by_contra h'; exact hb' (hb.2 h'))]
      exact (spec_ok _).2 (.inl ⟨c, rfl, rfl⟩)
  · simp
  · rfl

theorem set_upto (φ : F → E) {n : Usize} {a a' : Array F n} {k : Usize} {x : F} {f : ℕ → E} (hk : k.val < n.val)
    (ha : ∀ i < k.val, tab φ a.val i = f i) (h' : a' = a.set k x) (hx : φ x = f k.val) :
    ∀ i < k.val + 1, tab φ a'.val i = f i := fun i hi => by
  rw [h', Array.set_val_eq, tab_set φ _ _ _ (by simpa using hk)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [Function.update_of_ne h.ne, ha i h]
  · rw [Function.update_self, hx]

@[step] theorem kind_weights_spec [CharP E 2] (h : FeOk I φ) (sz : Sizes) (hs : SizesOk sz ly) (rj : F)
    (a b : Slice F) (ha : a.length = ly.lf) (hb : b.length = ly.lf) :
    kind_weights I sz rj a b ⦃ qb => ∀ k < 8, tab φ qb.val k = jfR (φ rj) (kindJ k) *
      ∑ n ∈ banks ly (kindCls k), ∏ i ∈ range ly.lf, if n.testBit i then tab φ a.val i * tab φ b.val i
        else (1 + tab φ a.val i) * (1 + tab φ b.val i) ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := fits_small hs.fits
  unfold kind_weights
  step as ⟨n, hn⟩
  have hn' : n.val = ly.lf := by rw [hn]; simp [ha, hb]
  let w0 : ℕ → E := fun i => (1 + tab φ a.val i) * (1 + tab φ b.val i)
  let w1 : ℕ → E := fun i => tab φ a.val i * tab φ b.val i
  have first : kind_weights_loop0 I ⟨0#usize, n⟩ a b (alloc.vec.Vec.with_capacity (Array F 2#usize) n) ⦃ w =>
      w.length = ly.lf ∧ ∀ i < ly.lf, fac φ 0 w.val i = w0 i ∧ fac φ 1 w.val i = w1 i ⦄ := by
    unfold kind_weights_loop0
    apply range_loop _ _ (fun k (w : alloc.vec.Vec (Array F 2#usize)) =>
      w.length = k ∧ ∀ i < k, fac φ 0 w.val i = w0 i ∧ fac φ 1 w.val i = w1 i)
    · intro it it' w hw he
      simp only [kind_weights_loop0.body, he, bind_tc_ok]
      exact ⟨w, rfl, hn' ▸ hw⟩
    · rintro k it it' w hk ⟨hw, hw'⟩ he
      simp only [kind_weights_loop0.body, he, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨o1, ho1⟩
      step as ⟨t1, ht1⟩
      step as ⟨o2, ho2⟩
      step as ⟨t3, ht3⟩
      step as ⟨t4, ht4⟩
      step as ⟨t5, ht5⟩
      step as ⟨w', he'⟩
      have ex : φ x = tab φ a.val k.val := by rw [hx, tab_getElem φ]
      have ey : φ y = tab φ b.val k.val := by rw [hy, tab_getElem φ]
      have hl : w.val.length = k.val := hw
      refine .inl ⟨w', rfl, by simp [he', hl], fun i hi => ?_⟩
      simp only [fac] at hw' ⊢
      rw [he', tab_concat, tab_concat, hl]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · rw [Function.update_of_ne h'.ne, Function.update_of_ne h'.ne]
        exact hw' i h'
      · rw [Function.update_self, Function.update_self]
        constructor
        · show φ t4 = _
          rw [ht4, ht1, ht3, ho1, ho2, ex, ey]
        · show φ t5 = _
          rw [ht5, ex, ey]
    · simp
    · simp [alloc.vec.Vec.with_capacity]
  step with first as ⟨w, hw, hw'⟩
  step as ⟨z, hz⟩
  let B : ℕ → E := fun cls => if cls < 4 then ∑ b ∈ banks ly cls, prodW w0 w1 ly.lf b else 0
  have second : kind_weights_loop1 I ⟨0#usize, 4#usize⟩ sz w (Array.repeat 4#usize z) ⦃ t =>
      ∀ i < 4, tab φ t.val i = B i ⦄ := by
    unfold kind_weights_loop1
    apply range_loop _ _ (fun k (t : Array F 4#usize) => ∀ i < k, tab φ t.val i = B i)
    · intro it it' t ht he
      simp only [kind_weights_loop1.body, he, bind_tc_ok]
      exact ⟨t, rfl, ht⟩
    · intro k it it' t hk ht he
      simp only [kind_weights_loop1.body, he, bind_tc_ok]
      step as ⟨r, h1, h2⟩
      step with class_sum_spec h hs.fits k.val r w _ _ h1 h2 hw hw' as ⟨f, hf⟩
      step as ⟨t', ht'⟩
      exact .inl ⟨t', rfl, set_upto φ hk ht ht' hf⟩
    · simp
    · simp
  step with second as ⟨t, ht⟩
  step as ⟨z', hz'⟩
  unfold kind_weights_loop2
  apply range_loop_u8 _ _ (fun k (q : Array F 8#usize) =>
    ∀ i < k, tab φ q.val i = jfR (φ rj) (kindJ i) * B (kindCls i))
  · intro it it' q hq he
    simp only [kind_weights_loop2.body, he, bind_tc_ok]
    refine ⟨q, rfl, fun k hk => ?_⟩
    have : kindCls k < 4 := by rw [kindCls_eq k hk]; omega
    rw [hq k (by simp; omega)]
    simp only [B, this, if_true]
    rfl
  · intro k it it' q hk hq he
    simp only [kind_weights_loop2.body, he, bind_tc_ok, lift]
    have ec := cast_u8 k
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨c, hc, hc'⟩
    step with index_tab φ t as ⟨y, hy⟩
    step as ⟨p, hp⟩
    step as ⟨q', hq'⟩
    refine .inl ⟨q', rfl, ?_⟩
    rw [← ec] at hq ⊢
    refine set_upto φ (by scalar_tac) hq hq' ?_
    rw [hp, hx, hy, ht _ hc', hj, hc, ec]
  · simp
  · simp

theorem lane_col_spec (kind : U8) (l : Usize) (hk : kind.val ∈ [0, 1, 4, 5]) (hl : l.val < 25) :
    lane_col kind l ⦃ o => o.map (·.val) = laneColumn kind.val l.val ⦄ := by
  have e : kind = 0#u8 ∨ kind = 1#u8 ∨ kind = 4#u8 ∨ kind = 5#u8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    scalar_tac
  have fin (k : ℕ) (hk : kind.val = k) (h : lane_col kind l ⦃ o => o.map (·.val) = laneColumn k l.val ⦄) :
      lane_col kind l ⦃ o => o.map (·.val) = laneColumn kind.val l.val ⦄ := hk ▸ h
  rcases e with rfl | rfl | rfl | rfl
  on_goal 1 => refine fin 0 rfl ?_
  on_goal 2 => refine fin 1 rfl ?_
  on_goal 3 => refine fin 4 rfl ?_
  on_goal 4 => refine fin 5 rfl ?_
  all_goals
    clear fin hk
    unfold lane_col laneColumn
    split <;> try contradiction
    all_goals step* <;> simp_all <;> first | omega | rw [if_neg (by omega), if_neg (by omega)]

@[step] theorem lane_sum_spec (h : FeOk I φ) (kinds : Slice U8) (qb : Array F 8#usize) (ec : Array F 64#usize)
    (own : Array F 25#usize) (col : Array F 5#usize) (hk : kinds.val.map (·.val) = [0, 1, 4, 5]) :
    lane_sum I kinds qb ec own col ⦃ s =>
      φ s = lhsLoop (tab φ own.val) (tab φ col.val) (tab φ qb.val) (tab φ ec.val) 25 ⦄ := by
  have hlen : kinds.val.length = 4 := by simpa using congrArg List.length hk
  have inner (l : Usize) (hl : l.val < 25) (z : F) (hz : φ z = 0) :
      lane_sum_loop0_loop0 I ⟨0#usize, kinds.len⟩ kinds qb ec l z ⦃ v =>
        φ v = vlOf (tab φ qb.val) (tab φ ec.val) l.val ⦄ := by
    unfold lane_sum_loop0_loop0
    apply range_loop _ _ (fun n v => φ v = ((kinds.val.map (·.val)).take n).foldl (vlStep (tab φ qb.val) (tab φ ec.val) l.val) 0)
    · intro it it' v hv he
      simp only [lane_sum_loop0_loop0.body, he, bind_tc_ok]
      refine ⟨v, rfl, ?_⟩
      rw [hv, List.take_of_length_le (by simp), hk, vlOf]
    · intro n it it' v hn hv he
      have hn' : n.val < kinds.val.length := by simpa using hn
      simp only [lane_sum_loop0_loop0.body, he, bind_tc_ok]
      rw [foldl_take _ _ _ _ (by simpa using hn'), ← hv, List.getElem_map]
      step as ⟨k, hk'⟩
      rw [← hk']
      have hm : k.val ∈ [0, 1, 4, 5] := by rw [← hk, hk']; exact List.mem_map_of_mem (List.getElem_mem hn')
      have hk6 : k.val < 6 := by simp at hm; omega
      step with lane_col_spec k l hm hl as ⟨o, ho⟩
      rw [vlStep, ← ho]
      cases o with
      | none => exact (spec_ok _).2 (.inl ⟨v, rfl, rfl⟩)
      | some c =>
        have hc : c.val < 64 := laneColumn_lt _ _ _ hl ho.symm
        have ek := cast_u8 k
        dsimp only
        step as ⟨k2, hk2⟩
        obtain rfl : k2 = k := hk2.trans hk'.symm
        simp only [lift, bind_tc_ok]
        step with index_tab φ qb as ⟨t, ht⟩
        step with index_tab φ ec as ⟨t1, ht1⟩
        step as ⟨t2, ht2⟩
        step as ⟨v1, hv1⟩
        refine .inl ⟨v1, rfl, ?_⟩
        rw [hv1, ht2, ht, ht1, ek]
        rfl
    · simp
    · simpa using hz
  unfold lane_sum
  step as ⟨z, hz⟩
  unfold lane_sum_loop0
  apply range_loop _ _ (fun l s => φ s = lhsLoop (tab φ own.val) (tab φ col.val) (tab φ qb.val) (tab φ ec.val) l)
  · intro it it' s hs he
    simp only [lane_sum_loop0.body, he, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
  · intro l it it' s hl hs he
    simp only [lane_sum_loop0.body, he, bind_tc_ok]
    step as ⟨z1, hz1⟩
    step with inner l hl z1 hz1 as ⟨v, hv⟩
    step as ⟨z2, hz2⟩
    step as ⟨b, hb⟩
    rw [hv, hz2] at hb
    rw [lhsLoop, ← hs]
    split
    · rename_i hb'
      rw [if_neg (hb.1 hb')]
      step with index_tab φ own as ⟨t1, ht1⟩
      step as ⟨i, hi⟩
      step with index_tab φ col as ⟨t2, ht2⟩
      step as ⟨t3, ht3⟩
      step as ⟨t4, ht4⟩
      step as ⟨s1, hs1⟩
      refine .inl ⟨s1, rfl, ?_⟩
      rw [hs1, ht4, ht3, ht2, ht1, hv, hi]
    · rename_i hb'
      rw [if_pos (by by_contra h'; exact hb' (hb.2 h'))]
      exact (spec_ok _).2 (.inl ⟨s, rfl, rfl⟩)
  · simp
  · exact hz

@[step] theorem carried_sum_spec (h : FeOk I φ) (c : Slice (aggregate_verify.outer.keccak_layers.Carried F)) (qb : Array F 8#usize)
    (ec : Array F 64#usize) (hc : ∀ x ∈ words φ c.val, Math.Layers.Small x) :
    carried_sum I c qb ec ⦃ s => φ s = (words φ c.val).foldl (carrStep (tab φ qb.val) (tab φ ec.val)) 0 ⦄ := by
  unfold carried_sum
  step as ⟨z, hz⟩
  unfold carried_sum_loop
  apply range_loop _ _ (fun k s => φ s = ((words φ c.val).take k).foldl (carrStep (tab φ qb.val) (tab φ ec.val)) 0)
  · intro it it' s hs hn
    simp only [carried_sum_loop.body, hn, bind_tc_ok]
    refine ⟨s, rfl, ?_⟩
    rw [hs, List.take_of_length_le (by simp [words_length])]
  · intro k it it' s hk hI hn
    have hk' : k.val < c.val.length := by simpa using hk
    simp only [carried_sum_loop.body, hn, bind_tc_ok]
    step as ⟨x, hx⟩
    have hs := hc _ (List.getElem_mem (by rw [words_length]; exact hk'))
    rw [foldl_take _ _ _ _ (by rw [words_length]; exact hk'), ← hI]
    rw [words_getElem φ _ _ hk', ← hx] at hs ⊢
    obtain ⟨kind, src, cc, origin⟩ := x
    have hkind : kind.val < 8 := hs.1
    cases src with
    | Const w => exact (spec_ok _).2 (.inl ⟨s, rfl, rfl⟩)
    | Col col =>
      have hcol : col.val < 64 := hs.2 _ rfl
      have e1 := cast_u8 kind
      have e2 := cast_u32 col
      simp only [lift, bind_tc_ok]
      rw [if_pos (by scalar_tac)]
      step with index_tab φ qb as ⟨t, ht⟩
      step as ⟨t1, ht1⟩
      step with index_tab φ ec as ⟨t2, ht2⟩
      step as ⟨t3, ht3⟩
      step as ⟨s1, hs1⟩
      refine .inl ⟨s1, rfl, ?_⟩
      rw [hs1, ht3, ht2, ht1, ht, e1, e2]
      simp [carrStep, car, hcol]
  · simp
  · simpa using hz

end Refine.Aggregate.Layers
