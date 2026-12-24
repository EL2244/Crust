import Refine.SeedEngine.Proof.Draw.Order
import Refine.SeedEngine.Proof.Draw.Regions
/-! # Tables of weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem product_row {m : ℕ} (e : small.Small) (he : IsSmall e m) (n a : Usize) (hn : n.val = 2 ^ m) (ha : a.val < 2 ^ m)
    (product : alloc.vec.Vec (Array U8 256#usize)) (hl : product.val.length = 2 ^ m) :
    draw.short.Weights.new_loop0_loop0 ⟨0#usize, n⟩ e.m e.low product a ⦃ r => r.val.length = 2 ^ m ∧
      (∀ b < 2 ^ m, IsE m (r.val[a.val]!).val[b]! (inE m a.val * inE m b)) ∧ ∀ c, c ≠ a.val → r.val[c]! = product.val[c]! ⦄ := by
  have m8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he.1.bounds.2.1
  unfold draw.short.Weights.new_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 256#usize)) => r.val.length = 2 ^ m ∧
    (∀ b < k, IsE m (r.val[a.val]!).val[b]! (inE m a.val * inE m b)) ∧ ∀ c, c ≠ a.val → r.val[c]! = product.val[c]!) _ _ _ _
    (by simp) ⟨hl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro b it it' v hb ee ⟨l, p, o⟩
    simp only [draw.short.Weights.new_loop0_loop0.body, ee, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hx : x.val = a.val := by rw [hx]; scalar_tac
    have hy : y.val = b.val := by rw [hy]; scalar_tac
    refine spec_bind (mulE_spec e x y he (x := inE m a.val) (y := inE m b.val) ⟨by omega, by rw [hx]⟩ ⟨by omega, by rw [hy]⟩) fun z hz => ?_
    step as ⟨row, back, hrow, hback⟩
    step as ⟨row', hrow'⟩
    have e1 : row = v.val[a.val]! := by rw [hrow, getElem!_pos]
    refine ⟨_, rfl, by simp [hback, l], fun c hc => ?_, fun c hc => ?_⟩
    · rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), if_pos rfl, hrow', Array.set_val_eq,
        table_set _ _ _ _ (by simp; omega)]
      split
      · subst c; exact hz
      · rw [e1]; exact p c (by omega)
    · rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), if_neg hc, o c hc]
  · rintro it it' v ee ⟨l, p, o⟩
    simp only [draw.short.Weights.new_loop0_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun b hb => p b (by omega), o⟩
theorem product_all {m : ℕ} (e : small.Small) (he : IsSmall e m) (n : Usize) (hn : n.val = 2 ^ m)
    (product : alloc.vec.Vec (Array U8 256#usize)) (hl : product.val.length = 2 ^ m) :
    draw.short.Weights.new_loop0 ⟨0#usize, n⟩ e.m e.low product ⦃ r => Products m r.val ⦄ := by
  unfold draw.short.Weights.new_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 256#usize)) => r.val.length = 2 ^ m ∧
    ∀ a < k, ∀ b < 2 ^ m, IsE m (r.val[a]!).val[b]! (inE m a * inE m b)) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro a it it' v ha ee ⟨l, p⟩
    simp only [draw.short.Weights.new_loop0.body, ee, bind_tc_ok]
    refine spec_bind (table_shl _ (by have := he.1.bounds; have := he.2.1; omega)) fun n' hn' => ?_
    refine spec_bind (product_row e he n' a (by rw [hn', he.2.1]) (by omega) v l) fun r ⟨l', p', o⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, l', fun c hc => ?_⟩
    by_cases h : c = a.val
    · subst h; exact p'
    · rw [o c h]; exact p c (by omega)
  · rintro it it' v ee ⟨l, p⟩
    simp only [draw.short.Weights.new_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun a ha => p a (by omega)⟩

/-- The weights of the sets with one member. -/
def ratioE (k : keys.Keys) (s u : ℕ) : K := phi (pointE (degreeOf k.terms)) (slotE k.terms s) (2 ^ u) k.me.val
def ratioQ (k : keys.Keys) (u : ℕ) : Fq := phi pointQ (-(0 : ℕ)) (2 ^ u) k.me.val
theorem ratios_spec {k : keys.Keys} (hk : Keyed k) (e : small.Small) (he : IsSmall e (degreeOf k.terms)) (s : Usize)
    (hs : s.val < k.terms.slots.val) : draw.short.Weights.new_loop1_loop0 ⟨0#usize, k.terms.n⟩ k.terms.n k.terms.f k.terms.holders k.terms.long
      k.terms.slots k.me e.m e.low s (alloc.vec.Vec.new U8) ⦃ r => r.val.length = k.terms.n.val ∧
        ∀ u < k.terms.n.val, IsE (degreeOf k.terms) r.val[u]! (ratioE k s.val u) ⦄ := by
  have hn := hk.valid.2.2.1
  have hd := (degree_of hk.valid).2
  have h1 := hk.valid.2.2.2.2.1
  have hm := hk.me
  unfold draw.short.Weights.new_loop1_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => r.val.length = j ∧ ∀ u < j, IsE (degreeOf k.terms) r.val[u]! (ratioE k s.val u))
    _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro u it it' v hu ee ⟨l, p⟩
    simp only [draw.short.Weights.new_loop1_loop0.body, ee, bind_tc_ok]
    refine spec_bind (Deal.one_shl u (by omega)) fun U hU => ?_
    refine spec_bind (slot_spec k.terms s hk.valid hs) fun a ha => ?_
    refine spec_bind (phiE_spec k.terms.n.val e U k.me a he ha (by omega) (hU ▸ Nat.pow_lt_pow_right (by norm_num) hu) hm (by omega))
      fun r hr => ?_
    have := usize_big
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], fun c hc => ?_⟩
    rw [hv']
    by_cases h : c = u.val
    · subst h; rw [hU] at hr; simpa [← l] using (l ▸ hr : IsE _ r (ratioE k s.val v.val.length))
    · have := p c (by omega)
      rwa [List.getElem!_append_left _ _ _ (by omega)]
  · rintro it it' v ee h
    simp only [draw.short.Weights.new_loop1_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem factors_spec {k : keys.Keys} (hk : Keyed k) :
    draw.short.Weights.new_loop2 ⟨0#usize, k.terms.n⟩ k.me (alloc.vec.Vec.new U32) ⦃ r => r.val.length = k.terms.n.val ∧
      ∀ u < k.terms.n.val, IsQ r.val[u]! (ratioQ k u) ⦄ := by
  have hn := hk.valid.2.2.1
  have hm := hk.me
  unfold draw.short.Weights.new_loop2
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => r.val.length = j ∧ ∀ u < j, IsQ r.val[u]! (ratioQ k u))
    _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro u it it' v hu ee ⟨l, p⟩
    simp only [draw.short.Weights.new_loop2.body, ee, bind_tc_ok]
    refine spec_bind (Deal.one_shl u (by omega)) fun U hU => ?_
    refine spec_bind (phiQ_spec U k.me 0#usize (by omega) (by simp)) fun r hr => ?_
    have := usize_big
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l], fun c hc => ?_⟩
    rw [hv']
    by_cases h : c = u.val
    · subst h; rw [hU] at hr; simpa [← l] using (l ▸ hr : IsQ r (ratioQ k v.val.length))
    · have := p c (by omega)
      rwa [List.getElem!_append_left _ _ _ (by omega)]
  · rintro it it' v ee h
    simp only [draw.short.Weights.new_loop2.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The products over all subsets of n factors. -/
def TableE (m n : ℕ) (f : ℕ → K) (v : List U8) : Prop := v.length = 2 ^ n ∧ ∀ S < 2 ^ n, IsE m v[S]! (bitsProd n f S)
theorem slots_spec {k : keys.Keys} (hk : Keyed k) (e : small.Small) (he : IsSmall e (degreeOf k.terms)) (half : Usize)
    (hh : half.val = k.terms.n.val / 2) (product : alloc.vec.Vec (Array U8 256#usize)) (hp : Products (degreeOf k.terms) product.val) :
    draw.short.Weights.new_loop1 k ⟨0#usize, k.terms.slots⟩ k.terms.n k.terms.f k.terms.holders k.terms.long k.terms.slots k.me e.m e.low
      half product (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ low high => low.val.length = k.terms.slots.val ∧
        high.val.length = k.terms.slots.val ∧ ∀ s < k.terms.slots.val, TableE (degreeOf k.terms) half.val (ratioE k s) (low.val[s]!).val ∧
          TableE (degreeOf k.terms) (k.terms.n.val - half.val) (fun u => ratioE k s (half.val + u)) (high.val[s]!).val ⦄ := by
  have hn := hk.valid.2.2.1
  have hs : k.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  unfold draw.short.Weights.new_loop1
  refine index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) => x.1.val.length = j ∧
    x.2.val.length = j ∧ ∀ s < j, TableE (degreeOf k.terms) half.val (ratioE k s) (x.1.val[s]!).val ∧
      TableE (degreeOf k.terms) (k.terms.n.val - half.val) (fun u => ratioE k s (half.val + u)) (x.2.val[s]!).val)
    _ _ _ _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro s it it' ⟨low, high⟩ hs' ee ⟨l1, l2, p⟩
    dsimp only at l1 l2 p
    simp only [draw.short.Weights.new_loop1.body, ee, bind_tc_ok]
    refine spec_bind (ratios_spec hk e he s hs') fun r ⟨lr, pr⟩ => ?_
    have := usize_big
    step as ⟨a, ha, la⟩
    have la : a.val.length = half.val := la
    refine spec_bind (table_e_spec he.1 _ (by simpa using hp) a (ratioE k s.val) (by omega) fun u hu => ?_) fun v hv => ?_
    · have := pr u (by omega)
      rwa [ha, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
    step as ⟨low', h1⟩
    step as ⟨b, hb, lb⟩
    have lb : b.val.length = k.terms.n.val - half.val := by have : b.val.length = _ := lb; simpa [lr] using this
    refine spec_bind (table_e_spec he.1 _ (by simpa using hp) b (fun u => ratioE k s.val (half.val + u)) (by omega) fun u hu => ?_)
      fun v' hv' => ?_
    · have := pr (half.val + u) (by omega)
      rwa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
    step as ⟨high', h2⟩
    refine ⟨_, rfl, by simp [h1, l1], by simp [h2, l2], fun c hc => ?_⟩
    dsimp only
    rw [h1, h2]
    by_cases h : c = s.val
    · subst h
      rw [la] at hv; rw [lb] at hv'
      rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), l1, l2, Nat.sub_self]
      exact ⟨hv, hv'⟩
    · rw [List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega)]
      exact p c (by omega)
  · rintro it it' ⟨low, high⟩ ee h
    simp only [draw.short.Weights.new_loop1.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The low and the high part of a set. -/
theorem halves {β : Type} (U : U32) (half : Usize) (hh : half.val < 32) {f : Usize → Usize → Result β} {post : β → Prop}
    (hf : ∀ a b : Usize, a.val = U.val % 2 ^ half.val → b.val = U.val / 2 ^ half.val → f a b ⦃ post ⦄) :
    (do let i ← lift (UScalar.cast .Usize U)
        let i1 ← 1#usize <<< half
        let i2 ← i1 - 1#usize
        let low ← lift (i &&& i2)
        let i3 ← lift (UScalar.cast .Usize U)
        let high ← i3 >>> half
        f low high) ⦃ post ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨i, hi⟩
  have hi : i.val = U.val := by rw [hi]; scalar_tac
  refine spec_bind (table_shl half hh) fun i1 h1 => ?_
  have := Nat.two_pow_pos half.val
  step as ⟨i2, h2⟩
  step as ⟨low, hl⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = U.val := by rw [h3]; scalar_tac
  step as ⟨high, hh'⟩
  refine hf _ _ ?_ ?_
  · rw [hl, UScalar.val_and, hi, h2, h1, Nat.and_two_pow_sub_one_eq_mod]
  · rw [hh', h3, Nat.shiftRight_eq_div_pow]

theorem weights_new_spec (_ : Words64) {k : keys.Keys} (hk : Keyed k) : draw.short.Weights.new k ⦃ Weighs k ⦄ := by
  have hn := hk.valid.2.2.1
  unfold draw.short.Weights.new
  refine spec_bind (small_spec k.terms hk.valid) fun e he => ?_
  have hm := he.1.bounds
  have m8 : 2 ^ degreeOf k.terms ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.2.1
  have em := he.2.1
  step as ⟨half, hh⟩
  refine spec_bind (table_shl _ (by omega)) fun n1 h1 => ?_
  refine spec_bind (fromElem_spec _ _ (array_clone _) n1) fun p0 hp0 => ?_
  refine spec_bind (table_shl _ (by omega)) fun n2 h2 => ?_
  refine spec_bind (product_all e he n2 (by rw [h2, em]) p0 (by simp [hp0, h1, em])) fun product hp => ?_
  refine spec_bind (slots_spec hk e he half hh product hp) fun ⟨low, high⟩ ⟨l1, l2, tb⟩ => ?_
  refine spec_bind (factors_spec hk) fun r ⟨lr, pr⟩ => ?_
  step as ⟨a, ha, la⟩
  have la : a.val.length = half.val := la
  refine spec_bind (table_q_spec a (ratioQ k) (by omega) fun u hu => ?_) fun v hv => ?_
  · have := pr u (by omega)
    rwa [ha, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  step as ⟨b, hb, lb⟩
  have lb : b.val.length = k.terms.n.val - half.val := by have : b.val.length = _ := lb; simpa [lr] using this
  refine spec_bind (table_q_spec b (fun u => ratioQ k (half.val + u)) (by omega) fun u hu => ?_) fun v' hv' => ?_
  · have := pr (half.val + u) (by omega)
    rwa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
  rw [la] at hv; rw [lb] at hv'
  refine (spec_ok _).2 fun i hi => ?_
  have hU := setAt_lt hk hi
  have eU := setAt_eq hi
  have en : k.terms.n.val = half.val + (k.terms.n.val - half.val) := by omega
  have u1 : setAt k i % 2 ^ half.val < 2 ^ half.val := Nat.mod_lt _ (Nat.two_pow_pos _)
  have u2 : setAt k i / 2 ^ half.val < 2 ^ (k.terms.n.val - half.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; rwa [show _ - _ + _ = k.terms.n.val by omega]
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨⟨t1, t2⟩, t3, t4⟩ := tb s.val hs
    unfold draw.short.Weights.small
    refine halves _ half (by omega) fun x y hx hy => ?_
    rw [← eU] at hx hy
    refine spec_bind (cell_spec low s (by omega)) fun c hc => ?_
    refine spec_bind (cell_spec c x (by rw [hc, t1]; omega)) fun d hd => ?_
    have pd := t2 _ u1
    rw [← hx, ← hc, ← hd] at pd
    step as ⟨d', hd'⟩
    have hd' : d'.val = d.val := by rw [hd']; scalar_tac
    refine spec_bind (cell_spec product d' (by have := pd.1; have := hp.1; omega)) fun row hrow => ?_
    refine spec_bind (cell_spec high s (by omega)) fun c1 hc1 => ?_
    refine spec_bind (cell_spec c1 y (by rw [hc1, t3]; omega)) fun g hg => ?_
    have pg := t4 _ u2
    rw [← hy, ← hc1, ← hg] at pg
    step as ⟨g', hg'⟩
    have hg' : g'.val = g.val := by rw [hg']; scalar_tac
    refine spec_bind (Residue.at_spec row g' (by have := pg.1; simp; omega)) fun z hz => ?_
    have pz := hp.2 _ pd.1 _ pg.1
    rw [pd.2, pg.2, ← hd', ← hg', ← hrow, ← hz, hx, hy, ← bitsProd_split, ← en] at pz
    refine (spec_ok _).2 ?_
    rw [weightE, phi_bitsProd _ _ _ (show k.terms.n.val ≤ 32 by omega) hU]
    refine Eq.trans (by scalar_tac) (isE_coords he.1 pz)
  · unfold draw.short.Weights.residue
    refine halves _ half (by omega) fun x y hx hy => ?_
    rw [← eU] at hx hy
    refine spec_bind (cell_spec v x (by rw [hv.1]; omega)) fun d hd => ?_
    refine spec_bind (cell_spec v' y (by rw [hv'.1]; omega)) fun g hg => ?_
    have pd := hv.2 _ u1
    have pg := hv'.2 _ u2
    rw [← hx, ← hd] at pd
    rw [← hy, ← hg] at pg
    refine spec_mono (mulQ_spec d g pd pg) fun z pz => ?_
    rw [hx, hy, ← bitsProd_split, ← en] at pz
    rw [weightQ, phi_bitsProd _ _ _ (show k.terms.n.val ≤ 32 by omega) hU]
    exact pz

end Refine.SeedEngine.Batch.Proof.Draw
