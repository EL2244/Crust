import Refine.SeedEngine.Proof.Numbers.TablesP
/-! # Tables of weights in the Galois ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys} {m : ℕ}

theorem isG_congr {r y y'} (h : IsG m r y) (e : ∀ n, y n = y' n) : IsG m r y' := (funext e : y = y') ▸ h
/-- The words are the coordinates at the full width. -/
theorem isG_word (hm : Degree m) {r y} (h : IsG m r y) (c : ℕ) : (r.val[c]!).val = if c < m then (coordsG m 64 (y 64))[c]! else 0 := by
  split
  · rename_i hc
    rw [← h.2 64 le_rfl, elG, coordsG, genG, coordsOn_get (monic_G hm 64) (degree_G hm (by norm_num)) _ hc, Gr.nats_at,
      Nat.mod_eq_of_lt (show _ < 2 ^ 64 from (r.val[c]!).hBounds)]
  · rw [← Gr.nats_at]; exact h.1 c (by omega)
theorem mulG {e : small.Small} (he : IsSmall e m) {a b : Array U64 8#usize} {x y} (ha : IsG m a x) (hb : IsG m b y) :
    gr.mul e a b ⦃ r => IsG m r fun n => x n * y n ⦄ :=
  spec_mono ((Gr.inG_holds.2.2.2 e m he).2.2.1 a b).1 fun _ h => ⟨h.1, fun n hn => by rw [h.2 n hn]; beta_reduce; rw [ha.2 n hn, hb.2 n hn]⟩
theorem columnsG {e : small.Small} (he : IsSmall e m) {a : Array U64 8#usize} {x} (ha : IsG m a x) :
    gr.columns e a ⦃ r => ∀ d < 8, IsG m r.val[d]! fun n => if d < m then x n * genG m n ^ d else 0 ⦄ := by
  refine spec_mono ((Gr.inG_holds.2.2.2 e m he).2.2.1 a a).2.2.2 fun r h d hd => ?_
  rcases Nat.eq_zero_or_pos d with rfl | p
  · rw [h.1]; exact isG_congr ha fun n => by rw [if_pos (by have := he.1.bounds; omega), pow_zero, mul_one]
  · exact ⟨(h.2 d p hd).1, fun n hn => by rw [(h.2 d p hd).2 n hn]; beta_reduce; rw [ha.2 n hn]⟩
theorem phi_call (hk : Keyed k) {slot : ℕ} (hs : slot < k.terms.slots.val) {e : small.Small} (he : IsSmall e (degreeOf k.terms)) (U : U32)
    (hU : U.val < 2 ^ k.terms.n.val) (x a : U8) (hx : x.val = k.me.val + 1) (ha : a.val = if slot = 0 then 0 else k.terms.n.val + slot) :
    gr.phi e U x a ⦃ r => IsG (degreeOf k.terms) r fun n =>
      phi (pointG (degreeOf k.terms) n) (slotG k.terms n slot) U.val k.me.val ⦄ := by
  have hd := (degree_of hk.valid).2
  have hm := hk.me
  refine spec_mono (((Gr.inG_holds.2.2.2 e _ he).2.2.2 k.terms.n.val U x a 0#usize (by omega) hU (by rw [ha]; split <;> omega)).1
    (by omega)) fun r h => isG_congr h fun n => ?_
  have : inG (degreeOf k.terms) n a.val = slotG k.terms n slot := by
    rw [ha, slotG]; split
    · exact digits_zero _
    · rfl
  rw [phiG, this, hx]; rfl

/-- The words of a weight are its coordinates at each width. -/
theorem wordG_along (hk : Keyed k) {slot i n : ℕ} (hs : slot < k.terms.slots.val) (hi : i < k.sets.val.length) (hn : n ≤ 64) :
    along (genG (degreeOf k.terms) n) (degreeOf k.terms) (wordG k slot i) = weightG k slot n i := by
  obtain ⟨e, -, he⟩ := spec_imp_exists (small_spec k.terms hk.valid)
  have hm := hk.me
  obtain ⟨-, -, h3, -, -, h6, -⟩ := hk.valid
  have h2 := hk.valid.2.1
  obtain ⟨r, -, hr⟩ := spec_imp_exists (phi_call hk hs he k.sets.val[i] (setAt_eq hi ▸ setAt_lt hk hi)
    (UScalar.ofNatCore (k.me.val + 1) (show _ < 2 ^ 8 by omega))
    (UScalar.ofNatCore (if slot = 0 then 0 else k.terms.n.val + slot) (show _ < 2 ^ 8 by split <;> omega)) (by simp) (by simp))
  rw [← setAt_eq hi] at hr
  refine Eq.trans ?_ (hr.2 n hn)
  exact along_congr _ fun c _ => by rw [Gr.nats_at, isG_word he.1 hr]; rfl

theorem table_ring_spec {e : small.Small} (he : IsSmall e m) (factors : Slice (Array U64 8#usize)) (f : (n : ℕ) → ℕ → GR m n)
    (hn : factors.val.length ≤ 16) (hf : ∀ u < factors.val.length, IsG m factors.val[u]! fun n => f n u) :
    draw.numbers.table_ring e factors ⦃ v => v.val.length = 2 ^ factors.val.length ∧
      ∀ S < 2 ^ factors.val.length, IsG m v.val[S]! fun n => bitsProd factors.val.length (f n) S ⦄ := by
  have big : 2 ^ factors.val.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  unfold draw.numbers.table_ring
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => ?_
  have h1 : i1.val = 2 ^ factors.val.length := by simpa using h1
  have hc : (core.clone.CloneArray 8#usize core.clone.CloneU64).clone gr.ONE = ok gr.ONE := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 gr.ONE fun _ _ => rfl)
    exact e
  refine spec_bind (fromElem_spec _ _ hc i1) fun out ho => ?_
  unfold draw.numbers.table_ring_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (Array U64 8#usize)) => 1 ≤ k ∧ v.val.length = 2 ^ factors.val.length ∧
    ∀ S < k, IsG m v.val[S]! fun n => bitsProd factors.val.length (f n) S) _ _ _ _ (by simp [ho, h1]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho, h1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [ho, getElem!_pos _ _ (by simp [h1]), List.getElem_replicate]
    exact isG_congr (Gr.inG_holds.2.2.2 e m he).1 fun n => (bitsProd_zero ..).symm
  · rintro set it it' v hs ee ⟨p1, l, p⟩
    have hs : set.val < 2 ^ factors.val.length := by simpa [ho, h1] using hs
    simp only [draw.numbers.table_ring_loop.body, ee, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = set.val &&& (set.val - 1) := by rw [hb, UScalar.val_and, ha]
    have bl : b.val < set.val := by rw [hb]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v b (by omega)) fun c hc => ?_
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (Residue.slice_at_spec factors t' (by omega)) fun g hg => ?_
    refine spec_bind (mulG he (hc ▸ p _ bl) (hg ▸ hf _ (by omega))) fun r hr => ?_
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S; exact isG_congr hr fun n => by rw [t1.prod t2, ← hb, ← ht']
    · exact p S (by omega)
  · rintro it it' v ee ⟨-, l, p⟩
    simp only [draw.numbers.table_ring_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho, h1] using hS)⟩

theorem times_words {R : Type} [CommRing R] (two : (2 : R) ^ 64 = 0) (cols : Array (Array U64 8#usize) 8#usize) (x : Array U64 8#usize) :
    draw.numbers.times cols x ⦃ r => ∀ c < 8, ((r.val[c]!).val : R) =
      ∑ d ∈ Finset.range 8, (((cols.val[d]!).val[c]!).val : R) * (x.val[d]!).val ⦄ := by
  unfold draw.numbers.times draw.numbers.times_loop0
  refine index_loop _ (fun j (r : Array U64 8#usize) => ∀ c < 8, ((r.val[c]!).val : R) =
    ∑ d ∈ Finset.range j, (((cols.val[d]!).val[c]!).val : R) * (x.val[d]!).val) _ _ _ _ (by simp)
    (fun c _ => by rw [Gr.repeat_zero]; simp) ?_ ?_
  · rintro d it it' out hd ee h
    have hd : d.val < 8 := hd
    simp only [draw.numbers.times_loop0.body, ee, bind_tc_ok]
    have inner : draw.numbers.times_loop0_loop0 ⟨0#usize, 8#usize⟩ cols x out d ⦃ r => ∀ c < 8, ((r.val[c]!).val : R) =
        (out.val[c]!).val + (((cols.val[d.val]!).val[c]!).val : R) * (x.val[d.val]!).val ⦄ := by
      unfold draw.numbers.times_loop0_loop0
      refine spec_mono (fill_loop _ (fun c (v : U64) => (v.val : R) = (out.val[c]!).val +
        (((cols.val[d.val]!).val[c]!).val : R) * (x.val[d.val]!).val) _ _ _ (by simp) (by simp) ?_ ?_) fun r h c hc => h.1 c (by simp) hc
      · rintro c it it' y - hc nx - same
        have hc : c.val < 8 := hc
        simp only [draw.numbers.times_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Gr.aget y c hc, Gr.aget cols d hd,
          Gr.aget cols.val[d.val]! c hc, Gr.aget x d hd, lift]
        step as ⟨z, hz⟩
        refine ⟨_, ?_, by rw [hz]⟩
        rw [Gr.add64 two, Gr.mul64 two, same _ (.inr le_rfl)]
      · rintro it it' y nx
        simp only [draw.numbers.times_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine spec_bind inner fun r hr => (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    rw [hr c hc, h c hc, Finset.sum_range_succ]
  · rintro it it' out ee h
    simp only [draw.numbers.times_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem timesG (hm : m ≤ 8) (cols : Array (Array U64 8#usize) 8#usize) (a : Array U64 8#usize) {x y : (n : ℕ) → GR m n}
    (hc : ∀ d < 8, IsG m cols.val[d]! fun n => if d < m then y n * genG m n ^ d else 0) (ha : IsG m a x) :
    draw.numbers.times cols a ⦃ r => IsG m r fun n => x n * y n ⦄ := by
  refine Gr.isG_of fun n hn => spec_mono (Gr.spec_and (times_words (two_pow_Z 64) cols a) (times_words (two_pow_G m hn) cols a))
    fun r ⟨h1, h2⟩ => ⟨fun c hc' => ?_, ?_⟩
  · by_cases c8 : c < 8
    · have := h1 c c8
      rw [Finset.sum_eq_zero fun d hd => by rw [← Gr.nats_at (cols.val[d]!).val, (hc d (Finset.mem_range.1 hd)).1 c hc', Nat.cast_zero, zero_mul],
        ZMod.natCast_eq_zero_iff] at this
      exact Nat.eq_zero_of_dvd_of_lt this (r.val[c]!).hBounds
    · exact Gr.past _ (by simpa using c8)
  · have e : ∀ d ∈ Finset.range 8, ∑ c ∈ Finset.range m, (((cols.val[d]!).val[c]!).val : GR m n) * (a.val[d]!).val * genG m n ^ c =
        if d < m then (a.val[d]!).val * genG m n ^ d * y n else 0 := fun d hd => by
      have := (hc d (Finset.mem_range.1 hd)).2 n hn
      rw [Gr.elG_eq, Gr.el] at this
      simp only [mul_right_comm _ ((a.val[d]!).val : GR m n), ← Finset.sum_mul, this]
      split <;> ring
    rw [← ha.2 n hn, Gr.elG_eq, Gr.el, Gr.el, Finset.sum_congr rfl fun c hc => by rw [h2 c (by have := Finset.mem_range.1 hc; omega), Finset.sum_mul],
      Finset.sum_comm, Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_mul]
    congr 1; ext d; simp; omega

theorem ring_factors (hk : Keyed k) (slot : Usize) (hs : slot.val < k.terms.slots.val) {e : small.Small} (he : IsSmall e (degreeOf k.terms)) :
    draw.numbers.Weights.new_loop ⟨0#usize, k.terms.n⟩ k.terms.n k.terms.f k.terms.holders k.terms.long k.terms.slots k.me slot e
      (alloc.vec.Vec.new _) ⦃ r => r.val.length = k.terms.n.val ∧
        ∀ u < k.terms.n.val, IsG (degreeOf k.terms) r.val[u]! fun n => ratioG k slot.val n u ⦄ := by
  have hn := hk.valid.2.2.1
  have hd := (degree_of hk.valid).2
  have hm := hk.me
  unfold draw.numbers.Weights.new_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array U64 8#usize)) => r.val.length = j ∧
    ∀ u < j, IsG (degreeOf k.terms) r.val[u]! fun n => ratioG k slot.val n u) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro u it it' v hu ee ⟨l, p⟩
    simp only [draw.numbers.Weights.new_loop.body, ee, bind_tc_ok]
    refine spec_bind (Deal.one_shl u (by omega)) fun U hU => ?_
    step as ⟨x, hx⟩
    have hx : x.val = k.me.val := by rw [hx]; scalar_tac
    step as ⟨y, hy⟩
    refine spec_bind (slot_spec k.terms slot hk.valid hs) fun a ha => ?_
    have ha : a.val = if slot.val = 0 then 0 else k.terms.n.val + slot.val := by
      refine inE_inj he.1 ha.1 (by split <;> omega) ?_
      rw [ha.2, slotE]; split
      · exact (digits_zero _).symm
      · rfl
    refine spec_bind (phi_call hk hs he U (hU ▸ Nat.pow_lt_pow_right (by norm_num) hu) y a (by omega) ha) fun r hr => ?_
    have := usize_big
    step as ⟨v', hv'⟩
    rw [hU] at hr
    exact ⟨_, rfl, by simp [hv', l], by
      rw [hv']; exact push_get (p := fun u x => IsG (degreeOf k.terms) x fun n => ratioG k slot.val n u) l p hr⟩
  · rintro it it' v ee h
    simp only [draw.numbers.Weights.new_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem weightsG_new (_ : Words64) (hk : Keyed k) (slot : Usize) (hs : slot.val < k.terms.slots.val) :
    draw.numbers.Weights.new k slot ⦃ WeighsG k slot.val ⦄ := by
  have hn := hk.valid.2.2.1
  unfold draw.numbers.Weights.new
  refine spec_bind (small_spec k.terms hk.valid) fun e he => ?_
  step as ⟨half, hh⟩
  refine spec_bind (ring_factors hk slot hs he) fun r ⟨lr, pr⟩ => ?_
  step as ⟨a, ha, la⟩
  have la : a.val.length = half.val := la
  refine spec_bind (table_ring_spec he a (ratioG k slot.val) (by omega) fun u hu => ?_) fun v hv => ?_
  · have := pr u (by omega)
    rwa [ha, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  step as ⟨b, hb, lb⟩
  have lb : b.val.length = k.terms.n.val - half.val := by have : b.val.length = _ := lb; simpa [lr] using this
  refine spec_bind (table_ring_spec he b (fun n u => ratioG k slot.val n (half.val + u)) (by omega) fun u hu => ?_) fun v' hv' => ?_
  · rw [hb, drop_get]; exact pr (half.val + u) (by omega)
  rw [la] at hv; rw [lb] at hv'
  have := usize_big
  obtain ⟨-, -, -, -, s1, s2, -⟩ := hk.valid
  have := hk.valid.2.1
  step as ⟨i, hi⟩
  step as ⟨pts, hp⟩
  refine spec_bind (columnsG he (Gr.inG_holds.2.2.2 e _ he).1) fun c hc => (spec_ok _).2 ⟨⟨he.1, by rw [hp, hi]; rfl⟩, hh, hv, hv', fun d hd => ?_⟩
  exact isG_congr (hc d hd) fun n => by simp [bitsProd_zero]

theorem turn_spec {slot : ℕ} (w : draw.numbers.Weights) (hw : WeighsG k slot w) (high : Usize)
    (hh : high.val < 2 ^ (k.terms.n.val - w.half.val)) :
    draw.numbers.Weights.turn w high ⦃ w' => WeighsG k slot w' ∧ w'.last = high ⦄ := by
  unfold draw.numbers.Weights.turn
  split
  · refine spec_bind (Refine.SeedEngine.Proof.of_spec w.points) fun e he => ?_
    rw [hw.small.2] at he
    refine spec_bind (cell_spec w.high high (by rw [hw.high.1]; exact hh)) fun a ha => ?_
    refine spec_bind (columnsG he (ha ▸ hw.high.2 _ hh)) fun c hc => ?_
    exact (spec_ok _).2 ⟨⟨hw.small, hw.half, hw.low, hw.high, hc⟩, rfl⟩
  · rename_i c
    exact (spec_ok _).2 ⟨hw, UScalar.eq_of_val_eq (Eq.symm (by simpa using c))⟩

theorem of_spec (hk : Keyed k) {slot i : ℕ} (hi : i < k.sets.val.length) (w : draw.numbers.Weights) (hw : WeighsG k slot w) (U : U32)
    (hU : U.val = setAt k i) : draw.numbers.Weights.of w U ⦃ r w' => WeighsG k slot w' ∧
      IsG (degreeOf k.terms) r fun n => weightG k slot n i ⦄ := by
  have hn := hk.valid.2.2.1
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  have hh := hw.half
  unfold draw.numbers.Weights.of
  step as ⟨j, hj⟩
  have hj : j.val = setAt k i := by rw [hj, ← hU]; scalar_tac
  step as ⟨y, hy⟩
  have hy : y.val = setAt k i / 2 ^ w.half.val := by rw [hy, hj, Nat.shiftRight_eq_div_pow]
  refine spec_bind (turn_spec w hw y (hy ▸ (set_halves hk hi hh).2.1)) fun w' ⟨hw', last⟩ => ?_
  have hh' := hw'.half
  obtain ⟨u1, -, u3⟩ := set_halves hk hi hh'
  step as ⟨j', hj'⟩
  have hj' : j'.val = setAt k i := by rw [hj', ← hU]; scalar_tac
  refine spec_bind (table_shl w'.half (by omega)) fun i1 h1 => ?_
  have := Nat.two_pow_pos w'.half.val
  step as ⟨i2, h2⟩
  step as ⟨x, hx⟩
  have hx : x.val = setAt k i % 2 ^ w'.half.val := by rw [hx, UScalar.val_and, hj', h2, h1, Nat.and_two_pow_sub_one_eq_mod]
  refine spec_bind (cell_spec w'.low x (by rw [hw'.low.1]; omega)) fun a ha => ?_
  refine spec_bind (timesG hw.small.1.bounds.2.1 _ a hw'.columns (by rw [ha, hx]; exact hw'.low.2 _ u1)) fun r hr => ?_
  refine (spec_ok _).2 ⟨hw', isG_congr hr fun n => ?_⟩
  rw [last, hy, hh, ← hh', weightG, ← u3]; rfl

theorem group_spec (_ : Words64) (hk : Keyed k) {slot : ℕ} (_ : slot < k.terms.slots.val) (w : draw.numbers.Weights) (hw : WeighsG k slot w)
    (sets : Slice U32) (e : sets.val = k.sets.val) (held : Slice Usize) (hh : ∀ i ∈ nats held.val, i < k.sets.val.length) (first : Usize)
    (hf : first.val ≤ held.val.length) : draw.numbers.Weights.group w sets held first ⦃ out w' => WeighsG k slot w' ∧ ∀ g < 8, ∀ c < 8,
      weightAt out g c = if first.val + g < held.val.length then wordG k slot (nats held.val)[first.val + g]! c else 0 ⦄ := by
  have big := held.property
  unfold draw.numbers.Weights.group
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : n.val = min 8 (held.val.length - first.val) := by rw [hn]; simp [draw.kernels.GROUP, hi]
  unfold draw.numbers.Weights.group_loop
  refine index_loop _ (fun j (x : draw.numbers.Weights × Array (Array U64 8#usize) 8#usize) => WeighsG k slot x.1 ∧ ∀ g < 8, ∀ c < 8,
    weightAt x.2 g c = if g < j then wordG k slot (nats held.val)[first.val + g]! c else 0) _ _ _ _ (by simp)
    ⟨hw, fun g hg c _ => by rw [weightAt, Gr.repeat_at _ _ hg, Gr.repeat_zero]; simp⟩ ?_ ?_
  · rintro g it it' ⟨v, out⟩ hg ee ⟨h1, h2⟩
    simp only [draw.numbers.Weights.group_loop.body, ee, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (Residue.slice_at_spec held p (by omega)) fun t ht => ?_
    have et : (nats held.val)[first.val + g.val]! = t.val := by rw [Gr.nats_at, ht, hp]
    have tl : t.val < k.sets.val.length := hh _ (by
      rw [← et, getElem!_pos (nats held.val) _ (by simp; omega)]; exact List.getElem_mem _)
    refine spec_bind (Residue.slice_at_spec sets t (e ▸ tl)) fun U hU => ?_
    refine spec_bind (of_spec hk tl v h1 U (by rw [hU, e, setAt, Gr.nats_at])) fun ⟨r, v'⟩ ⟨q1, q2⟩ => ?_
    step as ⟨out', ho⟩
    refine ⟨(v', out'), rfl, q1, fun j hj c hc => ?_⟩
    have := h2 j hj c hc
    simp only [weightAt] at this ⊢
    rw [ho, Array.set_val_eq, table_set _ _ _ _ (by simp; omega)]
    split
    · subst j; rw [if_pos (by omega), et, isG_word h1.small.1 q2]; rfl
    · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨v, out⟩ ee ⟨h1, h2⟩
    simp only [draw.numbers.Weights.group_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun g hg c hc => (h2 g hg c hc).trans (if_congr (by omega) rfl rfl)⟩

end Refine.SeedEngine.Batch.Proof.Num
