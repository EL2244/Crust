import Refine.LargeEngine.Proof.CheckFields.Placed
import Refine.LargeEngine.Proof.Laws.Bit.Words
import Refine.LargeEngine.Proof.Lanes.Words
import Refine.SeedEngine.Proof.K
/-! # Words of bits in the check ring -/
noncomputable section
namespace Refine.LargeEngine.Proof.Fields
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open seed_engine (k.K k.Wide)
open OnBit (R Is val is_at)

theorem bitHuge : Ring.Bit ≠ .Huge := by simp
theorem bitQ : Ring.Bit ≠ .Q := by simp
theorem sub_R (a b : R) : a - b = a + b := CharTwo.sub_eq_add (R := ZMod 2) a b
theorem neg_R (a : R) : -a = a := CharTwo.neg_eq (R := ZMod 2) a
theorem isChk_bits {l : List U64} {d : ℕ} (h : d = 64 * l.length) {y : Chk .Bit} : IsChk .Bit d l y ↔ digits gen (wide l) = y := by
  subst h
  rw [digits_along _ (wide_lt l)]
  refine (and_iff_right (OnBit.reduced l)).trans (Eq.congr_left ?_)
  exact congrArg (along gen _) (funext (OnBit.lane_eq l))
/-- Four words are the element y, and eight words are the sum y. -/
abbrev OneK (a : k.K) (y : Chk .Bit) : Prop := IsChk .Bit 256 a.val y
abbrev SumK (a : k.Wide) (y : Chk .Bit) : Prop := IsChk .Bit 512 a.val y
theorem oneK {a : k.K} {y : Chk .Bit} : OneK a y ↔ elK a = y := isChk_bits (by simp)
theorem wideK {a : k.Wide} {y : Chk .Bit} : SumK a y ↔ sumK a = y := isChk_bits (by simp)
theorem zero_K : OneK seed_engine.k.K.ZERO 0 := oneK.2 elK_zero
theorem see_zero_K (t : ℕ) : see .Bit seed_engine.k.K.ZERO.val t = 0 := by
  by_cases h : t < 256
  · rw [see_of_isChk bitHuge zero_K h, coef_zero_mod bitHuge]
  · exact see_past (by simp [per]; omega)
theorem plus_K (a b : k.K) (x y : Chk .Bit) (ha : OneK a x) (hb : OneK b y) : seed_engine.k.K.plus a b ⦃ r => OneK r (x + y) ⦄ := by
  obtain rfl := oneK.1 ha
  obtain rfl := oneK.1 hb
  exact spec_mono (plusK_spec a b) fun _ => oneK.2
theorem times_K (a b : k.K) (x y : Chk .Bit) (ha : OneK a x) (hb : OneK b y) : seed_engine.k.K.times a b ⦃ r => OneK r (x * y) ⦄ := by
  obtain rfl := oneK.1 ha
  obtain rfl := oneK.1 hb
  exact spec_mono (timesK_spec a b) fun _ => oneK.2
theorem add_product_K (s : k.Wide) (a b : k.K) (e x y : Chk .Bit) (hs : SumK s e) (ha : OneK a x) (hb : OneK b y) :
    seed_engine.k.Wide.add_product s a b ⦃ r => SumK r (e + x * y) ⦄ := by
  obtain rfl := wideK.1 hs
  obtain rfl := oneK.1 ha
  obtain rfl := oneK.1 hb
  exact spec_mono (add_productK_spec s a b) fun _ => wideK.2
theorem plus_see (a b : k.K) : seed_engine.k.K.plus a b ⦃ r => ∀ t < 256, see .Bit r.val t = see .Bit a.val t + see .Bit b.val t ⦄ :=
  have own (a : k.K) : OneK a (along (ex .Bit) 256 (lane .Bit a.val)) := isChk_self (OnBit.reduced _)
  spec_mono (plus_K a b _ _ (own a) (own b)) fun _ h t ht => by
    rw [see_of_isChk bitHuge h ht, coef_add bitHuge, see_of_isChk bitHuge (own a) ht, see_of_isChk bitHuge (own b) ht]
theorem see_words {l : List U64} {f : ℕ → R} (h : ∀ k < l.length, Is l[k]! fun j => f (64 * k + j)) : ∀ t < 64 * l.length, see .Bit l t = f t :=
  (OnBit.became_words rfl h).2.2
theorem see_four (r : k.K) {f : ℕ → R} (h : ∀ k < 4, Is r.val[k]! fun j => f (64 * k + j)) : ∀ t < 256, see .Bit r.val t = f t :=
  fun t ht => see_words (fun k hk => h k (by simpa using hk)) t (by simpa using ht)

theorem all_spec (s : U64) : check.ring.all s ⦃ m => Is m fun _ => s.val ⦄ := by
  simp only [check.ring.all, lift, bind_tc_ok, core.hint.black_box, spec_ok]
  intro j hj
  rw [core.num.U64.wrapping_sub_val_eq, OnBit.low, ← OnBit.val_low, Nat.testBit_zero, Scalar.size_eq]
  rcases Nat.mod_two_eq_zero_or_one s.val with e | e <;> rw [e]
  · simp
  · rw [show ((0#u64).val + (2 ^ UScalarTy.U64.numBits - 1)) % 2 ^ UScalarTy.U64.numBits = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp [hj]
theorem and_spec (a : k.K) (m : U64) (v : R) (hm : Is m fun _ => v) :
    check.ring.and a m ⦃ r => ∀ t < 256, see .Bit r.val t = see .Bit a.val t * v ⦄ := by
  unfold check.ring.and
  refine spec_bind (Turns.array_at a 0#usize (by simp)) fun _ e0 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Turns.array_at a 1#usize (by simp)) fun _ e1 => spec_bind (Turns.array_at a 2#usize (by simp)) fun _ e2 =>
    spec_bind (Turns.array_at a 3#usize (by simp)) fun _ e3 => (spec_ok _).2 (see_four _ fun k hk => ?_)
  subst e0 e1 e2 e3
  interval_cases k <;> exact (is_at _ _).and hm
theorem scaled_K {a r : k.K} {x : Chk .Bit} {v : ℤ} (ha : OneK a x) (h : ∀ t < 256, see .Bit r.val t = see .Bit a.val t * v) : OneK r (x * v) :=
  isChk_of_coef bitHuge (OnBit.reduced _) fun t ht => by rw [h t ht, mul_comm x, coef_scale bitHuge, see_of_isChk bitHuge ha ht, mul_comm]
theorem masked_K (a : k.K) (x : Chk .Bit) (ha : OneK a x) (m s : U64) (v : ℤ) (hs : IsValue .Bit s v) (hm : Is m fun _ => s.val) :
    check.ring.and a m ⦃ r => OneK r (x * v) ⦄ := spec_mono (and_spec a m _ (hs.2 ▸ hm)) fun _ => scaled_K ha

theorem window_spec (x : Array U64 9#usize) (i p : Usize) (hp : p.val = 128 ∨ p.val = 256) (hi : i.val ≤ p.val) :
    check.ring.window x i p ⦃ r => ∀ t < 256, see .Bit r.val t = if t < p.val then see .Bit x.val (i.val + t) else 0 ⦄ := by
  have l : x.val.length = 9 := by simp
  unfold check.ring.window check.ring.window_loop
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  step as ⟨n, hn⟩
  refine spec_bind (fill_loop _ (fun k v => Is v fun j => see .Bit x.val (i.val + (64 * k + j))) _ _ _ (by simp) (by scalar_tac) ?_ ?_)
    fun r hr => (spec_ok _).2 (see_four r fun k hk => ?_)
  · rintro k it it' o - hk e - -
    have : w.val + k.val + 1 < 9 ∧ k.val < 4 := by omega
    simp only [check.ring.window_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    step as ⟨d, hd⟩
    step as ⟨v2, hv2⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨z, fun j hj => ?_, by rw [ho']⟩
    beta_reduce
    rw [OnBit.see_eq, hz, UScalar.val_or, Nat.testBit_or, Copy.shl_bit hv2 j hj, hu1, Nat.testBit_shiftRight]
    congr 1
    by_cases c2 : s.val + j < 64
    · rw [hu, Copy.bit_at _ _ _ _ c2, show 64 * a.val + (s.val + j) = i.val + (64 * k.val + j) by omega]
      by_cases c3 : d.val ≤ j
      · rw [Copy.shl_bit hv1 _ (by omega), show j - d.val = 0 by omega]; simp
      · simp [c3]
    · have : u.val < 2 ^ 64 := u.hBounds
      rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), decide_eq_true (by omega),
        Copy.shl_bit hv1 _ (by omega), decide_eq_true (by omega), hv, Copy.bit_at _ _ _ _ (by omega)]
      simp only [Bool.false_or, Bool.true_and]
      congr 1
      omega
  · rintro it it' o e
    simp [check.ring.window_loop.body, e]
  · by_cases c : k < n.val
    · exact (hr.1 k (by simp) c).congr fun j hj => (if_pos (by omega)).symm
    · rw [hr.2 k (.inr (by omega)), Array.repeat_val, getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]
      intro j hj
      beta_reduce
      rw [if_neg (by omega)]
      simp [OnBit.val_false]

/-- Word i of plane d. -/
def cell {N : Usize} (x : Array (Array U64 N) 8#usize) (d i : ℕ) : U64 := (x.val[d]!).val[i]!
theorem cell_set {N : Usize} (x : Array (Array U64 N) 8#usize) (d i : Usize) (hd : d.val < 8) (hi : i.val < N.val) {a : Array U64 N} {v : U64}
    (ha : a.val = (x.val[d.val]!).val.set i.val v) (d' i' : ℕ) : cell (x.set d a) d' i' = if d' = d.val ∧ i' = i.val then v else cell x d' i' := by
  rw [cell, Array.set_val_eq, Turns.get_set _ _ _ (by simpa using hd)]
  by_cases c : d' = d.val
  · rw [if_pos c, ha, Turns.get_set _ _ _ (by simpa using hi), cell, c]; simp
  · simp [c, cell]
theorem lend {T : Type} [Inhabited T] {N : Usize} (x : Array T N) (d : Usize) (h : d.val < N.val) :
    Array.index_mut_usize x d ⦃ a back => a = x.val[d.val]! ∧ back = x.set d ⦄ :=
  spec_mono (Array.index_mut_usize_spec x d (by simpa using h)) fun _ e => ⟨by rw [e.1, getElem!_pos], e.2⟩
theorem double_words {N : Usize} (x : Array (Array U64 N) 8#usize) : check.ring.double_bits x ⦃ r => ∀ d < 8, ∀ i < N.val,
    cell r d i = if d = 1 ∨ d = 3 ∨ d = 4 then cell x ((d + 7) % 8) i ^^^ cell x 7 i else cell x ((d + 7) % 8) i ⦄ := by
  unfold check.ring.double_bits check.ring.double_bits_loop
  refine spec_bind (Turns.array_at x 7#usize (by simp)) fun _ e7 => spec_bind (Turns.array_at x 0#usize (by simp)) fun _ e0 =>
    spec_bind (Turns.array_at x 1#usize (by simp)) fun _ e1 => spec_bind (Turns.array_at x 2#usize (by simp)) fun _ e2 =>
    spec_bind (Turns.array_at x 3#usize (by simp)) fun _ e3 => spec_bind (Turns.array_at x 4#usize (by simp)) fun _ e4 =>
    spec_bind (Turns.array_at x 5#usize (by simp)) fun _ e5 => spec_bind (Turns.array_at x 6#usize (by simp)) fun _ e6 => ?_
  subst e0 e1 e2 e3 e4 e5 e6 e7
  refine index_loop _ (fun k r => ∀ d < 8, ∀ i < N.val, cell r d i =
    if (d = 1 ∨ d = 3 ∨ d = 4) ∧ i < k then cell x ((d + 7) % 8) i ^^^ cell x 7 i else cell x ((d + 7) % 8) i) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro d hd i _
    rw [if_neg (by simp)]
    interval_cases d <;> rfl
  · rintro i it it' o hi e h
    simp only [check.ring.double_bits_loop.body, e, bind_tc_ok, lift, uncurry]
    obtain ⟨a7, top, e7⟩ := spec_imp_exists (Turns.array_at x 7#usize (by simp))
    obtain ⟨y, word, ey⟩ := spec_imp_exists (Turns.array_at a7 i hi)
    simp only [top, word, bind_tc_ok]
    obtain rfl : y = cell x 7 i.val := by rw [ey, e7]; rfl
    refine spec_bind (Turns.array_at o 1#usize (by simp)) fun _ a1 => spec_bind (Turns.array_at _ i hi) fun _ b1 =>
      spec_bind (lend o 1#usize (by simp)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Turns.array_put _ i _ hi) fun p1 c1 => spec_bind (Turns.array_at _ 3#usize (by simp)) fun _ a3 =>
      spec_bind (Turns.array_at _ i hi) fun _ b3 => spec_bind (lend _ 3#usize (by simp)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Turns.array_put _ i _ hi) fun p3 c3 => spec_bind (Turns.array_at _ 4#usize (by simp)) fun _ a4 =>
      spec_bind (Turns.array_at _ i hi) fun _ b4 => spec_bind (lend _ 4#usize (by simp)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Turns.array_put _ i _ hi) fun p4 c4 => (spec_ok _).2 ⟨_, rfl, fun d hd j hj => ?_⟩
    subst a1 a3 a4 b1 b3 b4
    have s1 := cell_set o 1#usize i (by simp) hi c1
    have s3 := cell_set _ 3#usize i (by simp) hi c3
    have s4 := cell_set _ 4#usize i (by simp) hi c4
    change ∀ d' i', _ = if d' = 1 ∧ _ then cell o 1 i.val ^^^ _ else _ at s1
    change ∀ d' i', _ = if d' = 3 ∧ _ then cell _ 3 i.val ^^^ _ else _ at s3
    change ∀ d' i', _ = if d' = 4 ∧ _ then cell _ 4 i.val ^^^ _ else _ at s4
    simp only [s4, s3, s1, h d hd j hj, h 1 (by omega) _ hi, h 3 (by omega) _ hi, h 4 (by omega) _ hi]
    by_cases c : j = i.val
    · subst c; interval_cases d <;> simp
    · simp only [c, and_false, if_false, show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' o e h
    simp only [check.ring.double_bits_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun d hd i hi => by simpa [hi] using h d hd i hi⟩
/-- Eight planes that show the points of g times z^c. -/
def Turn (g : Grid) (c : ℕ) (x : Array (Array U64 9#usize) 8#usize) : Prop := ∀ d < 8, Shows .Bit g.count (x.val[d]!).val (turned .Bit g c d)
theorem double_turn (g : Grid) (c : ℕ) (x : Array (Array U64 9#usize) 8#usize) (h : Turn g c x) :
    check.ring.double_bits x ⦃ Turn g (c + 1) ⦄ := by
  refine spec_mono (double_words x) fun r hr d hd => ⟨OnBit.reduced _, fun t ht => ?_⟩
  have old (e : ℕ) (he : e < 8) := (h e he).2 t (by simpa using ht)
  have new : see .Bit (r.val[d]!).val t = see .Bit (x.val[(d + 7) % 8]!).val t +
      if d = 1 ∨ d = 3 ∨ d = 4 then see .Bit (x.val[7]!).val t else 0 := by
    refine see_words (f := fun t => see .Bit (x.val[(d + 7) % 8]!).val t + if d = 1 ∨ d = 3 ∨ d = 4 then see .Bit (x.val[7]!).val t else 0)
      (fun k hk => ?_) t ht
    rw [show (r.val[d]!).val[k]! = _ from hr d hd k (by simpa using hk)]
    split
    · exact (is_at _ _).xor (is_at _ _)
    · exact (is_at _ _).congr fun _ _ => (add_zero _).symm
  rw [new, old _ (by omega), old 7 (by omega)]
  split
  · rw [turned_succ bitQ g c t hd, twice, Int.cast_sub, sub_R]
    interval_cases d <;> simp
  · simp

theorem add_and_spec (o : Array k.K 8#usize) (x : k.K) (y : Array (Array U64 9#usize) 8#usize) : check.ring.add_and o x y ⦃ r =>
    ∀ d < 8, ∀ t < 256, see .Bit (r.val[d]!).val t = see .Bit (o.val[d]!).val t + see .Bit x.val t * see .Bit (y.val[d]!).val t ⦄ := by
  unfold check.ring.add_and check.ring.add_and_loop
  refine index_loop _ (fun n (s : Array k.K 8#usize × k.K) => s.2 = x ∧ ∀ d < 8, ∀ t < 256, see .Bit (s.1.val[d]!).val t =
    see .Bit (o.val[d]!).val t + if d < n then see .Bit x.val t * see .Bit (y.val[d]!).val t else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, x⟩ hd e ⟨rfl, h⟩
    dsimp only at h
    obtain ⟨yd, row, ey⟩ := spec_imp_exists (Turns.array_at y d hd)
    simp only [check.ring.add_and_loop.body, e, bind_tc_ok, lift, uncurry, row]
    refine spec_bind (Turns.array_at s d hd) fun _ e => spec_bind (Turns.array_at _ 0#usize (by simp)) fun _ a0 =>
      spec_bind (Turns.array_at _ 0#usize (by simp)) fun _ b0 => spec_bind (Turns.array_at _ 1#usize (by simp)) fun _ a1 =>
      spec_bind (Turns.array_at _ 1#usize (by simp)) fun _ b1 => spec_bind (Turns.array_at _ 2#usize (by simp)) fun _ a2 =>
      spec_bind (Turns.array_at _ 2#usize (by simp)) fun _ b2 => spec_bind (Turns.array_at _ 3#usize (by simp)) fun _ a3 =>
      spec_bind (Turns.array_at _ 3#usize (by simp)) fun _ b3 => spec_bind (plus_see _ _) fun v hv =>
      spec_bind (Turns.array_put s d v hd) fun s' hs' => (spec_ok _).2 ⟨_, rfl, rfl, fun c hc t ht => ?_⟩
    subst e a0 b0 a1 b1 a2 b2 a3 b3 ey
    dsimp only
    rw [hs', Turns.get_set _ _ _ (by simpa using hd)]
    split
    · subst c
      rw [hv t ht, h _ hc t ht, if_neg (lt_irrefl _), add_zero, if_pos (by omega)]
      refine congrArg _ (see_four _ (f := fun t => see .Bit x.val t * see .Bit (y.val[d.val]!).val t) (fun k hk => ?_) t ht)
      interval_cases k <;> exact (is_at _ _).and (is_at _ _)
    · rw [h c hc t ht]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨s, _⟩ e ⟨rfl, h⟩
    simp only [check.ring.add_and_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun d hd t ht => by simpa [hd] using h d hd t ht⟩

theorem add_windows_spec (o : Array k.K 8#usize) (x : Array (Array U64 9#usize) 8#usize) (i p : Usize) (m : U64) (v : R)
    (hp : p.val = 128 ∨ p.val = 256) (hi : i.val ≤ p.val) (hm : Is m fun _ => v) : check.ring.add_windows o x i p m ⦃ r => ∀ d < 8, ∀ t < 256,
      see .Bit (r.val[d]!).val t = see .Bit (o.val[d]!).val t + (if t < p.val then see .Bit (x.val[d]!).val (i.val + t) else 0) * v ⦄ := by
  unfold check.ring.add_windows check.ring.add_windows_loop
  refine spec_mono (fill_loop _ (fun d (u : k.K) => ∀ t < 256, see .Bit u.val t = see .Bit (o.val[d]!).val t +
    (if t < p.val then see .Bit (x.val[d]!).val (i.val + t) else 0) * v) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr d hd => hr.1 d (by simp) hd
  · rintro d it it' s - hd e - same
    simp only [check.ring.add_windows_loop.body, e, bind_tc_ok]
    refine spec_bind (Turns.array_at s d hd) fun _ e1 => spec_bind (Turns.array_at x d hd) fun _ e2 =>
      spec_bind (window_spec _ i p hp hi) fun w hw => spec_bind (and_spec w m v hm) fun u hu => spec_bind (plus_see _ u) fun z hz => ?_
    step as ⟨s', hs'⟩
    exact ⟨z, fun t ht => by rw [hz t ht, hu t ht, hw t ht, e1, e2, same _ (.inr le_rfl)], by rw [hs']⟩
  · rintro it it' s e
    simp [check.ring.add_windows_loop.body, e]

end Refine.LargeEngine.Proof.Fields
