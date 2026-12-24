import Refine.GlazeLasting.Proof.Trees.Level
/-! # From one level to the next -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Finset
open Common (Bytes)
open Mldsa (read)
open GlazeJoined (zeros)

abbrev Halves := Std.Array (Std.Array W4 5#usize) 2#usize
def half (h : Halves) (s w l : ℕ) : ℕ := cell h.val[s]!.val w l
theorem half_set (h : Halves) (s w l : Usize) (z : U64) (hs : s.val < 2) (hw : w.val < 5) (hl : l.val < 4) (s' w' l') :
    half (h.set s (h.val[s.val]!.set w (h.val[s.val]!.val[w.val]!.set l z))) s' w' l' =
      if s' = s.val ∧ w' = w.val ∧ l' = l.val then z.val else half h s' w' l' := by
  unfold half
  rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hs)]
  split
  · subst s'; rw [Array.set_val_eq, cell_set _ _ _ _ (by simpa using hw) hl]; simp
  · simp [*]
/-- Two writes, into both halves. -/
theorem half_two (h : Halves) (w l : Usize) (y z : U64) (hw : w.val < 5) (hl : l.val < 4) (s' w' l') :
    let g : Halves := h.set 0#usize (h.val[(0#usize).val]!.set w (h.val[(0#usize).val]!.val[w.val]!.set l y))
    half (g.set 1#usize (g.val[(1#usize).val]!.set w (g.val[(1#usize).val]!.val[w.val]!.set l z))) s' w' l' =
      if w' = w.val ∧ l' = l.val ∧ s' = 1 then z.val else if w' = w.val ∧ l' = l.val ∧ s' = 0 then y.val else half h s' w' l' := by
  intro g
  rw [half_set _ _ _ _ _ (by decide) hw hl, half_set _ _ _ _ _ (by decide) hw hl]
  exact if_congr (by show _ = 1 ∧ _ ↔ _; omega) rfl (if_congr (by show _ = 0 ∧ _ ↔ _; omega) rfl rfl)

theorem words_loop (four : lanes.Sponges 4#usize) {m : U64} {b : ℕ} (hb : b ≤ 1) (hm : Mask m (b = 1)) (h : Halves) (l : Usize) (hl : l.val < 4) :
    trees.Level.grow_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ four m h l ⦃ r => r.1 = four ∧
      (∀ w < 4, half r.2 0 w l.val = cell four.state.val (4 * b + w) l.val ∧ half r.2 1 w l.val = cell four.state.val (4 * (1 - b) + w) l.val) ∧
      ∀ s w l', l' ≠ l.val → half r.2 s w l' = half h s w l' ⦄ := by
  unfold trees.Level.grow_loop0_loop0_loop0
  refine index_loop _ (fun j (r : Halves) =>
    (∀ w < j, half r 0 w l.val = cell four.state.val (4 * b + w) l.val ∧ half r 1 w l.val = cell four.state.val (4 * (1 - b) + w) l.val) ∧
      ∀ s w l', l' ≠ l.val → half r s w l' = half h s w l') _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro w it it' r hw e ⟨h1, h2⟩
    have hw : w.val < 4 := hw
    obtain ⟨w4, e4, h4⟩ := spec_imp_exists (Usize.add_spec (x := 4#usize) (y := w) (by scalar_tac))
    have h4 : w4.val = 4 + w.val := h4
    simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.Level.grow_loop0_loop0_loop0.body, e, uncurry_apply_pair, e4, bind_tc_ok, arr_at, arr_up, arr_mut, lift,
      hm.swap_left, hm.swap_right]
    refine (spec_ok _).2 ⟨_, rfl, fun w' hw' => ?_, fun s w' l' n => by rw [half_two _ _ _ _ _ (by omega) hl, if_neg (by omega), if_neg (by omega), h2 _ _ _ n]⟩
    rw [half_two _ _ _ _ _ (by omega) hl, half_two _ _ _ _ _ (by omega) hl]
    by_cases c : w' = w.val
    · subst c
      simp only [true_and, zero_ne_one, if_true, if_false, h4]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> simp [cell]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact h1 _ (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [trees.Level.grow_loop0_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩

/-- The halves hold the children of lane l. -/
def Split (four : lanes.Sponges 4#usize) (b : ℕ) (ind : W4) (h : Halves) (l : ℕ) : Prop :=
  (∀ w < 4, half h 0 w l = cell four.state.val (4 * b + w) l ∧ half h 1 w l = cell four.state.val (4 * (1 - b) + w) l) ∧
    (ind.val[l]!.val < 2 ^ 48 → half h 0 4 l = 2 * ind.val[l]!.val + b ∧ half h 1 4 l = 2 * ind.val[l]!.val + (1 - b))
theorem lanes_loop (four : lanes.Sponges 4#usize) {m bit : U64} (hb : bit.val ≤ 1) (hm : Mask m (bit.val = 1)) (ind : W4) (h : Halves) :
    trees.Level.grow_loop0_loop0 ⟨0#usize, 4#usize⟩ four bit m ind h ⦃ r => ∀ l < 4, Split four bit.val ind r.2 l ⦄ := by
  unfold trees.Level.grow_loop0_loop0
  refine index_loop _ (fun j (r : lanes.Sponges 4#usize × Halves) => r.1 = four ∧ ∀ l < j, Split four bit.val ind r.2 l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨_, r⟩ hl e ⟨rfl, h1⟩
    have hl : l.val < 4 := hl
    simp only [trees.Level.grow_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
    refine spec_bind (words_loop _ hb hm r l hl) ?_
    rintro ⟨_, g⟩ ⟨rfl, g1, g2⟩
    obtain ⟨i1, e1, v1, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec ind.val[l.val]! 1#i32 (by decide) (by decide))
    simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [uncurry_apply_pair, bind_tc_ok, arr_at, arr_up, arr_mut, lift, e1]
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun l' hl' => ?_⟩
    unfold Split
    simp only [half_two _ _ _ _ _ (show (4#usize).val < 5 by decide) hl]
    simp only [show (4#usize).val = 4 from rfl]
    dsimp only at h1 g1 g2
    by_cases c : l' = l.val
    · subst c
      refine ⟨fun w hw => by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact g1 w hw, fun s => ?_⟩
      have s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      have v1 : i1.val = ind.val[l.val]!.val * 2 ^ 1 := by rw [v1, Nat.shiftLeft_eq, s64]; exact Nat.mod_eq_of_lt (by show _ * 2 ^ 1 < _; omega)
      have x : (bit ^^^ 1#u64).val = 1 - bit.val := by
        rw [UScalar.val_xor]; rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with e | e <;> rw [e] <;> rfl
      have o (y : U64) (hy : y.val ≤ 1) : (i1 ||| y).val = 2 * ind.val[l.val]!.val + y.val := by
        rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 1) (by omega) v1]; ring
      simp only [true_and, zero_ne_one, if_true, if_false]
      rw [o _ hb, o _ (by omega), x]
      exact ⟨rfl, rfl⟩
    · simp only [c, false_and, and_false, if_false, g2 _ _ _ c]
      exact h1 _ (by omega)
  · rintro it it' ⟨_, r⟩ e ⟨rfl, h1⟩
    simp only [trees.Level.grow_loop0_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

theorem put_four (v : alloc.vec.Vec U64) {sz w q : ℕ} (a : W4) (hv : v.val.length = 5 * sz) (hw : w < 5) (hq : q + 4 ≤ sz) (w' j) (hj : j < sz) :
    wd (v.val.setSlice! (w * sz + q) a.val) sz w' j = if w' = w ∧ q ≤ j ∧ j < q + 4 then a.val[j - q]!.val else wd v.val sz w' j := by
  have b := slot_lt (n := sz) hw hq
  have la : a.val.length = 4 := by simpa using a.property
  unfold wd
  split
  · next c => rw [c.1, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]; congr 2; omega
  · next c =>
    rcases lt_trichotomy w' w with k | rfl | k
    · have := slot_lt (n := sz) k (le_of_lt hj)
      have : w' * sz + j ≠ w * sz + 0 := by rw [Ne, slot_inj hj (by omega)]; omega
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · by_cases j < q
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
    · have := slot_lt (n := sz) k hq
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
theorem copy_loop (size n p : Usize) (v : alloc.vec.Vec U64) (h : Halves) (hv : v.val.length = 5 * size.val) (hs : size.val ≤ 2 ^ 11)
    (hp : p.val + n.val + 4 ≤ size.val) : trees.Level.grow_loop0_loop1 ⟨0#usize, 5#usize⟩ size v n p h ⦃ r => r.val.length = 5 * size.val ∧ ∀ w < 5, ∀ j < size.val,
      wd r.val size.val w j = if p.val + n.val ≤ j ∧ j < p.val + n.val + 4 then half h 1 w (j - (p.val + n.val))
        else if p.val ≤ j ∧ j < p.val + 4 then half h 0 w (j - p.val) else wd v.val size.val w j ⦄ := by
  unfold trees.Level.grow_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = 5 * size.val ∧ ∀ w, ∀ j < size.val,
      wd r.val size.val w j = if w < k ∧ p.val + n.val ≤ j ∧ j < p.val + n.val + 4 then half h 1 w (j - (p.val + n.val))
        else if w < k ∧ p.val ≤ j ∧ j < p.val + 4 then half h 0 w (j - p.val) else wd v.val size.val w j) _ _ _ _ (by simp) ⟨hv, by simp⟩ ?_ ?_
  · rintro w it it' r hw e ⟨h1, h2⟩
    have hw : w.val < 5 := hw
    have b := slot_lt (n := size.val) hw hp
    have := big
    simp (disch := first | omega | decide | (simp only [UScalar.ofNatCore_val_eq, Slice.set_val_eq, List.length_set]; omega)) only [trees.Level.grow_loop0_loop1.body, e, uncurry_apply_pair, bind_tc_ok, arr_at, lift, sec_mut]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with alloc.vec.Vec.index_mut_Range_spec r ⟨i1, i4⟩ (by scalar_tac) (by show i4.val ≤ r.val.length; omega) as ⟨s1, back, _, l1, hb⟩
    step as ⟨s3, e3'⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have lb : (back s3).val.length = 5 * size.val := by rw [hb]; simpa using h1
    step with alloc.vec.Vec.index_mut_Range_spec (back s3) ⟨i7, i11⟩ (by scalar_tac) (by show i11.val ≤ (back s3).val.length; omega) as ⟨s5, back', _, l5, hb'⟩
    step as ⟨s7, e7'⟩
    refine ⟨_, rfl, by rw [hb']; simpa using lb, fun w' j hj => ?_⟩
    have u : (back' s7).val = (back s3).val.setSlice! (w.val * size.val + (p.val + n.val)) h.val[1]!.val[w.val]!.val := by
      rw [hb', e7', show i7.val = w.val * size.val + (p.val + n.val) by omega]; simp [alloc.vec.Vec.setSlice!]; rfl
    have u' : (back s3).val = r.val.setSlice! (w.val * size.val + p.val) h.val[0]!.val[w.val]!.val := by
      rw [hb, e3', show i1.val = w.val * size.val + p.val by omega]; simp [alloc.vec.Vec.setSlice!]; rfl
    rw [u, put_four _ _ lb hw hp _ _ hj, u', put_four _ _ h1 hw (by omega) _ _ hj, h2 _ _ hj]
    by_cases c : w' = w.val
    · subst c; simp only [true_and, lt_irrefl, false_and, if_false, Nat.lt_succ_self]; rfl
    · simp only [c, false_and, if_false]
      exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [trees.Level.grow_loop0_loop1.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun w hw j hj => by simpa [hw] using h2 w j hj⟩

variable [Sponges.Laws] {lv : trees.Level} {sz c l : ℕ} {I : ℕ → ℕ} {X : ℕ → Bytes}
/-- The children of place p lie at p, on the side bit, and at p + 2^l. -/
theorem grow_spec' (h64 : Glaze.Words64) (h : LevelAt lv sz c l I X) (four : lanes.Sponges 4#usize) {n N} (hn : IsNames n N) (bit : U64) (hb : bit.val ≤ 1)
    (hc : c < 256) (hl : 2 ^ (l + 1) ≤ sz) (hI : ∀ p < 2 ^ l, I p < 2 ^ 48) : trees.Level.grow lv four n bit ⦃ r => LevelAt r.1 sz c (l + 1)
      (fun p => if p < 2 ^ l then 2 * I p + bit.val else 2 * I (p - 2 ^ l) + (1 - bit.val))
      fun p => if p < 2 ^ l then child N c l (2 * I p + bit.val) (X p) else child N c l (2 * I (p - 2 ^ l) + (1 - bit.val)) (X (p - 2 ^ l)) ⦄ := by
  unfold trees.Level.grow
  have hs := h.high; have lo := h.low; have := big
  have l10 : l ≤ 10 := by
    by_contra k
    have : 2 ^ 12 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have e1 := h.level
  step with one_shl h64 lv.level (by omega) as ⟨m, hm⟩
  rw [e1] at hm
  step as ⟨i, hi⟩
  have M : Mask i (bit.val = 1) := Mask.of_val (by rw [hi, UScalarTy.U64_numBits_eq]; split <;> omega)
  step as ⟨turn, ht⟩
  subst ht
  rw [pow_succ] at hl
  have four_dvd : 2 ^ l < 4 ∨ 4 ∣ 2 ^ l := by
    rcases l with _ | _ | l
    exacts [.inl (by norm_num), .inl (by norm_num), .inr ⟨2 ^ l, by ring⟩]
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec U64 × lanes.Sponges 4#usize) => r.1.val.length = 5 * sz ∧ ∀ q < 2 ^ l,
      (wd r.1.val sz 4 q = 2 * I q + bit.val ∧ nodeAt r.1.val sz q = child N c l (2 * I q + bit.val) (X q)) ∧
      wd r.1.val sz 4 (q + 2 ^ l) = 2 * I q + (1 - bit.val) ∧ nodeAt r.1.val sz (q + 2 ^ l) = child N c l (2 * I q + (1 - bit.val)) (X q)) ?_ ?_
  · unfold trees.Level.grow_loop0
    refine loop.spec_decr_nat (fun x => 2 ^ l + 4 - x.2.2.val) (fun (x : alloc.vec.Vec U64 × lanes.Sponges 4#usize × Usize) =>
      x.1.val.length = 5 * sz ∧ 4 ∣ x.2.2.val ∧ x.2.2.val < 2 ^ l + 4 ∧ ∀ q < 2 ^ l, (q < x.2.2.val →
        (wd x.1.val sz 4 q = 2 * I q + bit.val ∧ nodeAt x.1.val sz q = child N c l (2 * I q + bit.val) (X q)) ∧
        wd x.1.val sz 4 (q + 2 ^ l) = 2 * I q + (1 - bit.val) ∧ nodeAt x.1.val sz (q + 2 ^ l) = child N c l (2 * I q + (1 - bit.val)) (X q)) ∧
        (x.2.2.val ≤ q → wd x.1.val sz 4 q = I q ∧ nodeAt x.1.val sz q = X q)) _ _ _ ?_
      ⟨h.len, by simp, by simp, fun q hq => ⟨by simp, fun _ => h.holds q hq⟩⟩
    rintro ⟨v, f, p⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [trees.Level.grow_loop0.body]
    split
    · next lt =>
      have lt : p.val < 2 ^ l := hm ▸ lt
      have rm : p.val + 2 ^ l + 4 ≤ sz := by omega
      refine spec_bind (start_spec (lv := ⟨lv.tree, lv.level, lv.size, v⟩) (sz := sz) ⟨h.size, h1, lo, hs⟩ f hn.1 p (by omega)
        (by rw [← h.tree] at hc; exact hc) (by show lv.level.val < 256; omega)) ?_
      rintro ⟨ind, f1⟩ st
      dsimp only at st
      rw [h.tree, e1] at st
      simp only [uncurry_apply_pair]
      refine spec_bind (lanes_loop f1 hb M ind _) ?_
      rintro ⟨f2, hv⟩ sp
      dsimp only at sp
      simp only [uncurry_apply_pair]
      have cp := copy_loop lv.size m p v hv (by rw [h.size]; exact h1) (by rw [h.size]; exact hs) (by rw [h.size, hm]; exact rm)
      rw [h.size, hm] at cp
      step with cp as ⟨v', c1, c2⟩
      step as ⟨p1, hp1⟩
      have hp1 : p1.val = p.val + 4 := hp1
      refine ⟨c1, by omega, by omega, fun q hq => ⟨fun lq => ?_, fun gq => ?_⟩, by omega⟩
      · by_cases o : q < p.val
        · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (h4 q hq).1 o
          have k1 (w) (hw : w < 5) : wd v'.val sz w q = wd v.val sz w q := by rw [c2 w hw q (by omega), if_neg (by omega), if_neg (by omega)]
          have k2 (w) (hw : w < 5) : wd v'.val sz w (q + 2 ^ l) = wd v.val sz w (q + 2 ^ l) := by
            rw [c2 w hw _ (by omega), if_neg (by omega), if_neg (by omega)]
          exact ⟨(k1 4 (by omega)).trans a1, (nodeAt_congr fun w hw => k1 w (by omega)).trans a2, (k2 4 (by omega)).trans a3,
            (nodeAt_congr fun w hw => k2 w (by omega)).trans a4⟩
        · obtain ⟨j, rfl⟩ : ∃ j, q = p.val + j := ⟨q - p.val, by omega⟩
          have hj : j < 4 := by omega
          obtain ⟨a1, a2⟩ := (h4 _ hq).2 (by omega)
          obtain ⟨s1, s2⟩ := st j hj
          obtain ⟨t1, t2⟩ := sp j hj
          rw [a1] at s1 s2
          rw [a2] at s2
          have s2 := s2 (hI _ hq)
          rw [s1] at t2
          have t2 := t2 (hI _ hq)
          have k1 (w) (hw : w < 5) : wd v'.val sz w (p.val + j) = half hv 0 w j := by
            rw [c2 w hw _ (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
          have k2 (w) (hw : w < 5) : wd v'.val sz w (p.val + j + 2 ^ l) = half hv 1 w j := by
            rw [c2 w hw _ (by omega), if_pos (by omega)]; congr 1; omega
          have nd (b) (hb : b ≤ 1) (q) (k : ∀ w < 4, wd v'.val sz w q = cell f1.state.val (4 * b + w) j) :
              nodeAt v'.val sz q = child N c l (2 * I (p.val + j) + b) (X (p.val + j)) := by
            rw [child, show (2 * I (p.val + j) + b) / 2 = I (p.val + j) by omega, show (2 * I (p.val + j) + b) % 2 = b by omega, ← read_four]
            refine List.flatMap_congr fun w hw => ?_
            have hw := List.mem_range.1 hw
            rw [k w hw, cell, Sponges.Laws.words s2 (by omega)]
            congr 3; omega
          exact ⟨(k1 4 (by omega)).trans t2.1, nd _ hb _ fun w hw => (k1 w (by omega)).trans (t1 w hw).1, (k2 4 (by omega)).trans t2.2,
            nd _ (by omega) _ fun w hw => (k2 w (by omega)).trans (t1 w hw).2⟩
      · obtain ⟨a1, a2⟩ := (h4 q hq).2 (by omega)
        have k1 (w) (hw : w < 5) : wd v'.val sz w q = wd v.val sz w q := by rw [c2 w hw q (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨(k1 4 (by omega)).trans a1, (nodeAt_congr fun w hw => k1 w (by omega)).trans a2⟩
    · next ge =>
      have ge : ¬ p.val < 2 ^ l := hm ▸ ge
      exact (spec_ok _).2 ⟨h1, fun q hq => (h4 q hq).1 (by omega)⟩
  · rintro ⟨v, f⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair]
    step as ⟨l1, e⟩
    refine ⟨⟨h.size, h1, lo, hs⟩, h.tree, by rw [← e1]; exact e, fun p hp => ?_⟩
    rw [pow_succ] at hp
    dsimp only
    split
    · exact (h2 p ‹_›).1
    · have := (h2 (p - 2 ^ l) (by omega)).2
      rwa [Nat.sub_add_cancel (by omega)] at this

omit [Sponges.Laws] in
theorem ix_small {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) {b : ℕ} (hl : l < b) (hs : 2 ^ b ≤ sz) (hh : sz ≤ 2 ^ 11) :
    2 ^ (l + 1) ≤ sz ∧ ∀ p < 2 ^ l, ix bit l p < 2 ^ 48 := by
  have : 2 ^ (l + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hl
  refine ⟨by omega, fun p _ => ?_⟩
  have := ix_lt hb l p
  rw [pow_succ] at *; omega
theorem of_root_spec (h64 : Glaze.Words64) (b t : Usize) (h : Room lv sz) (hs : 2 ^ b.val ≤ sz) (four : lanes.Sponges 4#usize) {n N} (hn : IsNames n N)
    (ht : t.val < 256) (root : Slice U8) (hr : root.val.length = 32) : trees.Level.of_root lv four n b t root ⦃ r =>
      LevelAt r.1 sz t.val b.val (ix (fun _ => 0) b.val) fun p => node N t.val (bytes root.val) b.val (ix (fun _ => 0) b.val p) ⦄ := by
  unfold trees.Level.of_root
  step with restart_spec h t root hr.ge as ⟨l0, h0⟩
  unfold trees.Level.of_root_loop
  refine index_loop _ (fun j (r : trees.Level × lanes.Sponges 4#usize) =>
    LevelAt r.1 sz t.val j (ix (fun _ => 0) j) fun p => node N t.val (bytes root.val) j (ix (fun _ => 0) j p)) _ _ _ _ (by simp)
    (h0.congr fun p _ => ⟨rfl, List.take_of_length_le (by simp [hr])⟩) ?_ ?_
  · rintro j it it' ⟨r, f⟩ hj e hr
    have p := ix_small (bit := fun _ => 0) (by simp) (sz := sz) (b := b.val) (l := j.val) hj hs h.high
    simp only [trees.Level.of_root_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    refine spec_bind (grow_spec' h64 hr f hn 0#u64 (by decide) ht p.1 p.2) ?_
    rintro ⟨r', f'⟩ h'
    refine (spec_ok _).2 ⟨_, rfl, h'.congr fun p hp => ⟨rfl, ?_⟩⟩
    simp only [ix, node, show (0#u64).val = 0 from rfl]
    split <;> congr 2 <;> omega
  · rintro it it' ⟨r, f⟩ e hr
    simp only [trees.Level.of_root_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem of_path_spec (h64 : Glaze.Words64) (b t : Usize) (h : Room lv sz) (hs : 2 ^ b.val ≤ sz) (four : lanes.Sponges 4#usize) {n N} (hn : IsNames n N)
    (ht : t.val < 256) (held : trees.Punctured) (hd : t.val < held.digits.val.length) (hlt : held.digits.val[t.val]!.val < 2 ^ b.val)
    (hp : 32 * (b.val * t.val + b.val) ≤ held.paths.val.length) : trees.Level.of_path lv four n b t held ⦃ r => let Δ := held.digits.val[t.val]!.val
      LevelAt r.1 sz t.val b.val (ix (bitOf b.val Δ) b.val) fun p =>
        known N t.val b.val Δ ((bytes held.paths.val).drop (32 * b.val * t.val)) b.val (ix (bitOf b.val Δ) b.val p) ⦄ := by
  unfold trees.Level.of_path
  have z : bytes (Array.repeat 32#usize 0#u8).to_slice.val = zeros 32 := by simp [zeros, bytes]; rfl
  have zl : 32 ≤ (Array.repeat 32#usize 0#u8).to_slice.val.length := by simp
  have zt : (zeros 32).take 32 = zeros 32 := by simp [zeros]
  have := big; have hh := h.high
  have b11 : b.val ≤ 11 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hs.trans hh)
  simp only [lift, bind_tc_ok]
  step with restart_spec h t _ zl as ⟨l0, h0⟩
  unfold trees.Level.of_path_loop
  generalize hΔ : held.digits.val[t.val]!.val = Δ at hlt
  generalize hP : (bytes held.paths.val).drop (32 * b.val * t.val) = P
  refine index_loop _ (fun j (r : trees.Level × lanes.Sponges 4#usize) =>
    LevelAt r.1 sz t.val j (ix (bitOf b.val Δ) j) fun p => known N t.val b.val Δ P j (ix (bitOf b.val Δ) j p)) _ _ _ _ (by simp)
    (h0.congr fun p _ => ⟨rfl, by rw [z, zt]; rfl⟩) ?_ ?_
  · rintro j it it' ⟨r, f⟩ hj e hr
    have p := ix_small (bitOf_le b.val Δ) (sz := sz) (b := b.val) (l := j.val) hj hs h.high
    have bt : b.val * t.val ≤ 11 * 256 := Nat.mul_le_mul b11 ht.le
    simp only [trees.Level.of_path_loop.body, e, uncurry_apply_pair, bind_tc_ok, sec_deref, vec_at _ _ hd, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    have hbit : (UScalar.cast .U64 i3 &&& 1#u64).val = bitOf b.val Δ j.val := by
      rw [and_low (k := 1) rfl, bitOf, ← hΔ, show b.val - 1 - j.val = i2.val by omega, ← Nat.shiftRight_eq_div_pow, ← e3]; simp
    refine spec_bind (grow_spec' h64 hr f hn _ (by rw [hbit]; exact bitOf_le ..) ht p.1 p.2) ?_
    rintro ⟨r1, f1⟩ h1
    rw [hbit] at h1
    have pw : 0 < 2 ^ j.val := by positivity
    have pl := p.1; rw [pow_succ] at pl
    simp only [uncurry_apply_pair]
    step with put_spec h1.toRoom 0#usize (by show 0 < sz; omega) _ zl as ⟨r2, a1, a2, a3, a4, a5, a6⟩
    step with one_shl h64 j (by omega) as ⟨m, hm⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step with alloc.vec.Vec.index_Range_spec held.paths ⟨i9, i13⟩ (by scalar_tac) (by show i13.val ≤ held.paths.val.length; omega) as ⟨s, s1, s2⟩
    have s2 : s.val.length = i13.val - i9.val := s2
    step with put_spec a1 m (by omega) s (by omega) as ⟨r3, b1, b2, b3, b4, b5, b6⟩
    refine ⟨_, rfl, b1, by rw [b2, a2]; exact h1.tree, by rw [b3, a3]; exact h1.level, fun q hq => ?_⟩
    have hq' := hq; rw [pow_succ] at hq'
    obtain ⟨u1, u2⟩ := h1.holds q hq
    refine ⟨by rw [b6 q (by omega), a6 q (by omega), u1]; rfl, ?_⟩
    have on := ix_zero (l := j.val + 1) hlt hj
    have side : ix (bitOf b.val Δ) (j.val + 1) (2 ^ j.val) = Δ / 2 ^ (b.val - (j.val + 1)) ^^^ 1 := by
      rw [← on, ix_low pw, xor_one _ _ (bitOf_le ..), ← ix_high, zero_add]
    have inj {q'} (hq' : q' < 2 ^ (j.val + 1)) : ix (bitOf b.val Δ) (j.val + 1) q = ix (bitOf b.val Δ) (j.val + 1) q' ↔ q = q' :=
      ⟨ix_inj (bitOf_le _ _) hq hq', fun e => by rw [e]⟩
    dsimp only
    rw [known, ← side, ← on]
    simp only [inj (show 0 < _ by positivity), inj (show 2 ^ j.val < 2 ^ (j.val + 1) by rw [pow_succ]; omega)]
    split
    · subst q; rw [b5 0 (by omega) (by omega)]; exact a4.trans (by rw [z, zt])
    split
    · subst q
      rw [← hm, b4, s1, ← hP, List.slice, bytes_take, bytes_drop, List.drop_drop, List.take_take, show i13.val - i9.val = 32 by omega, min_self]
      congr 2; rw [e9, e8, e7]; ring
    · rw [b5 q (by omega) (by omega), a5 q (by omega) (by simpa), u2]
      have := bitOf_le b.val Δ j.val
      simp only [ix]
      split <;> congr 2 <;> omega
  · rintro it it' ⟨r, f⟩ e hr
    simp only [trees.Level.of_path_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
end Refine.GlazeLasting.Trees
