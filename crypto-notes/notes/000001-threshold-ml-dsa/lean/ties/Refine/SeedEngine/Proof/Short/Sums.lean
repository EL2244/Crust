import Refine.SeedEngine.Proof.Short.Ring
/-! # Products in the check ring modulo p, summed before their reduction -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar seed_engine _root_.SeedEngine Finset Residue

/-- A sum before its reduction holds y. Its words are at most B, and zero from number 51 on. -/
def IsSumP (s : fp.Sum) (B : ℕ) (y : P26) : Prop :=
  (∀ k : ℕ, (s.val[k]!).val ≤ B) ∧ (∀ k : ℕ, 51 ≤ k → (s.val[k]!).val = 0) ∧ ∑ k ∈ range 51, ((s.val[k]!).val : P26) * genP ^ k = y
/-- w is the form of b that products read. -/
def IsPadded (w : fp.Padded) (b : fp.P) : Prop :=
  RedS b.val ∧ ∀ k : ℕ, (w.val[k]!).val = if 7 ≤ k then (b.val[k - 7]!).val else 0
theorem IsSumP.mono {s B B' y} (h : IsSumP s B y) (hB : B ≤ B') : IsSumP s B' y := ⟨fun k => (h.1 k).trans hB, h.2⟩
theorem IsSumP.add {s r : fp.Sum} {B D y} (h : IsSumP s B y) (c : ℕ → ℕ) (e : ∀ k, (r.val[k]!).val = (s.val[k]!).val + c k)
    (hc : ∀ k, c k ≤ D) (h0 : ∀ k, 51 ≤ k → c k = 0) : IsSumP r (B + D) (y + ∑ k ∈ range 51, (c k : P26) * genP ^ k) := by
  refine ⟨fun k => e k ▸ Nat.add_le_add (h.1 k) (hc k), fun k hk => by rw [e, h.2.1 k hk, h0 k hk], ?_⟩
  rw [← h.2.2, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [e]; push_cast; ring
theorem past_end {N : Usize} (a : Array U32 N) {k : ℕ} (h : N.val ≤ k) : (a.val[k]!).val = 0 := by
  rw [getElem!_neg a.val k (by have := a.property; omega)]; rfl
theorem fp.Sum.default_spec : fp.Sum.Insts.CoreDefaultDefault.default ⦃ r => IsSumP r 0 0 ⦄ := by
  simp only [fp.Sum.Insts.CoreDefaultDefault.default, spec_ok, IsSumP, Array.repeat_val, replicate_zero (z := 0#u32) rfl]
  simp
theorem fp.Padded.default_spec : fp.Padded.Insts.CoreDefaultDefault.default ⦃ r => IsPadded r fp.P.ZERO ⦄ := by
  simp only [fp.Padded.Insts.CoreDefaultDefault.default, spec_ok]
  refine ⟨isP26_zero.1, ?_⟩
  simp only [Array.repeat_val, zeroP_val, replicate_zero (z := 0#u32) rfl]
  simp
theorem fp.P.padded_spec (b : fp.P) (h : RedS b.val) : fp.P.padded b ⦃ r => IsPadded r b ⦄ := by
  unfold fp.P.padded
  have d := degreeP_val
  simp only [fp.Padded.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨s, back, hs, ls, hb⟩
  step as ⟨s1, e1⟩
  step as ⟨s2, e2⟩
  refine ⟨h, fun k => ?_⟩
  have lb : b.val.length = 26 := b.property
  rw [hb, e2, e1, to_slice_val, Array.repeat_val]
  by_cases c : 7 ≤ k ∧ k < 33
  · rw [if_pos c.1, List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by simp; omega), replicate_zero rfl]
    split
    · exact (past_end b (by show 26 ≤ _; omega)).symm
    · rfl

/-- Coefficient k of X^i b. -/
def moveUp (b : fp.P) (i k : ℕ) : ℕ := if i ≤ k then (b.val[k - i]!).val else 0
theorem moveUp_lt {b : fp.P} (h : RedS b.val) (i k : ℕ) : moveUp b i k < 1021 := by
  unfold moveUp; split
  · exact redS_get h _
  · decide
theorem moveUp_far (b : fp.P) {i k : ℕ} (h : i + 26 ≤ k) : moveUp b i k = 0 := by
  rw [moveUp, if_pos (by omega), past_end b (by show 26 ≤ _; omega)]
theorem moveUp_sum (b : fp.P) {i : ℕ} (h : i < 26) : ∑ k ∈ range 51, (moveUp b i k : P26) * genP ^ k = genP ^ i * elP b := by
  rw [show 51 = i + (26 + (25 - i)) by omega, sum_range_add, sum_range_add, sum_eq_zero, sum_eq_zero (s := range (25 - i)), zero_add,
    add_zero, elP_eq, mul_sum]
  · exact sum_congr rfl fun k _ => by rw [moveUp, if_pos (by omega), Nat.add_sub_cancel_left, pow_add]; ring
  · exact fun k _ => by rw [moveUp_far b (by omega), Nat.cast_zero, zero_mul]
  · exact fun k hk => by rw [moveUp, if_neg (by have := mem_range.1 hk; omega), Nat.cast_zero, zero_mul]
theorem short_prod {x y : ℕ} (hx : x < 1021) (hy : y < 1021) : x * y ≤ 2 ^ 20 := (Nat.mul_le_mul hx.le hy.le).trans (by norm_num)
theorem ten_bits {x m : U32} (h : x.val < 1021) (e : m.val = (x &&& 1023#u32).val) : m.val = x.val := by
  rw [e, and_low (k := 10) rfl]; omega
theorem add_mul_short (s x y : U32) (h : s.val + x.val * y.val < 2 ^ 32) :
    (core.num.U32.wrapping_add s (core.num.U32.wrapping_mul x y)).val = s.val + x.val * y.val := by
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32,
    Nat.mod_eq_of_lt (a := x.val * y.val) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem fp.Sum.add_shifted_spec {B y} (s : fp.Sum) (a : U32) (i : Usize) (b : fp.P) (hs : IsSumP s B y) (ha : a.val < 1021)
    (hi : i.val < 26) (hb : RedS b.val) (hB : B + 2 ^ 20 < 2 ^ 32) :
    fp.Sum.add_shifted s a i b ⦃ r => IsSumP r (B + 2 ^ 20) (y + inP (resS a) * genP ^ i.val * elP b) ⦄ := by
  unfold fp.Sum.add_shifted fp.Sum.add_shifted_loop
  have d := degreeP_val
  have ls : s.val.length = 56 := s.property
  step as ⟨i1, e1⟩
  step as ⟨v, back, hv, lv, hk⟩
  have lv : v.val.length = 26 := by have : v.val.length = _ := lv; omega
  have gv : ∀ k < 26, v.val[k]! = s.val[i.val + k]! := fun k hk => by
    rw [hv, List.getElem!_slice _ _ _ _ (by omega)]
  apply spec_bind (Pₘ := fun r : Slice U32 => r.val.length = 26 ∧
    ∀ k < 26, (r.val[k]!).val = (s.val[i.val + k]!).val + a.val * (b.val[k]!).val)
  · refine index_loop _ (fun n (x : fp.P × Slice U32) => b = x.1 ∧ x.2.val.length = 26 ∧
      ∀ k < 26, (x.2.val[k]!).val = (s.val[i.val + k]!).val + if k < n then a.val * (b.val[k]!).val else 0) _ _ _ _ (by simp)
      ⟨rfl, lv, fun k hk => by simp [gv k hk]⟩ ?_ ?_
    · rintro k it it' ⟨_, x⟩ hk e ⟨rfl, h1, h2⟩
      dsimp only at h1 h2
      simp only [fp.Sum.add_shifted_loop.body, e, bind_tc_ok]
      refine spec_bind (slice_at_spec x k (by omega)) fun u eu => ?_
      step as ⟨a1, ea, _⟩
      refine spec_bind (at_spec b k (by show _ < 26; omega)) fun t et => ?_
      step as ⟨t1, e1', _⟩
      simp only [lift, bind_tc_ok]
      step as ⟨z, ez⟩
      have tl : t.val < 1021 := et ▸ redS_get hb _
      have e0 := h2 k.val (by omega)
      rw [if_neg (lt_irrefl _), ← eu] at e0
      have p := short_prod ha tl
      have := hs.1 (i.val + k.val)
      refine ⟨_, rfl, rfl, by simp [ez, h1], fun j hj => ?_⟩
      dsimp only
      rw [ez, Slice.set_val_eq]
      by_cases c : j = k.val
      · subst c
        rw [if_pos (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
          add_mul_short _ _ _ (by rw [ten_bits ha ea, ten_bits tl e1']; omega), ten_bits ha ea, ten_bits tl e1', ← et]
        omega
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 j hj]
        congr 1
        exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨_, x⟩ e ⟨rfl, h1, h2⟩
      simp only [fp.Sum.add_shifted_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk => by rw [h2 k hk, if_pos (by omega)]⟩
  rintro r ⟨h1, h2⟩
  rw [spec_ok]
  have := hs.add (r := back r) (D := 2 ^ 20) (fun k => a.val * moveUp b i.val k) (fun k => ?_) (fun k => short_prod ha (moveUp_lt hb _ _))
    fun k hk => by rw [moveUp_far b (by omega), mul_zero]
  · convert this using 2
    rw [mul_assoc, ← moveUp_sum b hi, mul_sum, inP_res]
    exact sum_congr rfl fun k _ => by push_cast; ring
  · rw [hk]
    by_cases c : i.val ≤ k ∧ k < i.val + 26
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), h2 _ (by omega), moveUp, if_pos c.1, Nat.add_sub_cancel' c.1]
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
      by_cases c' : i.val ≤ k
      · rw [moveUp_far b (by omega)]; rfl
      · rw [moveUp, if_neg c']; rfl

/-- Coefficient k of the product before its reduction. -/
def conv (a b : fp.P) (k : ℕ) : ℕ := ∑ i ∈ range 26, (a.val[i]!).val * moveUp b i k
theorem part_le {a b : fp.P} (ha : RedS a.val) (hb : RedS b.val) (k : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, (a.val[i]!).val * moveUp b i k ≤ s.card * 2 ^ 20 :=
  sum_le_card_nsmul _ _ _ fun _ _ => short_prod (redS_get ha _) (moveUp_lt hb _ _)
theorem conv_le {a b : fp.P} (ha : RedS a.val) (hb : RedS b.val) (k : ℕ) : conv a b k ≤ 26 * 2 ^ 20 :=
  (part_le ha hb k (range 26)).trans (by rw [card_range])

theorem eight_spec (sum : Array U32 8#usize) (x : U32) (v : Slice U32) (hx : x.val < 1021) (hv : RedS v.val) (lv : v.val.length = 8)
    (hs : ∀ l < 8, (sum.val[l]!).val + 2 ^ 20 < 2 ^ 32) : fp.Sum.add_run_loop0_loop0 ⟨0#usize, 8#usize⟩ sum x v ⦃ r =>
      ∀ l < 8, (r.val[l]!).val = (sum.val[l]!).val + x.val * (v.val[l]!).val ⦄ := by
  unfold fp.Sum.add_run_loop0_loop0
  refine spec_mono (fill_loop _ (fun l (z : U32) => z.val = (sum.val[l]!).val + x.val * (v.val[l]!).val) _ _ sum (by simp) (by simp) ?_ ?_)
    fun r hr l hl => hr.1 l (by simp) hl
  · intro l it it' z _ hl e _ rest
    have hl : l.val < 8 := hl
    simp only [fp.Sum.add_run_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec z l hl) fun u eu => spec_bind (slice_at_spec v l (by omega)) fun t et => ?_
    step as ⟨t1, e1, _⟩
    simp only [lift, bind_tc_ok]
    step as ⟨w, ew⟩
    refine ⟨_, ?_, by rw [ew]⟩
    rw [rest _ (.inr le_rfl)] at eu
    have tl : t.val < 1021 := et ▸ redS_get hv _
    have := hs _ hl
    have p := short_prod hx tl
    rw [← eu] at this ⊢
    rw [add_mul_short _ _ _ (by rw [ten_bits tl e1]; omega), ten_bits tl e1, et]
  · intro it it' x e
    simp [fp.Sum.add_run_loop0_loop0.body, e]

theorem add_run_spec {B b} (V F T : Usize) (s : fp.Sum) (a : fp.P) (w : fp.Padded) (ha : RedS a.val) (hw : IsPadded w b)
    (hV : V.val ≤ 6) (hF : F.val = 8 * V.val - 25) (hT : T.val = min 26 (8 * V.val + 8)) (hs : ∀ k, k / 8 = V.val → (s.val[k]!).val ≤ B)
    (hB : B + 26 * 2 ^ 20 < 2 ^ 32) :
    fp.Sum.add_run V F T s a w ⦃ r => ∀ k, (r.val[k]!).val = (s.val[k]!).val + if k / 8 = V.val then conv a b k else 0 ⦄ := by
  unfold fp.Sum.add_run fp.Sum.add_run_loop0 fp.Sum.add_run_loop1
  have lw : w.val.length = 40 := w.property
  have start : ∀ l < 8, ((Array.repeat 8#usize 0#u32).val[l]!).val = ∑ i ∈ range F.val, (a.val[i]!).val * moveUp b i (8 * V.val + l) :=
    fun l _ => by
      rw [Array.repeat_val, replicate_zero rfl, sum_eq_zero fun i hi => ?_]
      rw [moveUp_far b (by have := mem_range.1 hi; omega), mul_zero]
  apply spec_bind (Pₘ := fun r : Array U32 8#usize => ∀ l < 8, (r.val[l]!).val = conv a b (8 * V.val + l))
  · refine index_loop _ (fun n (x : fp.P × fp.Padded × Array U32 8#usize) => F.val ≤ n ∧ a = x.1 ∧ w = x.2.1 ∧
      ∀ l < 8, (x.2.2.val[l]!).val = ∑ i ∈ range n, (a.val[i]!).val * moveUp b i (8 * V.val + l)) _ _ _ _ (by omega)
      ⟨le_rfl, rfl, rfl, start⟩ ?_ ?_
    · rintro i it it' ⟨_, _, x⟩ hi e ⟨h0, rfl, rfl, h⟩
      dsimp only at h
      simp only [fp.Sum.add_run_loop0.body, e, bind_tc_ok]
      refine spec_bind (at_spec a i (by show _ < 26; omega)) fun u eu => ?_
      have ul : u.val < 1021 := eu ▸ redS_get ha _
      step as ⟨u1, e1, _⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by show i4.val ≤ i7.val; omega)
        (by simp; omega)) fun v ⟨ev, lv⟩ => ?_
      dsimp only at ev lv
      have lv : v.val.length = 8 := by have : v.val.length = _ := lv; omega
      have gv : ∀ l < 8, (v.val[l]!).val = moveUp b i.val (8 * V.val + l) := fun l hl => by
        rw [ev, to_slice_val, List.getElem!_slice _ _ _ _ (by omega), hw.2, moveUp]
        exact if_congr (by omega) (by congr 2; omega) rfl
      refine spec_bind (eight_spec x u1 v (by rw [ten_bits ul e1]; exact ul)
        (redS_of fun l hl => gv l (by omega) ▸ moveUp_lt hw.1 _ _) lv fun l hl => ?_) fun r hr => ?_
      · have := part_le ha hw.1 (8 * V.val + l) (range i.val)
        rw [card_range] at this
        rw [h l hl]; omega
      · exact (spec_ok _).2 ⟨_, rfl, by omega, rfl, rfl, fun l hl => by
          rw [sum_range_succ, ← h l hl, ← eu, ← gv l hl, ← ten_bits ul e1]; exact hr l hl⟩
    · rintro it it' ⟨_, _, x⟩ e ⟨-, rfl, rfl, h⟩
      simp only [fp.Sum.add_run_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
      rw [h l hl, conv]
      refine sum_subset (range_subset_range.2 (by omega)) fun i h1 h2 => ?_
      rw [mem_range] at h1 h2
      rw [moveUp, if_neg (by omega), mul_zero]
  intro sum hsum
  refine index_loop _ (fun n (x : fp.Sum) => ∀ k, (x.val[k]!).val = (s.val[k]!).val +
    if 8 * V.val ≤ k ∧ k < 8 * V.val + n then conv a b k else 0) _ _ _ _ (by simp) (fun k => by rw [if_neg (by simp)]; rfl) ?_ ?_
  · intro l it it' x hl e h
    have hl : l.val < 8 := hl
    simp only [fp.Sum.add_run_loop1.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    refine spec_bind (at_spec x i1 (by show _ < 56; omega)) fun u eu => spec_bind (at_spec sum l hl) fun t et => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, fun k => ?_⟩
    rw [ey]
    by_cases c : i6.val = k
    · subst c
      have q1 := h i6.val
      have q2 := hs i6.val (by omega)
      have q3 := conv_le ha hw.1 i6.val
      have q4 := hsum _ hl
      rw [if_neg (by omega)] at q1
      rw [← et, show 8 * V.val + l.val = i6.val by omega] at q4
      rw [show i1.val = i6.val by omega] at eu
      rw [set_same _ _ _ (by show _ < 56; omega), if_pos (by omega), e4, core.num.U32.wrapping_add_val_eq, Refine.Mldsa.size32, eu, q1, q4]
      omega
    · rw [set_other _ _ _ c, h]
      congr 1
      exact if_congr (by omega) rfl rfl
  · intro it it' x e h
    simp only [fp.Sum.add_run_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    rw [h]
    congr 1
    exact if_congr (by simp; omega) rfl rfl

theorem fp.Sum.add_product_spec {B y b} (s : fp.Sum) (a : fp.P) (w : fp.Padded) (hs : IsSumP s B y) (ha : RedS a.val) (hw : IsPadded w b)
    (hB : B + 26 * 2 ^ 20 < 2 ^ 32) : fp.Sum.add_product s a w ⦃ r => IsSumP r (B + 26 * 2 ^ 20) (y + elP a * elP b) ⦄ := by
  have next : ∀ (V F T : Usize) (n : ℕ) (x : fp.Sum), (∀ k, (x.val[k]!).val = (s.val[k]!).val + if k / 8 < n then conv a b k else 0) →
      V.val = n → n ≤ 6 → F.val = 8 * n - 25 → T.val = min 26 (8 * n + 8) →
      fp.Sum.add_run V F T x a w ⦃ r => ∀ k, (r.val[k]!).val = (s.val[k]!).val + if k / 8 < n + 1 then conv a b k else 0 ⦄ := by
    rintro V F T _ x h rfl h1 h2 h3
    refine spec_mono (add_run_spec (B := B) V F T x a w ha hw h1 h2 h3 (fun k hk => ?_) hB) fun r hr k => ?_
    · rw [h, if_neg (by omega)]; exact hs.1 k
    · rw [hr, h]
      split_ifs <;> omega
  have h : ∀ k, (s.val[k]!).val = (s.val[k]!).val + if k / 8 < 0 then conv a b k else 0 := by simp
  have far : ∀ k, 51 ≤ k → conv a b k = 0 := fun k hk => sum_eq_zero fun i hi => by
    rw [moveUp_far b (by have := mem_range.1 hi; omega), mul_zero]
  unfold fp.Sum.add_product
  iterate 6 refine spec_bind (next _ _ _ _ _ h (by simp) (by omega) (by simp) (by simp)) fun _ h => ?_
  refine spec_mono (next _ _ _ _ _ h (by simp) (by omega) (by simp) (by simp)) fun r h => ?_
  have := hs.add (r := r) (conv a b) (fun k => by
    rw [h]; split
    · rfl
    · rw [far k (by omega)]) (conv_le ha hw.1) far
  convert this using 2
  rw [elP_eq a, sum_mul]
  simp only [conv, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, ← moveUp_sum b (mem_range.1 hi), mul_sum]
  exact sum_congr rfl fun k _ => by push_cast; ring

theorem fold_high (c : ℕ → P26) (h : c 51 = 0) : ∑ i ∈ range 26, (c (26 + i) * 9 + (if i = 0 then 0 else c (25 + i)) + c i) * genP ^ i =
    ∑ k ∈ range 51, c k * genP ^ k := by
  have e1 : ∑ i ∈ range 26, c (26 + i) * 9 * genP ^ i = ∑ i ∈ range 25, c (26 + i) * 9 * genP ^ i := by
    rw [sum_range_succ, h]; simp
  have e2 : ∑ i ∈ range 26, (if i = 0 then 0 else c (25 + i)) * genP ^ i = ∑ i ∈ range 25, c (26 + i) * genP ^ (i + 1) := by
    rw [sum_range_succ', if_pos rfl, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by rw [if_neg (by omega), show 25 + (i + 1) = 26 + i by omega]
  simp only [add_mul, sum_add_distrib]
  rw [e1, e2, show 51 = 26 + 25 by rfl, sum_range_add, add_comm, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add genP 26, genP_pow]; ring
theorem fp.Sum.reduce_spec {B y} (s : fp.Sum) (hs : IsSumP s B y) : fp.Sum.reduce s ⦃ r => IsP26 r y ⦄ := by
  unfold fp.Sum.reduce
  have d := degreeP_val
  apply spec_bind (Pₘ := fun w : Array U32 53#usize => ∀ k < 52, (w.val[1 + k]!).val = (s.val[k]!).val % 1021)
  · unfold fp.reduced fp.reduced_loop
    step as ⟨n, en⟩
    refine spec_mono (fill_with _ id id (fun i (v : U32) => v.val = (s.val[i]!).val % 1021) 1 _ _ (by simp; omega) ?_ ?_) ?_
    · intro i it it' x hi e
      simp only [fp.reduced_loop.body, e, bind_tc_ok, id]
      refine spec_bind (at_spec s i (by show _ < 56; omega)) fun u eu => spec_bind (fp.reduce_spec u) fun v ev => ?_
      step as ⟨j, ej⟩
      step as ⟨z, ez⟩
      exact ⟨j, v, by omega, eu ▸ ev, by rw [ez]⟩
    · intro it it' x e
      simp [fp.reduced_loop.body, e]
    · rintro _ ⟨x, rfl, h, -⟩ k hk
      exact h k (by omega)
  intro w hw
  refine spec_bind (at_spec w _ (by show _ < 53; omega)) fun top et => ?_
  step as ⟨w1, e1⟩
  have low : ∀ k < 52, (w.val[1 + k]!).val < 1021 := fun k hk => by rw [hw k hk]; omega
  have g1 : ∀ i < 26, (w1.val[26 + i]!).val = if i = 0 then 0 else (s.val[25 + i]!).val % 1021 := fun i hi => by
    rw [e1]; split
    · subst i; rw [← d, Nat.add_zero, set_same _ _ _ (by show _ < 53; omega)]; rfl
    · rw [set_other _ _ _ (by omega), ← hw _ (by omega)]; congr 2; omega
  have g2 : ∀ i < 26, (w1.val[27 + i]!).val = (s.val[26 + i]!).val % 1021 := fun i hi => by
    rw [e1, set_other _ _ _ (by omega), ← hw _ (by omega)]; congr 2; omega
  apply spec_bind (Pₘ := fun o : Array U32 26#usize => ∀ i < 26, (o.val[i]!).val = (w1.val[27 + i]!).val * 9 + (w1.val[26 + i]!).val)
  · unfold fp.high fp.high_loop
    refine spec_mono (fill_loop _ (fun i (v : U32) => v.val = (w1.val[27 + i]!).val * 9 + (w1.val[26 + i]!).val) _ _ _ (by simp)
      (by simp [d]) ?_ ?_) fun r hr i hi => hr.1 i (by simp) (by omega)
    · intro i it it' x _ hi e _ _
      simp only [fp.high_loop.body, e, bind_tc_ok]
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      refine spec_bind (at_spec w1 j2 (by show _ < 53; omega)) fun u eu => ?_
      step as ⟨j4, f4⟩
      step as ⟨j5, f5⟩
      refine spec_bind (at_spec w1 j5 (by show _ < 53; omega)) fun v ev => ?_
      step as ⟨j7, f7⟩
      step as ⟨z, ez⟩
      refine ⟨j7, ?_, by rw [ez]⟩
      rw [show j2.val = 27 + i.val by omega] at eu
      rw [show j5.val = 26 + i.val by omega] at ev
      have a1 := g1 i.val (by omega)
      have a2 := g2 i.val (by omega)
      rw [← eu] at a2 ⊢
      rw [← ev] at a1 ⊢
      have : v.val < 1021 := by rw [a1]; split <;> omega
      rw [f7, f4, core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32]
      show (u.val * 9 % _ + _) % _ = _
      omega
    · intro it it' x e
      simp [fp.high_loop.body, e]
  intro o ho
  step as ⟨w2, e2⟩
  have g3 : ∀ i < 26, (w2.val[i + 1]!).val = (s.val[i]!).val % 1021 := fun i hi => by
    rw [e2, ← hw i (by omega), add_comm 1]
    by_cases c : fp.DEGREE.val = i + 1
    · rw [← c, set_same _ _ _ (by show _ < 53; omega), et]
    · rw [set_other _ _ _ c, e1, set_other _ _ _ c]
  unfold fp.add_low fp.add_low_loop
  refine spec_bind (fill_loop _ (fun i (v : U32) => v.val = ((o.val[i]!).val + (w2.val[i + 1]!).val) % 1021) _ _ _ (by simp)
    (by simp [d]) ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro i it it' x _ hi e _ rest
    simp only [fp.add_low_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec x i (by show _ < 26; omega)) fun u eu => ?_
    step as ⟨j, f⟩
    refine spec_bind (at_spec w2 j (by show _ < 53; omega)) fun v ev => ?_
    step as ⟨t, ft⟩
    refine spec_bind (fp.reduce_spec t) fun m em => ?_
    step as ⟨z, ez⟩
    refine ⟨m, ?_, by rw [ez]⟩
    rw [rest _ (.inr le_rfl)] at eu
    rw [f] at ev
    have a1 := g1 i.val (by omega)
    have a2 := g2 i.val (by omega)
    have a3 := g3 i.val (by omega)
    have a4 := ho i.val (by omega)
    have : (w1.val[26 + i.val]!).val < 1021 := by rw [a1]; split <;> omega
    rw [em, ft, core.num.U32.wrapping_add_val_eq, Refine.Mldsa.size32, eu, ev, Nat.mod_eq_of_lt (b := 4294967296) (by omega)]
  · intro it it' x e
    simp [fp.add_low_loop.body, e]
  · refine isP26_of (fun i => (((o.val[i]!).val + (w2.val[i + 1]!).val : ℕ) : Fs)) (fun i hi => isS_mod (hr.1 i (by simp) (by omega))) ?_
    rw [← hs.2.2, ← fold_high (fun k => ((s.val[k]!).val : P26)) (by show ((s.val[51]!).val : P26) = 0; rw [hs.2.1 51 le_rfl, Nat.cast_zero])]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [inP_nat, ho i hi, g1 i hi, g2 i hi, g3 i hi]
    split <;> simp [cast_mod_p]
theorem fp.P.times_spec (a b : fp.P) (ha : RedS a.val) (hb : RedS b.val) : fp.P.times a b ⦃ r => IsP26 r (elP a * elP b) ⦄ := by
  unfold fp.P.times
  refine spec_bind fp.Sum.default_spec fun s hs => spec_bind (fp.P.padded_spec b hb) fun w hw =>
    spec_bind (fp.Sum.add_product_spec s a w hs ha hw (by norm_num)) fun t ht => ?_
  rw [zero_add (elP a * elP b)] at ht
  exact fp.Sum.reduce_spec t ht

end Refine.SeedEngine.Proof
