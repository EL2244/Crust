import Refine.SeedEngine.Proof.Gr.Weights
/-! # A public element times a vector of points -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset
open Roots (set_same set_other sget)
variable {R : Type} [CommRing R] {m : ℕ} {z : R}

/-- A loop that writes place i of a slice at turn i, over all places. -/
theorem each_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T)))
    (P : ℕ → T → Prop) (b : Usize) (s : Slice T) (hb : b.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = s.val.length ∧ (∀ j < b.val, P j r.val[j]!) ∧ ∀ j, b.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b s
    (by simp) ⟨rfl, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h0, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Slice.set_val_eq]
      by_cases c : i.val = j
      · subst c; rwa [set_same (by omega)]
      · rw [set_other _ c]; exact h1 j (by omega)
    · rw [Slice.set_val_eq, set_other _ (by omega)]; exact h2 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩

/-- The low half of a word. -/
theorem half (two : (2 : R) ^ 32 = 0) (x : U64) : ((UScalar.cast .U64 (UScalar.cast .U32 x)).val : R) = x.val := by
  rw [U32.cast_U64_val_eq, UScalar.cast_val_eq]
  exact cast_mod two _

/-- r is s plus x times f, lane by lane. -/
def Added (R : Type) [CommRing R] (r s : List U64) (f : ℕ → R) : Prop :=
  r.length = s.length ∧ ∀ j < s.length, ((r[j]!).val : R) = (s[j]!).val + f j

theorem add_full_spec (two : (2 : R) ^ 64 = 0) (s x : Slice U64) (f : U64) (h : s.val.length ≤ x.val.length) :
    gr.add_full s x f ⦃ r => Added R r.val s.val fun j => (x.val[j]!).val * f.val ⦄ := by
  unfold gr.add_full gr.add_full_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => (v.val : R) = (s.val[j]!).val + (x.val[j]!).val * f.val) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun j hj => p j (by simpa using hj)⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < s.val.length := by simpa using hi
    simp only [gr.add_full_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i (by omega), lift]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [add64 two, mul64 two, e]
  · rintro it it' y nx
    simp only [gr.add_full_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem add_narrow_spec (two : (2 : R) ^ 32 = 0) (s x : Slice U64) (f : U64) (h : s.val.length ≤ x.val.length) :
    gr.add_narrow s x f ⦃ r => Added R r.val s.val fun j => (x.val[j]!).val * f.val ⦄ := by
  have two' := two_pow_zero two (show 32 ≤ 64 by norm_num)
  unfold gr.add_narrow gr.add_narrow_loop
  simp only [lift, bind_tc_ok]
  refine spec_mono (each_loop _ (fun j (v : U64) => (v.val : R) = (s.val[j]!).val + (x.val[j]!).val * f.val) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun j hj => p j (by simpa using hj)⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < s.val.length := by simpa using hi
    simp only [gr.add_narrow_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i (by omega), lift]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [add64 two', mul64 two', e, half two, half two]
  · rintro it it' y nx
    simp only [gr.add_narrow_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem add_times_spec (n : Usize) (two : (2 : R) ^ 64 = 0) (low : n.val ≤ 32 → (2 : R) ^ 32 = 0) (s x : Slice U64) (f : U64)
    (h : s.val.length ≤ x.val.length) : gr.add_times s x f n ⦃ r => Added R r.val s.val fun j => (x.val[j]!).val * f.val ⦄ := by
  unfold gr.add_times
  split
  · exact add_narrow_spec (low ‹_›) s x f h
  · exact add_full_spec two s x f h

theorem add_run_spec (n : Usize) (two : (2 : R) ^ 64 = 0) (low : n.val ≤ 32 → (2 : R) ^ 32 = 0) (k : Usize) (hk : k.val ≤ 8) (s x : Slice U64)
    (count : Usize) (cols : Array (Array U64 8#usize) 8#usize) (c : Usize) (hc : c.val < 8)
    (h : ∀ d < k.val, d * count.val + s.val.length ≤ x.val.length) : gr.add_run k s x count cols c n ⦃ r => Added R r.val s.val fun j =>
      ∑ d ∈ range k.val, ((x.val[d * count.val + j]!).val : R) * (cols.val[d]!.val[c.val]!).val ⦄ := by
  unfold gr.add_run gr.add_run_loop
  refine index_loop _ (fun t (r : Slice U64) => Added R r.val s.val fun j =>
      ∑ d ∈ range t, ((x.val[d * count.val + j]!).val : R) * (cols.val[d]!.val[c.val]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro d it it' y hd nx ⟨l, p⟩
    have := h d hd
    have := x.property
    simp only [gr.add_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨u, hu, ul⟩
    have : (Slice.len s).val ≤ u.length := by rw [ul, Slice.len_val]; show s.val.length ≤ x.val.length - _; omega
    step as ⟨v, hv, vl⟩
    simp only [aget cols d (by show _ < 8; omega), aget cols.val[d.val]! c hc, bind_tc_ok]
    have vl : v.val.length = s.val.length := by simpa using vl
    refine spec_bind (add_times_spec n two low y v _ (by omega)) fun r ⟨rl, q⟩ => (spec_ok _).2 ⟨_, rfl, rl.trans l, fun j hj => ?_⟩
    rw [q j (by omega), p j hj]
    beta_reduce
    rw [sum_range_succ, hv, List.getElem!_slice _ _ _ _ (by simp [hu]; omega), hu, List.getElem!_drop, hi, zero_add, add_assoc]
  · rintro it it' y nx hy
    simp only [gr.add_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

/-- Writing a run back through two ranges. -/
theorem write_run {T : Type} [Inhabited T] {l r : List T} {a : ℕ} (h : a + r.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a ((l.drop a).setSlice! 0 r))[j]! = if a ≤ j ∧ j < a + r.length then r[j - a]! else l[j]! := by
  by_cases c : j < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, if_neg (by omega)]
  by_cases d : j < l.length
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]
    split
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.sub_zero]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem!_drop, show a + (j - a) = j by omega]
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), if_neg (by omega)]
/-- Places in planes of count lanes. -/
theorem in_plane {count c c' i a len : ℕ} (hi : i < count) (ha : a + len ≤ count) :
    (c * count + a ≤ c' * count + i ∧ c' * count + i < c * count + a + len) ↔ c' = c ∧ a ≤ i ∧ i < a + len := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨e, h⟩ => by subst e; omega⟩
  rcases lt_trichotomy c' c with l | rfl | l
  · have := Nat.mul_le_mul_right count (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · omega
  · have := Nat.mul_le_mul_right count (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
theorem plane_le {count c : ℕ} (h : c < m) : c * count + count ≤ m * count := by
  have := Nat.mul_le_mul_right count (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem runs_spec (n : Usize) (two : (2 : R) ^ 64 = 0) (low : n.val ≤ 32 → (2 : R) ^ 32 = 0) (k : Usize) (hk : k.val ≤ 8) (s x : Slice U64)
    (count : Usize) (cols : Array (Array U64 8#usize) 8#usize) (a len : Usize) (ha : a.val + len.val ≤ count.val) (h1 : 1 ≤ k.val)
    (hs : s.val.length = k.val * count.val) (hx : x.val.length = k.val * count.val) :
    gr.add_scaled_loop0_loop0 ⟨0#usize, k⟩ k s x n count cols a len ⦃ r => r.val.length = s.val.length ∧ ∀ c < k.val, ∀ i < count.val,
      ((r.val[c * count.val + i]!).val : R) = (s.val[c * count.val + i]!).val + if a.val ≤ i ∧ i < a.val + len.val then
        ∑ d ∈ range k.val, ((x.val[d * count.val + i]!).val : R) * (cols.val[d]!.val[c]!).val else 0 ⦄ := by
  unfold gr.add_scaled_loop0_loop0
  have big := x.property
  refine index_loop _ (fun t (r : Slice U64) => r.val.length = s.val.length ∧ ∀ c < k.val, ∀ i < count.val,
      ((r.val[c * count.val + i]!).val : R) = (s.val[c * count.val + i]!).val + if c < t ∧ a.val ≤ i ∧ i < a.val + len.val then
        ∑ d ∈ range k.val, ((x.val[d * count.val + i]!).val : R) * (cols.val[d]!.val[c]!).val else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨l, p⟩
    have := plane_le (count := count.val) hc
    have := plane_le (count := count.val) (show 0 < k.val from h1)
    simp only [gr.add_scaled_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨u, back, hu, ul, hback⟩
    have : len.val ≤ u.length := by rw [ul]; show _ ≤ y.val.length - _; omega
    step as ⟨v, back', hv, vl, hback'⟩
    have : a.val ≤ x.length := by show _ ≤ x.val.length; omega
    step as ⟨w, hw, wl⟩
    have vl : v.val.length = len.val := vl
    have wl : w.val.length = x.val.length - a.val := wl
    refine spec_bind (add_run_spec n two low k hk v w count cols c (by omega) fun d hd => by have := plane_le (count := count.val) hd; omega)
      fun r ⟨rl, q⟩ => (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_setSlice!, l], fun c' hc' i hi => ?_⟩
    rw [hback, hback', hu, write_run (by omega), rl, vl, e2, e1]
    simp only [in_plane hi ha]
    split
    · rename_i g
      obtain ⟨rfl, g1, g2⟩ := g
      rw [q _ (by omega), hv, List.getElem!_slice _ _ _ _ (by simp [hu]; omega), hu, List.getElem!_drop, if_pos ⟨by omega, g1, g2⟩,
        show i2.val + (0 + (c.val * count.val + i - (c.val * count.val + a.val))) = c.val * count.val + i by omega, p _ hc i hi, if_neg (by omega), add_zero]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [hw, List.getElem!_drop, show a.val + (d * count.val + (c.val * count.val + i - (c.val * count.val + a.val))) = d * count.val + i by omega]
    · rw [p c' hc' i hi]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' y nx ⟨l, p⟩
    simp only [gr.add_scaled_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc i hi => by rw [p c hc i hi]; simp only [hc, true_and]⟩

/-- The point in lane i. -/
def pt (m count : ℕ) (z : R) (l : List U64) (i : ℕ) : R := ∑ c ∈ range m, ((l[c * count + i]!).val : R) * z ^ c
theorem laneG_eq (m n count : ℕ) (l : List U64) (i : ℕ) : laneG m n count l i = pt m count (genG m n) l i := by
  simp only [laneG, along, pt, nats_at]
/-- The columns turn coordinates of x into those of a x. -/
theorem by_columns {cols : List (Array U64 8#usize)} {y : R} (h : ∀ d < m, el m z cols[d]!.val = y * z ^ d) (x : ℕ → R) :
    ∑ c ∈ range m, (∑ d ∈ range m, x d * (cols[d]!.val[c]!).val) * z ^ c = y * ∑ d ∈ range m, x d * z ^ d := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [← el, h d (mem_range.1 hd)]; ring

theorem add_scaled_spec (hz : Root m z) {e : small.Small} (h : IsSmall e m) (count : ℕ) (s x : Slice U64) (a : Array U64 8#usize) (n : Usize)
    (low : n.val ≤ 32 → (2 : R) ^ 32 = 0) (hs : s.val.length = m * count) (hx : x.val.length = m * count) : gr.add_scaled e s x a n ⦃ r =>
      r.val.length = m * count ∧ ∀ i < count, pt m count z r.val i = pt m count z s.val i + el m z a.val * pt m count z x.val i ⦄ := by
  have hb := h.1.bounds
  obtain rfl := h.2.1
  unfold gr.add_scaled gr.add_scaled_loop0
  step as ⟨k, hk⟩
  obtain rfl : count = k.val := by rw [hk, Slice.len_val, Slice.length, hs, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (columns_spec hz h a) fun cols ⟨_, hc, _⟩ => ?_
  have run : gr.RUN.val = 128 := by simp [gr.RUN]
  refine loop.spec_decr_nat (fun t => k.val - t.2.val) (fun t => t.2.val ≤ k.val ∧ t.1.val.length = s.val.length ∧ ∀ c < e.m.val, ∀ i < k.val,
      ((t.1.val[c * k.val + i]!).val : R) = (s.val[c * k.val + i]!).val + if i < t.2.val then
        ∑ d ∈ range e.m.val, ((x.val[d * k.val + i]!).val : R) * (cols.val[d]!.val[c]!).val else 0) _ _ _ ?_ ⟨by simp, rfl, by simp⟩
  rintro ⟨y, t⟩ ⟨ht, l, p⟩
  dsimp only at ht l p
  simp only [gr.add_scaled_loop0.body]
  split
  · rename_i g
    have g : t.val < k.val := g
    step as ⟨i1, e1⟩
    refine spec_bind (Pₘ := fun len : Usize => 0 < len.val ∧ t.val + len.val ≤ k.val) ?_ fun len ⟨l0, l1⟩ => ?_
    · split
      · step as ⟨j, hj⟩
        omega
      · rename_i g'
        have g' : ¬ i1.val < gr.RUN.val := g'
        rw [spec_ok]; omega
    refine spec_bind (runs_spec n hz.two low e.m hb.2.1 y x k cols t len l1 (by omega) (l.trans hs) hx) fun r ⟨rl, q⟩ => ?_
    step as ⟨t', ht'⟩
    refine ⟨by omega, rl.trans l, fun c hc i hi => ?_, by omega⟩
    rw [q c hc i hi, p c hc i hi, add_assoc, ht']
    congr 1
    split_ifs <;> first | omega | simp
  · rename_i g
    have g : ¬ t.val < k.val := g
    refine (spec_ok _).2 ⟨l.trans hs, fun i hi => ?_⟩
    rw [pt, pt, pt, ← by_columns hc, ← sum_add_distrib]
    exact sum_congr rfl fun c hc => by rw [p c (mem_range.1 hc) i hi, if_pos (by omega), add_mul]

theorem first_words (two : (2 : R) ^ 64 = 0) (k : Usize) (hk : k.val ≤ 8) (x : Slice U64) (count : Usize) (cols : Array (Array U64 8#usize) 8#usize)
    (s : alloc.vec.Vec U64) (hs : s.val.length = count.val) (hx : x.val.length = k.val * count.val) :
    gr.first_loop ⟨0#usize, k⟩ x count cols s ⦃ r => Added R r.val s.val fun j =>
      ∑ d ∈ range k.val, ((x.val[d * count.val + j]!).val : R) * (cols.val[d]!.val[0]!).val ⦄ := by
  unfold gr.first_loop
  refine index_loop _ (fun t (r : alloc.vec.Vec U64) => Added R r.val s.val fun j =>
      ∑ d ∈ range t, ((x.val[d * count.val + j]!).val : R) * (cols.val[d]!.val[0]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro d it it' y hd nx ⟨l, p⟩
    have := plane_le (count := count.val) hd
    have := x.property
    simp only [gr.first_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨u, hu, ul⟩
    have : count.val ≤ u.length := by rw [ul]; show _ ≤ x.val.length - _; omega
    step as ⟨v, hv, vl⟩
    simp only [aget cols d (by show _ < 8; omega), aget cols.val[d.val]! 0#usize (show 0 < 8 by norm_num), bind_tc_ok]
    have vl : v.val.length = count.val := vl
    refine spec_bind (add_full_spec two _ v _ (by show y.val.length ≤ _; omega)) fun r ⟨rl, q⟩ => (spec_ok _).2 ⟨_, rfl, rl.trans l, fun j hj => ?_⟩
    refine (q j (by show j < y.val.length; omega)).trans ?_
    show ((y.val[j]!).val : R) + _ = _
    rw [p j hj]
    beta_reduce
    rw [sum_range_succ, hv, List.getElem!_slice _ _ _ _ (by simp [hu]; omega), hu, List.getElem!_drop, hi, zero_add, add_assoc]
    rfl
  · rintro it it' y nx hy
    simp only [gr.first_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

theorem first_spec {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) {e : small.Small} (h : IsSmall e m) (count : ℕ) (x : Slice U64) (a : Array U64 8#usize)
    (hx : x.val.length = m * count) : gr.first e x a ⦃ r => r.val.length = count ∧
      ∀ i < count, (nats r.val)[i]! % 2 ^ n = prG m n (elG m n a * laneG m n count x.val i) ⦄ := by
  have hb := h.1.bounds
  obtain rfl := h.2.1
  unfold gr.first
  step as ⟨k, hk⟩
  obtain rfl : count = k.val := by rw [hk, Slice.len_val, Slice.length, hx, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (columns_spec (root_gr _ hn) h a) fun cols ⟨_, hc, _⟩ => ?_
  step as ⟨s, hs⟩
  have sl : s.val.length = k.val := by simp [hs]
  refine spec_mono (first_words (R := Zn n) (two_pow_zero (two_pow_Z n) hn) e.m hb.2.1 x k cols s sl hx) fun r ⟨l, p⟩ => ⟨l.trans sl, fun i hi => ?_⟩
  have e0 : (s.val[i]!).val = 0 := by rw [hs, getElem!_pos _ _ (by simpa using hi)]; simp
  have := p i (by omega)
  rw [e0, Nat.cast_zero, zero_add] at this
  rw [elG_eq, laneG_eq, pt, ← by_columns hc, prG, coordsG, nats_at]
  have key := coordsOn_get (monic_G h.1 n) (degree_G h.1 h1)
    (fun c => ∑ d ∈ range e.m.val, (x.val[d * k.val + i]!).val * (cols.val[d]!.val[c]!).val) (i := 0) (by omega)
  simp only [along, Nat.cast_sum, Nat.cast_mul] at key
  refine ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_).trans key.symm
  rw [this]; push_cast; rfl

theorem scaledG_holds : ScaledG := fun e m h count out x a hx => ⟨fun n hn ho => by
    refine spec_mono (spec_all (p := (· ≤ n.val)) 0 (Nat.zero_le _) fun w hw => add_scaled_spec (root_gr m (hw.trans hn)) h count out x a n
      (fun l => two_pow_G m (hw.trans l)) ho hx) fun r hr => ⟨(hr 0 (Nat.zero_le _)).1, fun w hw i hi => ?_⟩
    simp only [laneG_eq, elG_eq]
    exact (hr w hw).2 i hi,
  spec_mono (spec_all (p := fun n => 1 ≤ n ∧ n ≤ 64) 1 (by simp) fun _ hn => first_spec hn.1 hn.2 h count x a hx)
    fun _ hr => ⟨(hr 1 (by simp)).1, fun n h1 hn => (hr n ⟨h1, hn⟩).2⟩⟩

end Refine.SeedEngine.Proof.Gr
