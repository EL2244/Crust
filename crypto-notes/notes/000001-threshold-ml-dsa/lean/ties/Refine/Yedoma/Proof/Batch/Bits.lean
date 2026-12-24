import Refine.Yedoma.Proof.Batch.Words
import Refine.Yedoma.Proof.Basics
import Rust.YedomaEngine.Funs.Batch
/-! # Vectors of bits in planes -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points
open Refine.SeedEngine (Words64 bit)
open Refine.SeedEngine.Proof (bit_eq)
variable [X : Engine]

omit X in
theorem stride_spec (W : Words64) (out source : Slice U64) (to' first step count : Usize) (hs : source.val.length < lanes)
    (ho : to'.val + count.val ≤ 64 * out.val.length) (hl : out.val.length < 2 ^ 32)
    (h : ∀ i < count.val, first.val + i * step.val < 64 * source.val.length) :
    batch.stride out to' source (first, step, count) ⦃ r => r.val.length = out.val.length ∧ ∀ j, bit r.val j =
      (bit out.val j || (decide (to'.val ≤ j ∧ j < to'.val + count.val) && bit source.val (first.val + (j - to'.val) * step.val))) ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  simp only [lanes] at hs
  unfold batch.stride batch.stride_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = out.val.length ∧ ∀ j, bit r.val j =
      (bit out.val j || (decide (to'.val ≤ j ∧ j < to'.val + k) && bit source.val (first.val + (j - to'.val) * step.val)))) _ _ _ _ (by simp)
    ⟨rfl, fun j => by simp; omega⟩ ?_ ?_
  · intro i it it' r hi e ⟨h1, h2⟩
    have hi' := h i.val hi
    simp only [batch.stride_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨lane, el⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step as ⟨s, es⟩
    have p11 : i11.val = (to'.val + i.val) / 64 := by rw [e11, e10]
    have b6 : i6.val = (bit source.val (first.val + i.val * step.val)).toNat := by
      rw [bit_eq, ← e1, ← el, ← e2, ← e4, getElem!_pos _ _ (by omega), ← e3, e6, UScalar.val_and, e5]
      simp [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one (i3.val >>> i4.val) with c | c <;> simp [c]
    have key := bit_or r.val (to'.val + i.val) i9 i13 _ (by omega) (by rw [e9, b6, e8, e7])
      (by rw [e13, UScalar.val_or, e12]; simp only [p11])
    refine ⟨_, rfl, by simp [es, h1], fun j => ?_⟩
    rw [es, Slice.set_val_eq, p11, key, h2]
    by_cases c : j = to'.val + i.val
    · subst c; simp
    · have : (to'.val ≤ j ∧ j < to'.val + (i.val + 1)) ↔ (to'.val ≤ j ∧ j < to'.val + i.val) := by omega
      simp [c, this]
  · intro it it' r e h
    simpa [batch.stride_loop.body, e] using h

omit X in
theorem strided_or (W : Words64) (out source : Slice U64) (to' m first step count : Usize) (A : ℕ) (hs : source.val.length < lanes)
    (hm : 0 < m.val) (hA : out.val.length = m.val * A) (ho : to'.val + count.val ≤ 64 * A) (hl : out.val.length < 2 ^ 32)
    (h : ∀ i < count.val, first.val + i * step.val < 64 * (source.val.length / m.val)) :
    batch.strided out to' source m (first, step, count) ⦃ r => r.val.length = out.val.length ∧ ∀ c < m.val, ∀ t < 64 * A,
      bit r.val (64 * (c * A) + t) = (bit out.val (64 * (c * A) + t) ||
        (decide (to'.val ≤ t ∧ t < to'.val + count.val) && planeBit m.val source.val c (first.val + (t - to'.val) * step.val))) ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  unfold batch.strided batch.strided_loop
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have ea' : a.val = A := by rw [ea]; simp [hA, Nat.mul_div_cancel_left _ hm]
  have eb' : b.val = source.val.length / m.val := by simpa using eb
  have hb : m.val * b.val ≤ source.val.length := by rw [eb']; exact Nat.mul_div_le _ _
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = out.val.length ∧ ∀ c < m.val, ∀ t < 64 * A,
      bit r.val (64 * (c * A) + t) = (bit out.val (64 * (c * A) + t) || (decide (c < k) &&
        (decide (to'.val ≤ t ∧ t < to'.val + count.val) && planeBit m.val source.val c (first.val + (t - to'.val) * step.val))))) _ _ _ _
    (by simp) ⟨rfl, fun c _ t _ => by simp⟩ ?_ ?_
  · intro c it it' r hc e ⟨h1, h2⟩
    have ha : (c.val + 1) * a.val ≤ m.val * a.val := Nat.mul_le_mul_right _ hc
    have hb' : (c.val + 1) * b.val ≤ m.val * b.val := Nat.mul_le_mul_right _ hc
    simp only [lanes] at hs
    rw [Nat.succ_mul] at ha hb'
    rw [ea'] at ha
    simp only [batch.strided_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have x1 : i1.val * a.val = c.val * A + A := by rw [e1, Nat.succ_mul, ea']
    rw [ea'] at ei
    step as ⟨i2, e2⟩
    step as ⟨s, back, es, ls, eback⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have x4 : i4.val * b.val = c.val * b.val + b.val := by rw [e4, Nat.succ_mul]
    step as ⟨i5, e5⟩
    step as ⟨s1, es1, ls1⟩
    have ls : s.val.length = A := by simp only [Slice.length] at ls; omega
    have ls1 : s1.val.length = b.val := by simp only [Slice.length] at ls1; omega
    have hA' : A ≤ out.val.length := by omega
    have hb1 : b.val ≤ source.val.length := by omega
    refine spec_bind (stride_spec W s s1 to' first step count (by simp only [lanes]; omega) (by omega) (by omega)
      (by rw [ls1, eb']; exact h)) ?_
    rintro s2 ⟨l2, p2⟩
    simp only [spec_ok]
    refine ⟨_, rfl, by simp [eback, h1], fun c' hc' t ht => ?_⟩
    rw [eback, Slice.setSlice!_val, ei, bit_plane _ _ _ _ _ _ (by omega) (by omega) ht]
    split
    · next d =>
      subst d
      rw [p2, es, bit_slice _ _ _ _ (by omega), ei, h2 _ hc' t ht]
      by_cases g : to'.val ≤ t ∧ t < to'.val + count.val
      · have := h (t - to'.val) (by omega)
        rw [es1, bit_slice _ _ _ _ (by omega), e3, eb']; simp [planeBit]
      · simp [g]
    · next d =>
      rw [h2 _ hc' t ht]
      have : c' < c.val + 1 ↔ c' < c.val := by omega
      simp [this]
  · intro it it' r e h
    simp only [batch.strided_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h.1, fun c hc t ht => ?_⟩
    rw [h.2 c hc t ht]; simp [hc]

omit X in
theorem have_spec (W : Words64) (list : Slice U32) (h : list.val.length < lanes) : batch.have list ⦃ r => r.val = having (nats list.val) ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  simp only [lanes] at h
  unfold batch.have batch.have_loop
  step as ⟨n, en⟩
  step as ⟨out, eo⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = upTo list.val.length 64 ∧ ∀ j, bit r.val j =
      (decide (j < k) && decide ((nats list.val)[j]! ≠ noLane))) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by rw [eo, List.length_replicate, en]; simp [upTo], fun j => by rw [eo, bit_zeros]; simp⟩
  · intro i it it' r hi e ⟨h1, h2⟩
    simp only [batch.have_loop.body, e, bind_tc_ok]
    have hi : i.val < list.val.length := by simpa using hi
    have : i.val / 64 < r.val.length := by rw [h1, upTo]; omega
    step as ⟨x, ex⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, back, e5, eback⟩
    step as ⟨i6, e6⟩
    have key := bit_or r.val i.val i3 i6 _ this (by rw [e3, e1, e2]) (by rw [e6, UScalar.val_or, e5]; simp only [e4])
    have hx : (x != seed_engine.program.NONE) = decide ((nats list.val)[i.val]! ≠ noLane) := by
      have : (nats list.val)[i.val]! = x.val := by rw [ex, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]
      have hn : seed_engine.program.NONE.val = noLane := by simp [seed_engine.program.NONE, noLane]; rfl
      rw [this, ← hn]
      by_cases c : x = seed_engine.program.NONE
      · simp [c]
      · have : x.val ≠ seed_engine.program.NONE.val := fun e => c (UScalar.eq_of_val_eq e)
        simp [c, this]
    refine ⟨_, rfl, by simp [eback, h1], fun j => ?_⟩
    rw [eback, alloc.vec.Vec.set_val_eq, e4, key, h2, hx]
    by_cases c : j = i.val
    · subst c; simp
    · have : j < i.val + 1 ↔ j < i.val := by omega
      simp [c, this]
  · intro it it' r e h
    simp only [batch.have_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, eq_packed (by simpa [nats] using h.1) fun j _ => ?_⟩
    rw [h.2]; simp [nats]

omit X in
theorem having_length (l : List ℕ) : (having l).length = upTo l.length 64 := packed_length _ _
omit X in
theorem planar_length (m n f) : (planar m n f).length = m * upTo n 64 := by simp only [planar, packed_length]
omit X in
theorem given_of {α : Type} {p : Prop} {a b : α} (h : given p a = some b) : p ∧ b = a := by
  unfold given at h; split at h <;> simp_all
omit X in
theorem strided_length {m all a b c l} (h : strided m all a b c = some l) : l.length = m * upTo (c * all.length) 64 := by
  rw [(given_of h).2, planar_length]
omit X in
theorem zeros_planar (m n : ℕ) : planar m n (fun _ _ => false) = .replicate (m * upTo n 64) 0#u64 :=
  (eq_planar (by simp) fun _ _ _ _ => by simp [bit_zeros]).symm
omit X in
theorem le_upTo (n : ℕ) : n ≤ 64 * upTo n 64 ∧ upTo n 64 ≤ n := by unfold upTo; omega
omit X in
/-- One vector into zeros. -/
theorem strided_spec {l} (W : Words64) (out source : Slice U64) (m first step count : Usize) (hs : source.val.length < lanes)
    (ho : out.val = .replicate (m.val * upTo count.val 64) 0#u64) (h : strided m.val [source.val] first.val step.val count.val = some l) :
    batch.strided out 0#usize source m (first, step, count) ⦃ r => r.val = l ⦄ := by
  obtain ⟨⟨hm, h8, hc, hg⟩, rfl⟩ := given_of h
  have u := le_upTo count.val
  have hl : out.val.length = m.val * upTo count.val 64 := by simp [ho]
  have := Nat.mul_le_mul h8 u.2
  simp only [lanes, List.length_singleton, Nat.one_mul, Nat.mul_one] at hc ⊢
  refine spec_mono (strided_or W out source 0#usize m first step count _ hs hm hl (by simpa using u.1) (by omega) (hg _ (by simp))) ?_
  rintro r ⟨h1, h2⟩
  refine eq_planar (h1.trans hl) fun c hc t ht => ?_
  rw [h2 c hc t ht, ho, bit_zeros]
  by_cases g : t < count.val
  · simp [g, Nat.div_eq_of_lt g, Nat.mod_eq_of_lt g]
  · simp [g]

/-- The calls on the run give the vectors all. -/
theorem table_spec {all l} (W : Words64) (run : X.Run) (wires : Slice seed_engine.program.Wire) (m first step count : Usize)
    (hp : List.Forall₂ (fun w v => ∃ s, X.run_bits run w = ok s ∧ s.val = v ∧ v.length < lanes) wires.val all)
    (h : strided m.val all first.val step.val count.val = some l) : batch.table run wires m (first, step, count) ⦃ r => r.val = l ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  obtain ⟨⟨hm, h8, hc, hg⟩, rfl⟩ := given_of h
  have len := hp.length_eq
  have u := le_upTo (count.val * all.length)
  have := Nat.mul_le_mul h8 u.2
  simp only [lanes] at hc
  rw [Nat.mul_comm] at hc
  unfold batch.table batch.table_loop
  have x4 : count.val * wires.len.val = count.val * all.length := by simp [len]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have x5 : i5.val = upTo (count.val * all.length) 64 := by rw [e5, e4, x4, upTo]
  have x6 : m.val * i5.val < 2 ^ 32 := by rw [x5]; omega
  step as ⟨i6, e6⟩
  step as ⟨out, eo⟩
  generalize hA : upTo (count.val * all.length) 64 = A at *
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = m.val * A ∧ ∀ c < m.val, ∀ t < 64 * A,
      bit r.val (64 * (c * A) + t) = (decide (t < k * count.val) &&
        planeBit m.val all[t / count.val]! c (first.val + t % count.val * step.val))) _ _ _ _ (by simp)
    ⟨by simp [eo, e6, x5], fun c _ t _ => by simp [eo, bit_zeros]⟩ ?_ ?_
  · intro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < wires.val.length := by simpa using hk
    have hk' : k.val < all.length := by omega
    have hle : k.val * count.val + count.val ≤ count.val * all.length := by
      rw [← Nat.succ_mul, Nat.mul_comm count.val]; exact Nat.mul_le_mul_right _ hk'
    obtain ⟨s1, es1, ev, hv⟩ := List.Forall₂.get hp hk hk'
    simp only [List.get_eq_getElem] at es1 ev hv
    simp only [batch.table_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    generalize hs : r.slice = s
    step as ⟨i3, e3⟩
    step as ⟨w, ew⟩
    rw [ew, show yedoma.seed_engine.run.Run.bits run wires.val[k.val] = ok s1 from es1, bind_tc_ok]
    have ls : s.val = r.val := by rw [← hs]; rfl
    refine spec_bind (strided_or W s s1 i3 m first step count A (ev ▸ hv) hm (by rw [ls, h1]) (by omega) (by rw [ls, h1]; omega)
      (ev ▸ hg _ (List.getElem_mem hk'))) ?_
    rintro s2 ⟨l2, p2⟩
    simp only [spec_ok]
    refine ⟨_, rfl, by simp [l2, ls, h1], fun c hc t ht => ?_⟩
    rw [vec_mk_val, p2 c hc t ht, ls, h2 c hc t ht, e3, ev]
    by_cases g : k.val * count.val ≤ t ∧ t < k.val * count.val + count.val
    · have d : t / count.val = k.val := Nat.div_eq_of_lt_le g.1 (by rw [Nat.succ_mul]; exact g.2)
      have d' : t % count.val = t - k.val * count.val := by rw [Nat.mod_def, d, Nat.mul_comm]
      simp [g, d, d', hk', Nat.succ_mul, show ¬ t < k.val * count.val by omega]
    · have : t < (k.val + 1) * count.val ↔ t < k.val * count.val := by rw [Nat.succ_mul]; omega
      simp [g, this]
  · intro it it' r e h
    simp only [batch.table_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, eq_planar (by rw [hA]; exact h.1) fun c hc t ht => ?_⟩
    rw [hA] at ht ⊢
    rw [h.2 c hc t ht]; simp [len, Nat.mul_comm]

theorem top_in_spec {all l} (W : Words64) (run : X.Run) (r : layout.Rounding) (m s a len : Usize)
    (hp : List.Forall₂ (fun (d : ℕ) v => ∃ t ∈ r.tops.val[d]?, ∃ w ∈ t.val[s.val]?, ∃ x, X.run_bits run w = ok x ∧ x.val = v ∧ v.length < lanes)
      (List.range 4) all)
    (h : strided m.val all (a.val * len.val) 1 len.val = some l) (ha : a.val < lanes) :
    batch.top_in run r m s a len ⦃ o => o.val = l ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  obtain ⟨⟨hm, h8, hc, hg⟩, rfl⟩ := given_of h
  have len4 : all.length = 4 := by simpa using hp.length_eq.symm
  rw [len4] at hc ⊢
  have u := le_upTo (len.val * 4)
  have := Nat.mul_le_mul h8 u.2
  simp only [lanes] at hc ha
  unfold batch.top_in batch.top_in_loop
  step as ⟨i, ei⟩
  step as ⟨words, ew⟩
  have x5 : words.val = upTo (len.val * 4) 64 := by rw [ew, ei, Nat.mul_comm, upTo]
  have x6 : m.val * words.val < 2 ^ 32 := by rw [x5]; omega
  step as ⟨i1, e1⟩
  step as ⟨out, eo⟩
  step as ⟨i2, e2⟩
  rw [← x5] at u
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val.length = m.val * words.val ∧ ∀ c < m.val, ∀ t < 64 * words.val,
      bit o.val (64 * (c * words.val) + t) = (decide (t < len.val * 4 ∧ t / len.val * m.val + c < k) &&
        planeBit m.val all[t / len.val]! c (a.val * len.val + t % len.val * 1))) _ _ _ _ (by simp)
    ⟨by simp [eo, e1], fun c _ t _ => by simp [eo, bit_zeros]⟩ ?_ ?_
  · intro k it it' o hk e ⟨h1, h2⟩
    have hd : k.val / m.val < 4 := by rw [Nat.div_lt_iff_lt_mul hm]; omega
    have hcm : k.val % m.val < m.val := Nat.mod_lt _ hm
    obtain ⟨tp, etp, w, ew', x, ex, ev, hv⟩ := List.Forall₂.get hp (i := k.val / m.val) (by simpa using hd) (by omega)
    simp only [List.get_eq_getElem, List.getElem_range, Option.mem_def, List.getElem?_eq_some_iff] at etp ew' ev hv
    obtain ⟨ht, etp⟩ := etp
    obtain ⟨hw, ew'⟩ := ew'
    simp only [batch.top_in_loop.body, e, bind_tc_ok]
    step as ⟨j1, f1⟩
    step as ⟨v, fv⟩
    have fv' : v = tp := by rw [fv, ← etp]; simp only [f1]
    subst fv'
    step as ⟨w', fw⟩
    rw [fw, ew', show yedoma.seed_engine.run.Run.bits run w = ok x from ex, bind_tc_ok]
    step as ⟨c, fc⟩
    step as ⟨each, fe⟩
    have fe' : each.val = x.val.length / m.val := by simpa using fe
    have hb : m.val * each.val ≤ x.val.length := by rw [fe']; exact Nat.mul_div_le _ _
    have hb' : (c.val + 1) * each.val ≤ m.val * each.val := Nat.mul_le_mul_right _ (by omega)
    have ha' : (c.val + 1) * words.val ≤ m.val * words.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at ha' hb'
    have hx : x.val.length < 2 ^ 24 := by rw [ev]; exact hv
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    have y4 : j4.val * each.val = c.val * each.val + each.val := by rw [f4, Nat.succ_mul]
    step as ⟨j5, f5⟩
    step as ⟨plane, fp, lp⟩
    step as ⟨j6, f6⟩
    step as ⟨j7, f7⟩
    have y7 : j7.val * words.val = c.val * words.val + words.val := by rw [f7, Nat.succ_mul]
    step as ⟨j8, f8⟩
    step as ⟨s1, back, fs, ls, eback⟩
    step as ⟨j9, f9⟩
    have y9 : j9.val * len.val + len.val ≤ len.val * 4 := by
      rw [← Nat.succ_mul, Nat.mul_comm len.val]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨j10, f10⟩
    have y11 : a.val * len.val < 2 ^ 48 := by
      have := Nat.mul_lt_mul'' ha (show len.val < 2 ^ 24 by omega); omega
    step as ⟨j11, f11⟩
    have ls' : s1.val.length = words.val := by simp only [Slice.length] at ls; omega
    have lp' : plane.val.length = each.val := by simp only [Slice.length] at lp; omega
    have inner : ∀ i < len.val, (j10.val + i) / len.val = k.val / m.val ∧ (j10.val + i) % len.val = i := fun i hi => by
      rw [f10, f9, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    have km : k.val / m.val * m.val + c.val = k.val := by rw [fc, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have room : j11.val + len.val ≤ 64 * each.val ∨ len.val = 0 := by
      rcases Nat.eq_zero_or_pos len.val with z | z
      · exact .inr z
      · have := hg _ (List.getElem_mem (show k.val / m.val < all.length by omega)) (len.val - 1) (by omega)
        rw [← ev, ← fe'] at this; omega
    refine spec_bind (SeedEngine.Proof.copy_bits_spec W s1 plane j10 j11 len (by omega) (by omega) (by omega)
      (by rcases room with z | z <;> simp_all) fun i hi => ?_) ?_
    · rw [fs, bit_slice _ _ _ _ (by omega), f6, h2 _ (by omega) _ (by omega), (inner i hi).1]; simp [km]
    rintro s2 ⟨l2, p2⟩
    simp only [spec_ok]
    refine ⟨_, rfl, by simp [eback, h1], fun c' hc' t ht => ?_⟩
    rw [show (back s2).val = o.val.setSlice! j6.val s2.val by rw [eback]; simp [alloc.vec.Vec.setSlice!]; rfl, f6, bit_plane _ _ _ _ _ _ (by omega) (by omega) ht]
    have other (h : ¬ (t / len.val = k.val / m.val ∧ c' = c.val)) : t / len.val * m.val + c' ≠ k.val := fun z => h (by
      rw [fc, ← z, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hc', Nat.mod_eq_of_lt hc']; simp)
    split
    · next d =>
      subst d
      rw [p2]
      split
      · next g =>
        have := inner (t - j10.val) (by omega)
        rw [show j10.val + (t - j10.val) = t by omega] at this
        rw [fp, bit_slice _ _ _ _ (by omega), f3, f11, fe', ev, this.1, this.2]
        simp [planeBit, km, show t < len.val * 4 by omega, show k.val / m.val < all.length by omega]
      · next g =>
        rw [fs, bit_slice _ _ _ _ (by omega), f6, h2 _ hc' t ht]
        by_cases z : len.val = 0
        · simp [z]
        have : t / len.val * m.val + c.val ≠ k.val := other fun y => g (by
          have := Nat.div_add_mod t len.val
          have := Nat.mod_lt t (Nat.pos_of_ne_zero z)
          rw [f10, f9, ← y.1, Nat.mul_comm]; omega)
        simp [show t / len.val * m.val + c.val < k.val + 1 ↔ t / len.val * m.val + c.val < k.val by omega]
    · next d =>
      have := other fun y => d y.2
      rw [h2 _ hc' t ht]
      simp [show t / len.val * m.val + c' < k.val + 1 ↔ t / len.val * m.val + c' < k.val by omega]
  · intro it it' o e h
    simp only [batch.top_in_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, eq_planar (by rw [← x5]; exact h.1) fun c hc t ht => ?_⟩
    rw [← x5] at ht ⊢
    rw [h.2 c hc t ht, e2]
    by_cases g : t < len.val * 4
    · have : t / len.val + 1 ≤ 4 := Nat.div_lt_of_lt_mul g
      have := Nat.mul_le_mul_right m.val this
      rw [Nat.succ_mul] at this
      simp [g, show t / len.val * m.val + c < 4 * m.val by omega]
    · simp [g]

end Refine.Yedoma.Proof.Batch
