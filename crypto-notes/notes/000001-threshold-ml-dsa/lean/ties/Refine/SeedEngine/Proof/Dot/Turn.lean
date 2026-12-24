import Refine.SeedEngine.Proof.Dot.Base
/-! # Runs of words, and planes under a map -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem sum_grid {R : Type} [AddCommMonoid R] (n m : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (n * m), f i = ∑ a ∈ range n, ∑ j ∈ range m, f (a * m + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- A loop that writes run i of len words into zeros at turn i. -/
theorem run_loop (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) (Slice U64))) (n : Usize) (len : ℕ)
    (out : Slice U64) (f : ℕ → ℕ → K) (hl : out.val.length = n.val * len) (hz : ∀ i, bit out.val i = false)
    (hs : ∀ (i : Usize) it it' (x : Slice U64), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = n.val * len →
      (∀ t, bit (x.val.slice (i.val * len) (i.val * len + len)) t = false) → body (it, x) ⦃ r => ∃ y v, r = .cont (it', y) ∧
        y.val = x.val.setSlice! (i.val * len) v ∧ v.length = len ∧ ∀ t < 64 * len, bitK (bit v t) = f i.val t ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => r.val.length = n.val * len ∧
      ∀ i < n.val, ∀ t < 64 * len, bitK (bit r.val (64 * (i * len) + t)) = f i t ⦄ := by
  refine index_loop body (fun k x => x.val.length = n.val * len ∧ (∀ i < k, ∀ t < 64 * len, bitK (bit x.val (64 * (i * len) + t)) = f i t) ∧
    ∀ j, 64 * (k * len) ≤ j → bit x.val j = false) _ _ n out (by simp) ⟨hl, by simp, fun j _ => hz j⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have le := plane_le (w := len) hi
    refine spec_mono (hs i it it' x hi e h0 fun t => ?_) ?_
    · by_cases c : t < 64 * len
      · rw [bit_slice (by omega) (by omega)]; exact h2 _ (by omega)
      · exact bit_high (by simp only [List.slice, List.length_take, List.length_drop]; omega)
    rintro _ ⟨y, v, rfl, hy, hv, p⟩
    refine ⟨_, rfl, by rw [hy, List.length_setSlice!, h0], fun k hk t ht => ?_, fun j hj => ?_⟩
    · rw [hy, bit_setSlice (by omega), hv]
      by_cases c : k = i.val
      · subst c; rw [if_pos (by omega), Nat.add_sub_cancel_left, p t ht]
      · have := plane_le (w := len) (show k < i.val by omega)
        rw [if_neg (by omega), h1 k (by omega) t ht]
    · rw [Nat.add_mul, one_mul] at hj
      rw [hy, bit_setSlice (by omega), hv, if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h.1, h.2.1⟩

theorem add_plane_spec (into x : Slice U64) (h : x.val.length ≤ into.val.length) :
    terms.dot.add_plane into x ⦃ r => r.val.length = into.val.length ∧ ∀ i, bit r.val i = (bit into.val i ^^ bit x.val i) ⦄ :=
  xor_into_spec into x h

theorem low_bit {h u b : U32} {c : ℕ} (hu : u.val = h.val >>> c) (hb : b.val = (u &&& 1#u32).val) : b = 1#u32 ↔ h.val.testBit c = true := by
  rw [UScalar.eq_equiv, hb, UScalar.val_and, hu, Nat.testBit, Nat.and_comm]
  show 1 &&& _ = 1 ↔ _
  rw [Nat.one_and_eq_mod_two]
  simp only [bne_iff_ne]
  omega

theorem add_planes_spec (unit : Slice U64) (n : Usize) (h : U32) (out : Slice U64) (hn : n.val ≤ 8)
    (hx : n.val * out.val.length ≤ unit.val.length) :
    terms.dot.add_planes unit n h out ⦃ r => r.val.length = out.val.length ∧ ∀ i < 64 * out.val.length, bitK (bit r.val i) =
      bitK (bit out.val i) + ∑ c ∈ range n.val, bitK (h.val.testBit c) * bitK (bit unit.val (64 * (c * out.val.length) + i)) ⦄ := by
  unfold terms.dot.add_planes terms.dot.add_planes_loop
  have big : unit.val.length ≤ Usize.max := unit.property
  refine index_loop _ (fun k r => r.val.length = out.val.length ∧ ∀ i < 64 * out.val.length, bitK (bit r.val i) = bitK (bit out.val i) +
      ∑ c ∈ range k, bitK (h.val.testBit c) * bitK (bit unit.val (64 * (c * out.val.length) + i))) _ _ _ out (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨l, p⟩
    have hw := plane_le (w := out.val.length) hc
    have lw : out.len.val = out.val.length := by simp
    simp only [terms.dot.add_planes_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    have hbit := low_bit hu hb
    split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have : i3.val * out.len.val = c.val * out.val.length + out.val.length := by rw [h3, lw, Nat.add_mul, one_mul]
      step as ⟨i4, h4⟩
      rw [lw] at h2
      step as ⟨src, g4, g5⟩
      have ls : src.val.length = out.val.length := by have : src.val.length = _ := g5; omega
      refine spec_bind (add_plane_spec s src (by omega)) fun r ⟨g6, g7⟩ => ?_
      refine spec_ok _ |>.2 ⟨_, rfl, g6.trans l, fun i hi => ?_⟩
      rw [g7, bitK_xor, p i hi, sum_range_succ, hbit.1 ‹_›, g4, bit_slice (by omega) (by omega), h2]
      simp [add_assoc]
    · refine spec_ok _ |>.2 ⟨_, rfl, l, fun i hi => ?_⟩
      have : h.val.testBit c.val = false := by simpa using mt hbit.2 ‹_›
      rw [p i hi, sum_range_succ, this]; simp
  · rintro it it' s e h
    simp only [terms.dot.add_planes_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem bit_drop (l : List U64) (a i : ℕ) : bit (l.drop a) i = bit l (64 * a + i) := by
  rw [bit_eq, bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
  simp [List.getElem!_eq_getElem?_getD]

/-- The words of u units under the map h. -/
def Turned (m len u : ℕ) (h : U32) (words r : List U64) : Prop := r.length = words.length ∧ ∀ k < u, ∀ a < m, ∀ t < 64 * len,
  bitK (bit r (64 * ((k * m + a) * len) + t)) = ∑ c ∈ range m, bitK (h.val.testBit (a + c)) * bitK (bit words (64 * ((k * m + c) * len) + t))

theorem turn_into_spec (words : Slice U64) (m len : Usize) (h : U32) (out : Slice U64) {u : ℕ} (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8)
    (hl : 1 ≤ len.val) (hw : words.val.length = u * m.val * len.val) (ho : out.val.length = words.val.length) (hz : ∀ i, bit out.val i = false) :
    terms.dot.turn_into words m len h out ⦃ r => Turned m.val len.val u h words.val r.val ⦄ := by
  unfold terms.dot.turn_into terms.dot.turn_into_loop
  have big : words.val.length ≤ Usize.max := words.property
  step as ⟨n, hn⟩
  have hn : n.val = u * m.val := by rw [hn, Slice.len_val, Slice.length, hw, Nat.mul_div_cancel _ hl]
  refine spec_mono (run_loop _ n len.val out (fun i t => ∑ c ∈ range m.val, bitK (h.val.testBit (i % m.val + c)) *
    bitK (bit words.val (64 * ((i / m.val * m.val + c) * len.val) + t))) (by rw [ho, hw, hn]) hz ?_ ?_) ?_
  · rintro i it it' x hi e lx zx
    have le := plane_le (w := len.val) hi
    have hk : i.val / m.val < u := (Nat.div_lt_iff_lt_mul h1).2 (hn ▸ hi)
    have le2 := plane_le (w := m.val * len.val) hk
    have ma := Nat.mod_lt i.val h1
    have dm := Nat.div_add_mod' i.val m.val
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← hw] at le2
    rw [hn, ← hw] at le lx
    simp only [terms.dot.turn_into_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i1, e1⟩
    have e1 : i1.val = i.val / m.val * m.val := by omega
    have : i1.val * len.val ≤ Usize.max := by rw [e1]; omega
    step as ⟨i2, e2⟩
    rw [e1] at e2
    step as ⟨s, g1, g2⟩
    step as ⟨g, hg⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have : i5.val * len.val = i.val * len.val + len.val := by rw [e5, Nat.add_mul, one_mul]
    step as ⟨i6, e6⟩
    step as ⟨into, back, g3, g4, g5⟩
    have li : into.val.length = len.val := by have : into.val.length = _ := g4; omega
    have ls : s.val.length = words.val.length - i2.val := g2
    refine spec_bind (add_planes_spec s m g into h8 (by rw [li]; omega)) fun r ⟨p1, p2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, r.val, rfl, by rw [g5, e4]; simp, p1.trans li, fun t ht => ?_⟩
    rw [li] at p2
    rw [p2 t ht, g3, e4, e6, this, zx, bitK_false, zero_add]
    refine sum_congr rfl fun c _ => ?_
    rw [hg, Nat.testBit_shiftRight, ha, g1, bit_drop, e2, Nat.add_mul, Nat.mul_add, Nat.add_assoc]
  · rintro it it' s e
    simp [terms.dot.turn_into_loop.body, e]
  · rintro r ⟨p1, p2⟩
    refine ⟨by rw [p1, hn, hw], fun k hk a ha t ht => ?_⟩
    have := plane_le (w := m.val) hk
    rw [p2 _ (by omega) t ht, Nat.add_comm (k * m.val) a, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_right _ _ h1, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem turned_spec (words : Slice U64) (m len : Usize) (h : U32) {u : ℕ} (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8)
    (hl : 1 ≤ len.val) (hw : words.val.length = u * m.val * len.val) :
    terms.dot.turned words m len h ⦃ r => Turned m.val len.val u h words.val r.val.val ⦄ := by
  unfold terms.dot.turned
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (turn_into_spec words m len h _ h1 h8 hl hw (by show v.val.length = _; rw [hv]; simp) fun i => ?_) fun r hr => spec_ok _ |>.2 hr
  show bit v.val i = false
  rw [hv, bit_zeros]

variable {m count : ℕ} {d : Dot} {h : U32} {words r : List U64} {T : Table}
theorem ShortLaid.turn (p : ShortLaid m count d words T) (q : Turned m (width d) count h words r) : ShortLaid m count d r (turn m h T) := by
  refine ⟨q.1.trans p.1, fun i hi c hc t ht => ?_⟩
  rw [q.2 i hi c hc t ht, sum_congr rfl fun e he => by rw [p.2 i hi e (mem_range.1 he) t ht]]
  split <;> simp [Dots.turn]
theorem LongLaid.turn {starts} (hd : 64 < d.outer.val) (p : LongLaid m count d words starts T)
    (q : ∀ u, words.length = u * m * width d → Turned m (width d) u h words r) : LongLaid m count d r starts (turn m h T) := by
  obtain ⟨p1, u, p2, p3⟩ := p
  refine ⟨p1, u, (q u p2).1.trans p2, fun i hi b hb => ?_⟩
  have := p3 i hi b hb
  split at this
  · exact fun c _ o ho => sum_eq_zero fun e he => by rw [this e (mem_range.1 he) o ho, mul_zero]
  · obtain ⟨k, hk, e, g⟩ := this
    refine ⟨k, hk, e, fun c hc o ho => ?_⟩
    rw [(q u p2).2 k hk c hc o (by rw [width, if_pos hd]; omega)]
    exact sum_congr rfl fun a ha => by rw [g a (mem_range.1 ha) o ho]

end Refine.SeedEngine.Batch.Proof.Dots
