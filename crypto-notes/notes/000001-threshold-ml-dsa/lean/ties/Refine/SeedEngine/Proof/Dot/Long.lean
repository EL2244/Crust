import Refine.SeedEngine.Proof.Dot.LongLay
import Refine.SeedEngine.Proof.Dot.LongRun
/-! # Dots of bits with long entries -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem lay_long_spec (W : Words64) (planes : Slice U64) (m : Usize) (v : View) (count : Usize) (d : Dot) (w : ℕ)
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * w) (hw : w < 2 ^ 32) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20)
    (hi : Size d.inner) (ho : Size d.outer) (long : 64 < d.outer.val) : terms.dot.lay planes m v count d ⦃ r =>
      LongLaid m.val count.val d r.words.val.val r.«at».val (sideBit planes.val w v d.outer.val) ⦄ := by
  have big := umax W
  have wl := width_le hi ho
  have s : terms.dot.SHORT.val = 64 := by simp [terms.dot.SHORT]
  unfold terms.dot.lay
  refine spec_bind (width_spec W d hi ho) fun len hlen => ?_
  rw [if_neg (by scalar_tac)]
  dsimp only
  step as ⟨w', hw'⟩
  have ew : w'.val = w := by rw [hw']; simp [hp]; exact Nat.mul_div_cancel_left _ (by omega)
  step as ⟨i2, e2⟩
  step as ⟨n, en⟩
  rw [e2, ew] at en
  have n1 : n.val ≤ 64 * w := en ▸ Nat.div_le_self _ _
  have sz := Nat.mul_le_mul h8 wl.2
  have : m.val * len.val ≤ Usize.max := by rw [hlen]; omega
  step as ⟨size, es⟩
  rw [hlen] at es
  refine spec_bind (units_spec W v count n size d hv hc hi (by omega) (by omega)) fun ⟨starts, used⟩ ⟨g1, g2, g3, g4⟩ => ?_
  have all := g2.trans (Nat.mul_le_mul hc hi.2)
  have a1 := Nat.mul_le_mul all h8
  have a2 := Nat.mul_le_mul a1 wl.2
  have lu : used.len.val = used.val.length := by simp
  have : used.len.val * m.val ≤ Usize.max := by rw [lu]; omega
  step as ⟨i6, e6⟩
  rw [lu] at e6
  have : i6.val * len.val ≤ Usize.max := by rw [e6, hlen]; omega
  step as ⟨i7, e7⟩
  rw [e6, hlen] at e7
  refine spec_bind (fromElem_spec _ _ rfl i7) fun z hz => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lz : z.slice.val = List.replicate i7.val 0#u64 := hz
  refine spec_bind (lay_units_spec W planes m used.deref d z.slice w h1 h8 hp hw hi ho long (fun x hx => ?_) (by simpa using by omega)
    (by rw [lz, deref_val, List.length_replicate, e7]) fun t => by rw [lz, bit_zeros]) fun r ⟨r1, r2⟩ => ?_
  · have := plane_le (w := d.outer.val) (g3 x (by simpa using hx))
    have := Nat.div_mul_le_self (64 * w) d.outer.val
    rw [← en] at this
    omega
  rw [deref_val] at r2
  refine spec_ok _ |>.2 ⟨g1, used.val.length, by rw [← e7]; simpa [lz] using r1, fun i hi' b hb => ?_⟩
  have lt : i * d.inner.val + b < count.val * d.inner.val := by have := plane_le (w := d.inner.val) hi'; omega
  have g := g4 _ lt
  rw [show (i * d.inner.val + b) / d.inner.val = i by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add],
    show (i * d.inner.val + b) % d.inner.val = b by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb], en] at g
  dsimp only
  unfold sideBit
  cases e : entryOf v (64 * w / d.outer.val) i b with
  | none =>
    rw [e] at g
    rw [show starts.val[i * d.inner.val + b]! = none from g]
    exact fun _ _ _ _ => rfl
  | some j =>
    rw [e] at g
    obtain ⟨x, ex, k, hk, a, c⟩ := g
    rw [ex]
    refine ⟨k, hk, by rw [a, es], fun p hp o ho => ?_⟩
    have := r2 (k * m.val + p) (by have := plane_le (w := m.val) hk; omega) o ho
    rw [show (k * m.val + p) / m.val = k by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add],
      show (k * m.val + p) % m.val = p by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp], c] at this
    exact congrArg bitK this

/-- The units of a row lie inside the words. -/
theorem LongLaid.fits {m count d words starts T} (h : LongLaid m count d words starts T) {i} (hi : i < count) :
    ∀ x ∈ starts.slice (i * d.inner.val) (i * d.inner.val + d.inner.val), ∀ u ∈ x, u.val + m * width d ≤ words.length := by
  obtain ⟨l, n, e, g⟩ := h
  intro x hx u hu
  have p := plane_le (w := d.inner.val) hi
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
  have hb' : b < d.inner.val := by simp [List.slice] at hb; omega
  have := g i hi b hb'
  rw [← List.getElem!_slice _ (i * d.inner.val + d.inner.val) _ _ (by omega), getElem!_pos _ b hb, show _[b] = some u from hu] at this
  obtain ⟨k, hk, a, -⟩ := this
  have := plane_le (w := m * width d) hk
  rw [e, a, Nat.mul_assoc]; omega

theorem unitSum_eq {m r c d a b sa sb A B rows cols} (ha : LongLaid m rows d a sa A) (hb : LongLaid m cols d b sb B) (hr : r < rows)
    (hc : c < cols) {t} (ht : t < d.inner.val) {o} (ho : o < d.outer.val) :
    unitSum a b m (width d) sa[r * d.inner.val + t]! sb[c * d.inner.val + t]! o = ∑ p ∈ range m, A r t p o * B c t p o := by
  obtain ⟨-, _, -, ga⟩ := ha
  obtain ⟨-, _, -, gb⟩ := hb
  have ga := ga r hr t ht
  have gb := gb c hc t ht
  generalize sa[r * d.inner.val + t]! = x at *
  generalize sb[c * d.inner.val + t]! = y at *
  cases x with
  | none => exact (sum_eq_zero fun p hp => by rw [ga p (mem_range.1 hp) o ho, zero_mul]).symm
  | some x => cases y with
    | none => exact (sum_eq_zero fun p hp => by rw [gb p (mem_range.1 hp) o ho, mul_zero]).symm
    | some y =>
      obtain ⟨k, -, e, f⟩ := ga
      obtain ⟨k', -, e', f'⟩ := gb
      refine sum_congr rfl fun p hp => ?_
      rw [← f p (mem_range.1 hp) o ho, ← f' p (mem_range.1 hp) o ho, e, e', Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

theorem long_spec (W : Words64) (a b : Slice U64) (left right : terms.dot.Laid) (m : Usize) (d : Dot) (out : Slice U64) {A B : Table}
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hd : DotOk d) (long : 64 < d.outer.val)
    (ha : LongLaid m.val d.rows.val d a.val left.«at».val A) (hb : LongLaid m.val d.cols.val d b.val right.«at».val B)
    (hl : out.val.length < 2 ^ 32) (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * out.val.length) (hz : ∀ i, bit out.val i = false) :
    terms.dot.long a b left right m d out ⦃ r => r.val.length = out.val.length ∧ ∀ l, bitK (bit r.val l) = meets m.val d A B l ⦄ := by
  have big := umax W
  obtain ⟨so, sr, sc, si⟩ := hd.sizes
  have wl := width_le si so
  obtain ⟨ol, four⟩ := outer_le long
  have m1 := Nat.mul_le_mul h8 si.2
  have m2 := Nat.mul_le_mul sr.2 sc.2
  have la := ha.1
  have lb := hb.1
  have pa := left.«at».property
  have pb := right.«at».property
  have := sc.1
  have := si.2
  unfold terms.dot.long terms.dot.long_loop
  refine spec_bind (width_spec W d si so) fun len hlen => ?_
  step as ⟨i, hi0⟩
  refine spec_bind (fromElem_spec _ _ rfl len) fun row hrow => ?_
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (s : Slice U64 × alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec U64) =>
      s.1.val.length = out.val.length ∧ s.2.2.val.length = width d ∧
      ∀ l, bitK (bit s.1.val l) = if l < k * d.outer.val then meets m.val d A B l else 0)
    (fun s => s.1.val.length = out.val.length ∧ ∀ l, bitK (bit s.1.val l) = meets m.val d A B l) _ _ _ (by simp)
    ⟨rfl, by simp [hrow, hlen], fun l => by simp [hz]⟩ ?_ ?_) fun ⟨o, r⟩ h => ?_
  · rintro k it it' ⟨o, ps, rw'⟩ hk e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hn] at hk
    simp only [terms.dot.long_loop.body, e, bind_tc_ok]
    have hr : k.val / d.cols.val < d.rows.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hc := Nat.mod_lt k.val (show 0 < d.cols.val by omega)
    have p1 := plane_le (w := d.inner.val) hr
    have p2 := plane_le (w := d.inner.val) hc
    have p3 := plane_le (w := d.outer.val) hk
    step as ⟨i4, e4⟩
    have : i4.val * d.inner.val ≤ Usize.max := by rw [e4]; omega
    step as ⟨r, er⟩
    step as ⟨i5, e5⟩
    have : i5.val * d.inner.val ≤ Usize.max := by rw [e5]; omega
    step as ⟨c, ec⟩
    rw [e4] at er
    rw [e5] at ec
    step as ⟨i6, e6⟩
    step as ⟨s, s1, s2⟩
    step as ⟨i7, e7⟩
    step as ⟨s', s3, s4⟩
    have ls : s.val.length = d.inner.val := by have : s.val.length = _ := s2; omega
    have ls' : s'.val.length = d.inner.val := by have : s'.val.length = _ := s4; omega
    rw [e6, er] at s1
    rw [e7, ec] at s3
    refine spec_bind (pair_spec W a.val b.val s s' m len ps a.property b.property (by omega) (by omega) h8
      (by rw [s1, hlen]; exact ha.fits hr) (by rw [s3, hlen]; exact hb.fits hc)) fun ps' ⟨f1, f2⟩ => ?_
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have lr : rw'.slice.val.length = width d := g2
    refine spec_bind (runs_spec a b ps'.deref rw'.slice (by rw [lr, deref_val, ← hlen]; exact f1) (by rw [lr]; exact four))
      fun z ⟨z1, z2⟩ => ?_
    rw [lr] at z1 z2
    rw [deref_val] at z2
    step as ⟨i8, e8⟩
    refine spec_bind (copy_bits_spec W o _ i8 0#usize d.outer (by omega) (by simp; omega) (by omega) (by simp; omega) fun j hj =>
      bitK_inj (by rw [g3, if_neg (by omega), bitK_false])) fun o' ⟨c1, c2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, c1.trans g1, z1, fun l => ?_⟩
    dsimp only
    rw [c2, Nat.add_mul, one_mul, e8]
    split
    · rename_i h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
      have hj : j < d.outer.val := by omega
      have q1 : (k.val * d.outer.val + j) / d.outer.val = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
      have q2 : (k.val * d.outer.val + j) % d.outer.val = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [if_pos h.2, meets, if_pos (by omega), q1, q2]
      have : bitK (bit z.val j) = _ := z2 j (by omega)
      refine Eq.trans (by simp) (this.trans ?_)
      rw [f2, ls]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      rw [s1, s3, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), hlen]
      exact unitSum_eq ha hb hr hc ht hj
    · rename_i h
      rw [g3]
      split_ifs <;> first | rfl | omega
  · rintro it it' ⟨o, ps, rw'⟩ e ⟨g1, g2, g3⟩
    simp only [terms.dot.long_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, g1, fun l => ?_⟩
    dsimp only at g3 ⊢
    rw [g3, hn]
    split
    · rfl
    · rw [meets, if_neg ‹_›]
  · exact spec_bind (wipe_words r) fun _ _ => spec_ok _ |>.2 h

end Refine.SeedEngine.Batch.Proof.Dots
