import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngine.Proof.Bundle.SendBits
/-! # Blocks of bits -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {m : ℕ}

/-- One run, in all planes of its block. -/
theorem lay_run (W : Words64) (blocks x : Slice U64) (mm w each b t f len : Usize) (hm : mm.val = m)
    (h8 : m ≤ 8) (hb : b.val < m) (hl : blocks.val.length = m * m * w.val)
    (hx : x.val.length = m * each.val) (hw : w.val < 2 ^ 40) (he : each.val < 2 ^ 50) (h1 : t.val + len.val ≤ 64 * w.val)
    (h2 : f.val + len.val ≤ 64 * each.val) (hz : ∀ c < m, ∀ i < len.val, bit blocks.val (64 * ((b.val * m + c) * w.val) + (t.val + i)) = false) :
    bundle.firm.lay_loop0_loop0 ⟨0#usize, mm⟩ mm blocks x each w b t f len ⦃ r => r.val.length = m * m * w.val ∧ ∀ e, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = if (b.val * m ≤ e ∧ e < b.val * m + m) ∧ t.val ≤ i ∧ i < t.val + len.val then
        bit x.val (64 * ((e - b.val * m) * each.val) + (f.val + (i - t.val))) else bit blocks.val (64 * (e * w.val) + i) ⦄ := by
  have M := umax W
  have b1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hb
  have b2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
  have b3 : m * m * w.val ≤ 8 * 8 * w.val := Nat.mul_le_mul_right _ b2
  have b4 : m * each.val ≤ 8 * each.val := Nat.mul_le_mul_right _ h8
  rw [Nat.add_mul, one_mul] at b1
  unfold bundle.firm.lay_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * m * w.val ∧ ∀ e, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = if (b.val * m ≤ e ∧ e < b.val * m + k) ∧ t.val ≤ i ∧ i < t.val + len.val then
        bit x.val (64 * ((e - b.val * m) * each.val) + (f.val + (i - t.val))) else bit blocks.val (64 * (e * w.val) + i)) _ _ _ _ (by simp)
      ⟨hl, fun e i _ => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro c it it' v hc n ⟨g1, g2⟩
    rw [hm] at hc
    have c1 : (b.val * m + c.val + 1) * w.val ≤ m * m * w.val := Nat.mul_le_mul_right _ (by omega)
    have c2 : (c.val + 1) * each.val ≤ m * each.val := Nat.mul_le_mul_right _ hc
    have c3 : (c.val + 1) * each.val = c.val * each.val + each.val := by rw [Nat.add_mul, one_mul]
    rw [Nat.add_mul _ 1, one_mul] at c1
    simp only [bundle.firm.lay_loop0_loop0.body, n, bind_tc_ok]
    have : b.val * mm.val = b.val * m := by rw [hm]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = b.val * m + c.val := by omega
    have : i2.val * w.val = (b.val * m + c.val) * w.val := by rw [e2]
    step as ⟨i3, e3⟩
    have e3 : i3.val = (b.val * m + c.val) * w.val := by omega
    step as ⟨s, back, s1, s2, s3⟩
    have s2 : s.val.length = v.val.length - i3.val := s2
    have : w.val ≤ s.length := by show _ ≤ s.val.length; omega
    step as ⟨into, back1, t1, t2, t3⟩
    have t2 : into.val.length = w.val := t2
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have : i6.val * each.val = (c.val + 1) * each.val := by rw [e6]
    step as ⟨i7, e7⟩
    step as ⟨u, u1, u2⟩
    have u2 : u.val.length = i7.val - i5.val := u2
    have old : ∀ i < 64 * w.val, bit into.val i = bit blocks.val (64 * ((b.val * m + c.val) * w.val) + i) := fun i hi => by
      rw [t1, bit_slice _ (by simpa using hi), s1, mul_zero, zero_add, bit_drop, e3, g2 _ i hi, if_neg (by omega)]
    step with copy_bits_spec W into u t f len (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by rw [old _ (by omega)]; exact hz _ hc i hi) as ⟨y, y1, y2⟩
    have hs : (back (back1 y)).val = v.val.setSlice! ((b.val * m + c.val) * w.val)
        ((v.val.drop ((b.val * m + c.val) * w.val)).setSlice! 0 y.val) := by rw [s3, t3, s1, e3]
    refine ⟨_, rfl, by rw [hs, List.length_setSlice!, g1], fun e i hi => ?_⟩
    rw [hs, bit_set_plane _ _ (by omega) (by omega) hi]
    split
    · subst e
      rw [y2, old i hi]
      by_cases d : t.val ≤ i ∧ i < t.val + len.val
      · rw [if_pos d, if_pos (by omega), u1, bit_slice _ (by omega), e5, Nat.add_sub_cancel_left]
      · rw [if_neg d, if_neg (by omega)]
    · rw [g2 e i hi]
      exact if_congr (by omega) rfl rfl
  · rintro it it' v n h
    simp only [bundle.firm.lay_loop0_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hm ▸ h⟩

/-- The blocks hold the points l as lanes of a slot. -/
abbrev Blocks := Batch.Proof.Laid

theorem lay_spec (W : Words64) (e : small.Small) (blocks x : Slice U64) (a count points : Usize) {l v : List K} (he : IsSmall e m)
    (hb : Blocks m points.val blocks.val l) (ha : l.length = a.val) (hx : Planes m m count.val x.val v)
    (room : a.val + count.val ≤ m * points.val) (hp : points.val < 2 ^ 40) :
    bundle.firm.lay e blocks x (a, count) points ⦃ r => Blocks m points.val r.val (l ++ v) ⦄ := by
  have M := umax W
  obtain ⟨hd, hm, -⟩ := he
  have h8 := hd.bounds.2.1
  have big : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  have hv := hx.length
  have hxv : ∀ i < count.val, lane m ((count.val + 63) / 64) x.val i = v.getD i 0 := fun i hi => hx.lane_getD (by omega)
  have hx := hx.words
  unfold bundle.firm.lay
  step with runs_spec a count points (by omega) (by omega) as ⟨parts, hr⟩
  obtain ⟨d, d0, d1, hr⟩ := hr
  step as ⟨each, he⟩
  step as ⟨w, hw⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  have he : each.val = (count.val + 63) / 64 := he
  unfold bundle.firm.lay_loop0
  refine index_loop _ (fun k (r : Slice U64) => Blocks m points.val r.val (l ++ v.take (d k))) _ _ _ _ (by simp) (by simpa [d0] using hb) ?_ ?_
  · rintro k it it' s hk n ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hr k.val hk
    have pos : 0 < points.val := by omega
    have dm := Nat.div_add_mod' (a.val + d k.val) points.val
    have lt := Nat.mod_lt (a.val + d k.val) pos
    have hb : (a.val + d k.val) / points.val < m := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    rw [← hw] at g1 g2
    rw [← he] at hx hxv
    simp only [bundle.firm.lay_loop0.body, n, bind_tc_ok]
    step as ⟨part, hpart⟩
    rw [← hpart] at r4
    step with part_at part 0#usize r4 (by simp) as ⟨b, e0⟩
    step with part_at part 1#usize r4 (by simp) as ⟨t, e1⟩
    step with part_at part 2#usize r4 (by simp) as ⟨f, e2⟩
    step with part_at part 3#usize r4 (by simp) as ⟨len, e3⟩
    have e0 : b.val = (a.val + d k.val) / points.val := e0
    have e1 : t.val = (a.val + d k.val) % points.val := e1
    have e2 : f.val = d k.val := e2
    have e3 : len.val = d (k.val + 1) - d k.val := e3
    rw [← e0] at dm hb
    rw [← e1] at dm lt r3
    step with lay_run W s x e.m w each b t f len hm h8 hb g1 hx (by omega) (by omega) (by omega) (by omega) (fun c hc i hi => by
      have := g2 b.val hb (t.val + i) (by omega)
      rw [if_pos (by omega), getD_take (by omega), if_neg (by omega), if_neg (by omega), lane_drop] at this
      exact Rings.bits_of_sum hd (g := fun _ => false) (this.trans (by simp)) c hc) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, ?_⟩
    rw [Blocks, Batch.Proof.Laid, ← hw]
    refine ⟨y1, fun u he' i hi => ?_⟩
    have old := g2 u he' i hi
    rw [lane_drop] at old ⊢
    by_cases c : u = b.val ∧ t.val ≤ i ∧ i < t.val + len.val
    · obtain ⟨rfl, c⟩ := c
      rw [if_pos (by omega), getD_take (by omega), if_neg (by omega), if_pos (by omega),
        show b.val * points.val + i - l.length = f.val + (i - t.val) by omega, ← hxv _ (by omega)]
      exact Finset.sum_congr rfl fun c' hc' => by
        rw [y2 _ i hi, if_pos (by have := Finset.mem_range.1 hc'; omega), Nat.add_sub_cancel_left]
    · have same : ∀ c' ∈ Finset.range m, ((bit y.val (64 * ((u * m + c') * w.val) + i)).toNat : K) * zeta m ^ c' =
          ((bit s.val (64 * ((u * m + c') * w.val) + i)).toNat : K) * zeta m ^ c' := fun c' hc' => by
        have hc' := Finset.mem_range.1 hc'
        rw [y2 _ i hi, if_neg fun h => c ⟨by
          by_contra ne
          exact plane_ne (w := m) (i := c') (j := u * m + c' - b.val * m) ne hc' (by omega) (by omega), by omega⟩]
      rw [Finset.sum_congr rfl same, old]
      refine if_ctx_congr Iff.rfl (fun hi' => ?_) fun _ => rfl
      rw [getD_take (by omega), getD_take (by omega)]
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
      by_contra ne
      have eb : u = b.val := by
        by_contra ne'
        exact plane_ne (w := points.val) (i := i) (j := u * points.val + i - b.val * points.val) ne' hi' (by omega) (by omega)
      subst eb
      exact c ⟨rfl, by omega⟩
  · rintro it it' s n h
    simp only [bundle.firm.lay_loop0.body, n, bind_tc_ok]
    rw [vec_len_val, d1, ← hv, List.take_length] at h
    exact (spec_ok _).2 ⟨s, rfl, h⟩

/-- The points that carry the lanes l. -/
def folded {R : Type} [CommRing R] (m : ℕ) (z : R) (n : ℕ) (l : List R) (i : ℕ) : R := ∑ b ∈ range m, z ^ b * l.getD (b * n + i) 0

theorem gather_spec {y : K} {l : List K} {n : ℕ} {g : ℕ → K} (e : small.Small) (sum blocks : Slice U64) (a : U8) (he : IsSmall e m)
    (hb : Blocks m n blocks.val l) (hs : Planes m m n sum.val ((List.range n).map g)) (ha : IsE m a y) :
    bundle.firm.gather e sum blocks a ⦃ o b => Planes m m n o.val ((List.range n).map fun i => g i + y * folded m (zeta m) n l i) ∧
      Blocks m n b.val [] ⦄ := by
  have hm := he.2.1
  obtain ⟨h2, h8, -⟩ := he.1.bounds
  obtain ⟨lb, hb⟩ := hb
  have U := @usize_big
  unfold bundle.firm.gather
  refine spec_bind (Usize.div_spec (x := sum.len) (y := e.m) (by omega)) fun w hw => ?_
  have hw : w.val = (n + 63) / 64 := by rw [hw, hm, Slice.len_val, Slice.length, hs.words, Nat.mul_div_cancel_left _ (by omega)]
  have old : ∀ i < 64 * w.val, lane m w.val sum.val i = if i < n then g i else 0 := fun i hi => by
    rw [hw] at hi ⊢
    rw [hs.lane_getD hi]
    split <;> simp [List.getD_eq_getElem?_getD, *]
  have ls := hs.words
  rw [← hw] at lb hb ls
  have big : m * m * w.val ≤ Usize.max := lb ▸ blocks.property
  refine spec_bind (Pₘ := fun o : Slice U64 => o.val.length = m * w.val ∧ ∀ i < 64 * w.val,
    lane m w.val o.val i = if i < n then g i + y * folded m (zeta m) n l i else 0) ?_ fun o ⟨p1, p2⟩ => ?_
  swap
  · refine spec_bind (core.slice.Slice.fill.spec _ _ _ ((spec_ok _).2 rfl)) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨?_,
      laid_zero (hw ▸ z1.trans lb) fun u hu => List.eq_of_mem_replicate (z2 ▸ hu)⟩
    rw [hw] at p1 p2
    refine Planes.of_lanes he.1 p1 (by simp) fun i hi => ?_
    rw [p2 i hi]
    split <;> simp [List.getD_eq_getElem?_getD, *]
  unfold bundle.firm.gather_loop
  refine index_loop _ (fun k (z : Slice U64 × U8) => IsE m z.2 (zeta m ^ k * y) ∧ z.1.val.length = m * w.val ∧ ∀ i < 64 * w.val,
    lane m w.val z.1.val i = if i < n then g i + y * folded k (zeta m) n l i else 0) _ _ _ _ (by simp)
    ⟨by show IsE m a (zeta m ^ 0 * y); rwa [pow_zero, one_mul], ls, by simpa [folded] using old⟩ ?_ ?_
  · rintro b it it' ⟨o, f⟩ hk nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hm] at hk
    have k1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hk
    have k2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
    have k3 : (b.val + 1) * m * w.val ≤ m * m * w.val := Nat.mul_le_mul_right _ k1
    have k4 : (b.val + 1) * m * w.val = b.val * m * w.val + m * w.val := by ring
    have k5 : (b.val + 1) * m = b.val * m + m := by ring
    simp only [bundle.firm.gather_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (x := b) (y := e.m) (by rw [hm]; omega)) fun i2 e2 => ?_
    refine spec_bind (Usize.mul_spec (x := i2) (y := w) (by rw [e2, hm]; omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Usize.mul_spec (x := i4) (y := e.m) (by rw [e4, hm]; omega)) fun i5 e5 => ?_
    refine spec_bind (Usize.mul_spec (x := i5) (y := w) (by rw [e5, e4, hm]; omega)) fun i6 e6 => ?_
    rw [e2, hm] at e3
    rw [e5, e4, hm] at e6
    step as ⟨v, v1, v2⟩
    have v2 : v.val.length = m * w.val := by have : v.val.length = _ := v2; omega
    refine spec_bind (add_scaled_spec e _ v w f he g1 g2 v2) fun o' ⟨p1, p2⟩ => spec_bind (double_spec e f he g1) fun f' p3 => ?_
    rw [← mul_assoc, ← pow_succ'] at p3
    refine (spec_ok _).2 ⟨_, rfl, p3, p1, fun i hi => ?_⟩
    rw [p2 i hi, v1, e3, e6, Bits.lane_slice _ hi, hb b.val hk i hi, g3 i hi]
    split
    · rw [folded, folded, Finset.sum_range_succ]; ring
    · simp
  · rintro it it' ⟨o, f⟩ nx ⟨-, g2, g3⟩
    simp only [bundle.firm.gather_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g2, hm ▸ g3⟩

end Refine.SeedEngineFirm.Proof.Vectors
