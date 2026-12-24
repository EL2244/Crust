import Refine.SeedEngine.Proof.Rings.Lanes
import Refine.SeedEngine.Proof.Bundle.Lay
/-! # The blocks of a slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {m n : ℕ}

/-- Writing a run back changes this run alone. -/
theorem get_run (l y : List U64) {a : ℕ} (h : a + y.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a ((l.drop a).setSlice! 0 y))[j]! = if a ≤ j ∧ j < a + y.length then y[j - a]! else l[j]! := by
  have l0 : (l.drop a).length = l.length - a := List.length_drop
  have len : ((l.drop a).setSlice! 0 y).length = l.length - a := by rw [List.length_setSlice!, l0]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero]
  · by_cases c : j < a
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
    · by_cases hlt : j < l.length
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_same _ _ _ _ (by omega)]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
        rw [show a + (j - a) = j by omega]
      · rw [getElem!_neg _ _ (by rw [List.length_setSlice!]; exact hlt), getElem!_neg l _ hlt]

/-- One run, in all planes of its block. -/
theorem lay_run (W : Words64) (blocks x : Slice U64) (mm count points : Usize) (part : Array Usize 4#usize) {b t f len : ℕ}
    (hm : mm.val = m) (h8 : m ≤ 8) (hp : nats part.val = [b, t, f, len]) (hb : b < m) (hl : blocks.val.length = m * m * points.val)
    (hx : x.val.length = m * count.val) (hw : points.val < 2 ^ 40) (he : count.val < 2 ^ 50) (h1 : t + len ≤ points.val)
    (h2 : f + len ≤ count.val) :
    bundle.lay_ring_loop0_loop0 ⟨0#usize, mm⟩ blocks x mm count points part ⦃ r => r.val.length = m * m * points.val ∧ ∀ e, ∀ i < points.val,
      r.val[e * points.val + i]! = if (b * m ≤ e ∧ e < b * m + m) ∧ t ≤ i ∧ i < t + len then
        x.val[(e - b * m) * count.val + (f + (i - t))]! else blocks.val[e * points.val + i]! ⦄ := by
  have M := umax W
  have b1 : (b + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hb
  have b2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
  have b3 : m * m * points.val ≤ 8 * 8 * points.val := Nat.mul_le_mul_right _ b2
  have b4 : m * count.val ≤ 8 * count.val := Nat.mul_le_mul_right _ h8
  rw [Nat.add_mul, one_mul] at b1
  unfold bundle.lay_ring_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * m * points.val ∧ ∀ e, ∀ i < points.val,
      r.val[e * points.val + i]! = if (b * m ≤ e ∧ e < b * m + k) ∧ t ≤ i ∧ i < t + len then
        x.val[(e - b * m) * count.val + (f + (i - t))]! else blocks.val[e * points.val + i]!) _ _ _ _ (by simp)
      ⟨hl, fun e i _ => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro c it it' v hc nx ⟨g1, g2⟩
    rw [hm] at hc
    have c1 : (b * m + c.val + 1) * points.val ≤ m * m * points.val := Nat.mul_le_mul_right _ (by omega)
    have c2 : (c.val + 1) * count.val ≤ m * count.val := Nat.mul_le_mul_right _ hc
    have c3 : (c.val + 1) * count.val = c.val * count.val + count.val := by rw [Nat.add_mul, one_mul]
    rw [Nat.add_mul _ 1, one_mul] at c1
    simp only [bundle.lay_ring_loop0_loop0.body, nx, bind_tc_ok]
    step with part_at part 0#usize hp (by simp) as ⟨i0, e0⟩
    have e0 : i0.val = b := e0
    have : i0.val * mm.val = b * m := by rw [e0, hm]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = b * m + c.val := by omega
    have : i2.val * points.val = (b * m + c.val) * points.val := by rw [e2]
    step as ⟨i3, e3⟩
    have e3 : i3.val = (b * m + c.val) * points.val := by omega
    step with part_at part 1#usize hp (by simp) as ⟨i4, e4⟩
    have e4 : i4.val = t := e4
    step as ⟨i5, e5⟩
    step as ⟨s, back, s1, s2, s3⟩
    have s2 : s.val.length = v.val.length - i5.val := s2
    step with part_at part 3#usize hp (by simp) as ⟨i6, e6⟩
    have e6 : i6.val = len := e6
    have : i6.val ≤ s.length := by show _ ≤ s.val.length; omega
    step as ⟨into, back1, t1, t2, t3⟩
    have t2 : into.val.length = i6.val := t2
    step as ⟨i7, e7⟩
    step with part_at part 2#usize hp (by simp) as ⟨i8, e8⟩
    have e8 : i8.val = f := e8
    step as ⟨i9, e9⟩
    step as ⟨u, u1, u2⟩
    have u2 : u.val.length = x.val.length - i9.val := u2
    step with part_at part 3#usize hp (by simp) as ⟨i10, e10⟩
    have e10 : i10.val = len := e10
    have : i10.val ≤ u.length := by show _ ≤ u.val.length; omega
    step as ⟨w, w1, w2⟩
    have w2 : w.val.length = len := by have : w.val.length = _ := w2; omega
    step as ⟨y, y1⟩
    have hs : (back (back1 y)).val = v.val.setSlice! i5.val ((v.val.drop i5.val).setSlice! 0 w.val) := by rw [s3, t3, s1, y1]
    refine ⟨_, rfl, by rw [hs, List.length_setSlice!, g1], fun e i hi => ?_⟩
    rw [hs, get_run _ _ (by omega), w2]
    split <;> rename_i d
    · have ee : e = b * m + c.val := by
        by_contra ne
        exact plane_ne (w := points.val) (i := i) (j := e * points.val + i - (b * m + c.val) * points.val) ne hi (by omega) (by omega)
      subst ee
      rw [if_pos (by omega), Nat.add_sub_cancel_left, w1, u1]
      simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.drop_zero]
      rw [if_pos (by omega)]
      congr 2; omega
    · rw [g2 e i hi]
      by_cases ee : e = b * m + c.val
      · subst ee; exact if_congr (by omega) rfl rfl
      · exact if_congr (by omega) rfl rfl
  · rintro it it' v nx h
    simp only [bundle.lay_ring_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hm ▸ h⟩

/-- The blocks hold the points l as lanes of a slot: block d holds the lanes from d count on, and zeros past the end of l. -/
def Laid (m n count : ℕ) (blocks : List U64) (l : List (GR m n)) : Prop :=
  blocks.length = m * m * count ∧ ∀ d < m, ∀ i < count, laneG m n count (blocks.drop (d * (m * count))) i = l.getD (d * count + i) 0
theorem nats_drop (l : List U64) (d c count i : ℕ) : (nats (l.drop (d * (m * count))))[c * count + i]! = (l[(d * m + c) * count + i]!).val := by
  rw [Residue.nats_get]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  rw [show d * (m * count) + (c * count + i) = (d * m + c) * count + i by ring]
theorem laid_zero {count : ℕ} {blocks : List U64} (hl : blocks.length = m * m * count) (h : ∀ x ∈ blocks, x = 0#u64) :
    Laid m n count blocks [] := ⟨hl, fun _ _ _ _ => laneG_zero fun x hx => h x (List.mem_of_mem_drop hx)⟩
theorem getD_take' {R : Type} [Zero R] {l v : List R} {d j : ℕ} : (l ++ v.take d).getD j 0 =
    if j < l.length then l.getD j 0 else if j < l.length + d then v.getD (j - l.length) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left ‹_›]
  · rw [List.getElem?_append_right (by omega), List.getElem?_take]
    split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]; rfl
theorem lay_ring_spec (W : Words64) (blocks x : Slice U64) (mm a count points : Usize) {l v : List (GR m n)} (h8 : m ≤ 8) (hm : mm.val = m)
    (hb : Laid m n points.val blocks.val l) (ha : l.length = a.val) (hv : v.length = count.val) (hx : x.val.length = m * count.val)
    (hxv : ∀ i < count.val, laneG m n count.val x.val i = v.getD i 0) (room : a.val + count.val ≤ m * points.val) (hp : points.val < 2 ^ 40) :
    bundle.lay_ring blocks x mm a count points ⦃ r => Laid m n points.val r.val (l ++ v) ⦄ := by
  have M := umax W
  have big : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  unfold bundle.lay_ring
  step with runs_spec a count points (by rcases Nat.eq_zero_or_pos points.val with c | c <;> simp_all) (by omega) as ⟨parts, hr⟩
  obtain ⟨d, d0, d1, hr⟩ := hr
  unfold bundle.lay_ring_loop0
  refine index_loop _ (fun k (r : Slice U64) => Laid m n points.val r.val (l ++ v.take (d k))) _ _ _ _ (by simp) (by simpa [d0] using hb) ?_ ?_
  · rintro k it it' s hk nx ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hr k.val hk
    have pos : 0 < points.val := by omega
    have dm := Nat.div_add_mod' (a.val + d k.val) points.val
    have lt := Nat.mod_lt (a.val + d k.val) pos
    have hb : (a.val + d k.val) / points.val < m := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    generalize (a.val + d k.val) / points.val = b at *
    generalize (a.val + d k.val) % points.val = t at *
    simp only [bundle.lay_ring_loop0.body, nx, bind_tc_ok]
    step as ⟨part, hpart⟩
    step with lay_run W s x mm count points part hm h8 (hpart ▸ r4) hb g1 hx (by omega) (by omega) (by omega) (by omega) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y1, fun e he' i hi => ?_⟩
    by_cases c : e = b ∧ t ≤ i ∧ i < t + (d (k.val + 1) - d k.val)
    · obtain ⟨rfl, c⟩ := c
      rw [getD_take', if_neg (by omega), if_pos (by omega), show e * points.val + i - l.length = d k.val + (i - t) by omega, ← hxv _ (by omega)]
      exact laneG_congr fun c' hc' => by rw [nats_drop, y2 _ i hi, if_pos (by omega), Nat.add_sub_cancel_left, Residue.nats_get]
    · rw [laneG_congr (l' := s.val.drop (e * (m * points.val))) (count' := points.val) (i' := i) fun c' hc' => by
        rw [nats_drop, nats_drop, y2 _ i hi, if_neg fun h => c ⟨by
          by_contra ne
          exact plane_ne (w := m) (i := c') (j := e * m + c' - b * m) ne hc' (by omega) (by omega), by omega⟩], g2 e he' i hi,
        getD_take', getD_take']
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
      by_contra ne
      have eb : e = b := by
        by_contra ne'
        exact plane_ne (w := points.val) (i := i) (j := e * points.val + i - b * points.val) ne' hi (by omega) (by omega)
      subst eb
      exact c ⟨rfl, by omega⟩
  · rintro it it' s nx h
    simp only [bundle.lay_ring_loop0.body, nx, bind_tc_ok]
    rw [vec_len_val, d1, ← hv, List.take_length] at h
    exact (spec_ok _).2 ⟨s, rfl, h⟩

end Refine.SeedEngine.Batch.Words.Rings
