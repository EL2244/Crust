import Refine.SeedEngineFirm.Proof.Vectors.TermLay
import Refine.SeedEngine.Proof.Rings.Lay
import Refine.SeedEngine.Proof.Gr.Scaled
/-! # Blocks of values modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Proof.Gr (pt)
open Refine.SeedEngine.Batch.Words.Rings (get_run getD_take')
variable {m : ℕ} {R : Type} [CommRing R] {z : R}

/-- One run, in all planes of its block. -/
theorem wide_run (W : Words64) (blocks x : Slice U64) (mm count points b t f len : Usize)
    (hm : mm.val = m) (h8 : m ≤ 8) (hb : b.val < m) (hl : blocks.val.length = m * m * points.val)
    (hx : x.val.length = m * count.val) (hw : points.val < 2 ^ 40) (he : count.val < 2 ^ 50) (h1 : t.val + len.val ≤ points.val)
    (h2 : f.val + len.val ≤ count.val) :
    bundle.firm.lay_wide_loop0_loop0 ⟨0#usize, mm⟩ mm blocks x count points b t f len ⦃ r => r.val.length = m * m * points.val ∧
      ∀ e, ∀ i < points.val, r.val[e * points.val + i]! = if (b.val * m ≤ e ∧ e < b.val * m + m) ∧ t.val ≤ i ∧ i < t.val + len.val then
        x.val[(e - b.val * m) * count.val + (f.val + (i - t.val))]! else blocks.val[e * points.val + i]! ⦄ := by
  have M := umax W
  have b1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hb
  have b2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
  have b3 : m * m * points.val ≤ 8 * 8 * points.val := Nat.mul_le_mul_right _ b2
  have b4 : m * count.val ≤ 8 * count.val := Nat.mul_le_mul_right _ h8
  rw [Nat.add_mul, one_mul] at b1
  unfold bundle.firm.lay_wide_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * m * points.val ∧ ∀ e, ∀ i < points.val,
      r.val[e * points.val + i]! = if (b.val * m ≤ e ∧ e < b.val * m + k) ∧ t.val ≤ i ∧ i < t.val + len.val then
        x.val[(e - b.val * m) * count.val + (f.val + (i - t.val))]! else blocks.val[e * points.val + i]!) _ _ _ _ (by simp)
      ⟨hl, fun e i _ => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro c it it' v hc nx ⟨g1, g2⟩
    rw [hm] at hc
    have c1 : (b.val * m + c.val + 1) * points.val ≤ m * m * points.val := Nat.mul_le_mul_right _ (by omega)
    have c2 : (c.val + 1) * count.val ≤ m * count.val := Nat.mul_le_mul_right _ hc
    have c3 : (c.val + 1) * count.val = c.val * count.val + count.val := by rw [Nat.add_mul, one_mul]
    rw [Nat.add_mul _ 1, one_mul] at c1
    simp only [bundle.firm.lay_wide_loop0_loop0.body, nx, bind_tc_ok]
    have : b.val * mm.val = b.val * m := by rw [hm]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = b.val * m + c.val := by omega
    have : i2.val * points.val = (b.val * m + c.val) * points.val := by rw [e2]
    step as ⟨i3, e3⟩
    have e3 : i3.val = (b.val * m + c.val) * points.val := by omega
    step as ⟨i5, e5⟩
    step as ⟨s, back, s1, s2, s3⟩
    have s2 : s.val.length = v.val.length - i5.val := s2
    have : len.val ≤ s.length := by show _ ≤ s.val.length; omega
    step as ⟨into, back1, t1, t2, t3⟩
    have t2 : into.val.length = len.val := t2
    step as ⟨i7, e7⟩
    step as ⟨i9, e9⟩
    step as ⟨u, u1, u2⟩
    have u2 : u.val.length = x.val.length - i9.val := u2
    have : len.val ≤ u.length := by show _ ≤ u.val.length; omega
    step as ⟨w, w1, w2⟩
    have w2 : w.val.length = len.val := by have : w.val.length = _ := w2; omega
    step as ⟨y, y1⟩
    have hs : (back (back1 y)).val = v.val.setSlice! i5.val ((v.val.drop i5.val).setSlice! 0 w.val) := by rw [s3, t3, s1, y1]
    refine ⟨_, rfl, by rw [hs, List.length_setSlice!, g1], fun e i hi => ?_⟩
    rw [hs, get_run _ _ (by omega), w2]
    split <;> rename_i d
    · have ee : e = b.val * m + c.val := by
        by_contra ne
        exact plane_ne (w := points.val) (i := i) (j := e * points.val + i - (b.val * m + c.val) * points.val) ne hi (by omega) (by omega)
      subst ee
      rw [if_pos (by omega), Nat.add_sub_cancel_left, w1, u1]
      simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.drop_zero]
      rw [if_pos (by omega)]
      congr 2; omega
    · rw [g2 e i hi]
      by_cases ee : e = b.val * m + c.val
      · subst ee; exact if_congr (by omega) rfl rfl
      · exact if_congr (by omega) rfl rfl
  · rintro it it' v nx h
    simp only [bundle.firm.lay_wide_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hm ▸ h⟩

/-- The blocks hold the points l as lanes of a slot: block d holds the lanes from d count on, and zeros past the end of l. -/
def Wides (m : ℕ) (z : R) (count : ℕ) (blocks : List U64) (l : List R) : Prop :=
  blocks.length = m * m * count ∧ ∀ d < m, ∀ i < count, pt m count z (blocks.drop (d * (m * count))) i = l.getD (d * count + i) 0
theorem get_drop (l : List U64) (d c count i : ℕ) : (l.drop (d * (m * count)))[c * count + i]! = l[(d * m + c) * count + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  rw [show d * (m * count) + (c * count + i) = (d * m + c) * count + i by ring]
theorem pt_congr {count count' i i' : ℕ} {l l' : List U64} (h : ∀ c < m, l[c * count + i]! = l'[c * count' + i']!) :
    pt m count z l i = pt m count' z l' i' := Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]
theorem pt_zero {count i : ℕ} {l : List U64} (h : ∀ x ∈ l, x = 0#u64) : pt m count z l i = 0 :=
  Finset.sum_eq_zero fun c _ => by
    by_cases k : c * count + i < l.length
    · rw [getElem!_pos l _ k, h _ (List.getElem_mem k)]; simp
    · rw [getElem!_neg l _ k]; simp
theorem wides_zero {count : ℕ} {blocks : List U64} (hl : blocks.length = m * m * count) (h : ∀ x ∈ blocks, x = 0#u64) :
    Wides m z count blocks [] := ⟨hl, fun _ _ _ _ => pt_zero fun x hx => h x (List.mem_of_mem_drop hx)⟩

theorem lay_wide_spec (W : Words64) (e : small.Small) (blocks x : Slice U64) (a count points : Usize) {l : List R} (he : IsSmall e m)
    (hb : Wides m z points.val blocks.val l) (ha : l.length = a.val) (hx : x.val.length = m * count.val)
    (room : a.val + count.val ≤ m * points.val) (hp : points.val < 2 ^ 40) :
    bundle.firm.lay_wide e blocks x (a, count) points ⦃ r =>
      Wides m z points.val r.val (l ++ (List.range count.val).map (pt m count.val z x.val)) ⦄ := by
  have M := umax W
  obtain ⟨hd, hm, -⟩ := he
  have h8 := hd.bounds.2.1
  have big : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  obtain ⟨v, ev⟩ : ∃ v, v = (List.range count.val).map (pt m count.val z x.val) := ⟨_, rfl⟩
  have hv : v.length = count.val := by simp [ev]
  have hxv : ∀ i < count.val, pt m count.val z x.val i = v.getD i 0 := fun i hi => by simp [ev, List.getD_eq_getElem?_getD, hi]
  rw [← ev]
  unfold bundle.firm.lay_wide
  step with runs_spec a count points (by rcases Nat.eq_zero_or_pos points.val with c | c <;> simp_all) (by omega) as ⟨parts, hr⟩
  obtain ⟨d, d0, d1, hr⟩ := hr
  unfold bundle.firm.lay_wide_loop0
  refine index_loop _ (fun k (r : Slice U64) => Wides m z points.val r.val (l ++ v.take (d k))) _ _ _ _ (by simp) (by simpa [d0] using hb) ?_ ?_
  · rintro k it it' s hk nx ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hr k.val hk
    have pos : 0 < points.val := by omega
    have dm := Nat.div_add_mod' (a.val + d k.val) points.val
    have lt := Nat.mod_lt (a.val + d k.val) pos
    have hb : (a.val + d k.val) / points.val < m := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    simp only [bundle.firm.lay_wide_loop0.body, nx, bind_tc_ok]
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
    step with wide_run W s x e.m count points b t f len hm h8 hb g1 hx (by omega) (by omega) (by omega) (by omega) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y1, fun u he' i hi => ?_⟩
    by_cases c : u = b.val ∧ t.val ≤ i ∧ i < t.val + len.val
    · obtain ⟨rfl, c⟩ := c
      rw [getD_take', if_neg (by omega), if_pos (by omega), show b.val * points.val + i - l.length = f.val + (i - t.val) by omega,
        ← hxv _ (by omega)]
      exact pt_congr fun c' hc' => by rw [get_drop, y2 _ i hi, if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [pt_congr (l' := s.val.drop (u * (m * points.val))) (count' := points.val) (i' := i) fun c' hc' => by
        rw [get_drop, get_drop, y2 _ i hi, if_neg fun h => c ⟨by
          by_contra ne
          exact plane_ne (w := m) (i := c') (j := u * m + c' - b.val * m) ne hc' (by omega) (by omega), by omega⟩], g2 u he' i hi,
        getD_take', getD_take']
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
      by_contra ne
      have eb : u = b.val := by
        by_contra ne'
        exact plane_ne (w := points.val) (i := i) (j := u * points.val + i - b.val * points.val) ne' hi (by omega) (by omega)
      subst eb
      exact c ⟨rfl, by omega⟩
  · rintro it it' s nx h
    simp only [bundle.firm.lay_wide_loop0.body, nx, bind_tc_ok]
    rw [vec_len_val, d1, ← hv, List.take_length] at h
    exact (spec_ok _).2 ⟨s, rfl, h⟩

/-- The first k blocks, each times its column. -/
theorem add_blocks_spec (hz : Gr.Root m z) (e : small.Small) (he : IsSmall e m) (sum blocks : alloc.vec.Vec U64)
    (f : Array (Array U64 8#usize) 8#usize) (k n points : Usize) {y : R} {l : List R} (low : n.val ≤ 32 → (2 : R) ^ 32 = 0) (hk : k.val ≤ m)
    (hs : sum.val.length = m * points.val) (hb : Wides m z points.val blocks.val l) (hf : ∀ d < m, Gr.el m z f.val[d]!.val = y * z ^ d) :
    bundle.firm.wide_bundle_loop0_loop0 ⟨0#usize, k⟩ points n e.m e.low sum blocks f ⦃ o => o.val.length = m * points.val ∧
      ∀ i < points.val, pt m points.val z o.val i = pt m points.val z sum.val i + y * folded k.val z points.val l i ⦄ := by
  have hm := he.2.1
  have h8 := he.1.bounds.2.1
  obtain ⟨lb, hb⟩ := hb
  have big : m * m * points.val ≤ Usize.max := lb ▸ blocks.slice.property
  have U := @usize_big
  unfold bundle.firm.wide_bundle_loop0_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => o.val.length = m * points.val ∧ ∀ i < points.val,
    pt m points.val z o.val i = pt m points.val z sum.val i + y * folded j z points.val l i) _ _ _ _ (by simp) ⟨hs, by simp [folded]⟩ ?_ ?_
  · rintro b it it' o hd nx ⟨g1, g2⟩
    have k1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right _ (by omega)
    have k2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
    have k3 : (b.val + 1) * m * points.val ≤ m * m * points.val := Nat.mul_le_mul_right _ k1
    have k4 : (b.val + 1) * m * points.val = b.val * m * points.val + m * points.val := by ring
    have k5 : (b.val + 1) * m = b.val * m + m := by ring
    simp only [bundle.firm.wide_bundle_loop0_loop0.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (x := b) (y := e.m) (by rw [hm]; omega)) fun i2 e2 => ?_
    refine spec_bind (Usize.mul_spec (x := i2) (y := points) (by rw [e2, hm]; omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Usize.mul_spec (x := i4) (y := e.m) (by rw [e4, hm]; omega)) fun i5 e5 => ?_
    refine spec_bind (Usize.mul_spec (x := i5) (y := points) (by rw [e5, e4, hm]; omega)) fun i6 e6 => ?_
    rw [e2, hm] at e3
    rw [e5, e4, hm] at e6
    step as ⟨v, v1, v2⟩
    have v2 : v.val.length = m * points.val := by have : v.val.length = _ := v2; omega
    refine spec_bind (Residue.at_spec f b (by show _ < 8; omega)) ?_
    rintro _ rfl
    refine spec_bind (Gr.add_scaled_spec hz he points.val o.slice v _ n low g1 v2) fun o' ⟨p1, p2⟩ =>
      (spec_ok _).2 ⟨_, rfl, p1, fun i hi => ?_⟩
    refine (p2 i hi).trans ?_
    rw [show pt m points.val z o.slice.val i = _ from g2 i hi, hf _ (by omega), folded, folded, Finset.sum_range_succ, ← hb b.val (by omega) i hi,
      pt_congr (l := v.val) (l' := blocks.val.drop (b.val * (m * points.val))) (count' := points.val) (i' := i) fun c hc => by
        have := Nat.mul_le_mul_right points.val (show c + 1 ≤ m from hc)
        rw [Nat.add_mul] at this
        rw [v1, e3, e6, ← Nat.mul_assoc]
        simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take]
        rw [if_pos (by omega)]]
    ring
  · rintro it it' o nx g
    simp only [bundle.firm.wide_bundle_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.SeedEngineFirm.Proof.Vectors
