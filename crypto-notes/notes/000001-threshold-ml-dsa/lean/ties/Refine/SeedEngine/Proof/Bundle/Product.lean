import Refine.SeedEngine.Proof.Bundle.Planes
/-! # Products of planes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Product
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
variable {m : ℕ}

/-- The point in bit β of word t of m planes. -/
def pointAt (m w : ℕ) (l : List U64) (n t β : ℕ) : K := ∑ c ∈ Finset.range n, bitAt l[c * w + t]! β * zeta m ^ c

theorem row_spec (x y : Slice U64) (mm w f len a : Usize) (p : Table) (hm : mm.val = m) (h8 : m ≤ 8) (ha : a.val < m)
    (hx : x.val.length = m * w.val) (hy : y.val.length = m * w.val) (hl : len.val ≤ 16) (hf : f.val + len.val ≤ w.val) :
    bundle.add_product_loop0_loop0_loop0 ⟨0#usize, mm⟩ x y w f p len a ⦃ r => ∀ t < len.val, ∀ β, tableAt m r (2 * m - 1) t β =
      tableAt m p (2 * m - 1) t β + bitAt x.val[a.val * w.val + (f.val + t)]! β * zeta m ^ a.val * pointAt m w.val y.val m (f.val + t) β ⦄ := by
  unfold bundle.add_product_loop0_loop0_loop0
  have big : m * w.val ≤ Usize.max := hx ▸ x.property
  have haw : (a.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at haw
  have := @usize_big
  refine index_loop _ (fun k r => ∀ t < len.val, ∀ β, tableAt m r (2 * m - 1) t β =
      tableAt m p (2 * m - 1) t β + bitAt x.val[a.val * w.val + (f.val + t)]! β * zeta m ^ a.val * pointAt m w.val y.val k (f.val + t) β)
    _ _ _ p (by simp) (by simp [pointAt]) ?_ ?_
  · rintro b it it' s hb nx hI
    have hbw : (b.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ (hm ▸ hb)
    rw [Nat.add_mul, one_mul] at hbw
    simp only [bundle.add_product_loop0_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨u, back, g1, g2⟩
    step as ⟨v, back1, k1, k2, k3⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨s1, a1, b1⟩
    have l1 : s1.val.length = x.val.length - i2.val := b1
    have : len.val ≤ s1.length := by show _ ≤ s1.val.length; omega
    step as ⟨s2, a2, b2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s3, a3, b3⟩
    have l3 : s3.val.length = y.val.length - i4.val := b3
    have : len.val ≤ s3.length := by show _ ≤ s3.val.length; omega
    step as ⟨s4, a4, b4⟩
    have lv : v.val.length = len.val := k2
    have l2 : s2.val.length = len.val := b2
    have l4 : s4.val.length = len.val := b4
    have lu : u.val.length = 16 := by simp
    refine spec_bind (and_into_spec v s2 s4 (by omega) (by omega)) fun s5 ⟨l5, h5⟩ => (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
    rw [g2, tableAt_set s i _ (d := bitAt x.val[a.val * w.val + (f.val + t)]! β * bitAt y.val[b.val * w.val + (f.val + t)]! β)
      (by omega) (by omega), hI t ht, pointAt, pointAt, Finset.sum_range_succ, ei, pow_add]
    · ring
    · rw [k3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, h5 t (by omega), bitAt_xor, bitAt_and, k1, a2, a4,
        List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), a1, a3,
        List.getElem!_drop, List.getElem!_drop, g1, getElem!_pos s.val i.val, Nat.zero_add, e2, e1, e4, e3, Nat.add_assoc, Nat.add_assoc]
  · rintro it it' s nx hI
    simp only [bundle.add_product_loop0_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hI⟩
theorem rows_spec (x y : Slice U64) (mm w f len : Usize) (p : Table) (hm : mm.val = m) (h8 : m ≤ 8)
    (hx : x.val.length = m * w.val) (hy : y.val.length = m * w.val) (hl : len.val ≤ 16) (hf : f.val + len.val ≤ w.val) :
    bundle.add_product_loop0_loop0 ⟨0#usize, mm⟩ mm x y w f p len ⦃ r => ∀ t < len.val, ∀ β, tableAt m r (2 * m - 1) t β =
      tableAt m p (2 * m - 1) t β + pointAt m w.val x.val m (f.val + t) β * pointAt m w.val y.val m (f.val + t) β ⦄ := by
  unfold bundle.add_product_loop0_loop0
  refine index_loop _ (fun k r => ∀ t < len.val, ∀ β, tableAt m r (2 * m - 1) t β =
      tableAt m p (2 * m - 1) t β + pointAt m w.val x.val k (f.val + t) β * pointAt m w.val y.val m (f.val + t) β)
    _ _ _ p (by simp) (by simp [pointAt]) ?_ ?_
  · rintro a it it' s ha nx hI
    simp only [bundle.add_product_loop0_loop0.body, nx, bind_tc_ok]
    refine spec_bind (row_spec x y mm w f len a s hm h8 (hm ▸ ha) hx hy hl hf) fun r hr => (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
    rw [hr t ht, hI t ht, pointAt.eq_1 m w.val x.val (a.val + 1), Finset.sum_range_succ, pointAt.eq_1 m w.val x.val a.val]
    ring
  · rintro it it' s nx hI
    simp only [bundle.add_product_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ hI⟩

/-- The last loop adds the first m planes of the table to a run of words of each plane. -/
theorem pour_spec (out : Slice U64) (mm w f len : Usize) (p : Table) (hm : mm.val = m) (h8 : m ≤ 8)
    (ho : out.val.length = m * w.val) (hl : len.val ≤ 16) (hf : f.val + len.val ≤ w.val) :
    bundle.add_product_loop0_loop1 ⟨0#usize, mm⟩ out w f p len ⦃ r => r.val.length = m * w.val ∧ ∀ c < m, ∀ t < w.val,
      r.val[c * w.val + t]! = if f.val ≤ t ∧ t < f.val + len.val then out.val[c * w.val + t]! ^^^ (p.val[c]!).val[t - f.val]!
        else out.val[c * w.val + t]! ⦄ := by
  unfold bundle.add_product_loop0_loop1
  have big : m * w.val ≤ Usize.max := ho ▸ out.property
  refine index_loop _ (fun k r => r.val.length = m * w.val ∧ ∀ c < m, ∀ t < w.val,
      r.val[c * w.val + t]! = if c < k ∧ f.val ≤ t ∧ t < f.val + len.val then out.val[c * w.val + t]! ^^^ (p.val[c]!).val[t - f.val]!
        else out.val[c * w.val + t]!) _ _ _ out (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro d it it' s hd nx ⟨l, hI⟩
    have hdw : (d.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ (hm ▸ hd)
    rw [Nat.add_mul, one_mul] at hdw
    simp only [bundle.add_product_loop0_loop1.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨u, back, g1, g2, g3⟩
    have lu : u.val.length = s.val.length - i1.val := g2
    have : len.val ≤ u.length := by show _ ≤ u.val.length; omega
    step as ⟨v, back1, k1, k2, k3⟩
    step as ⟨a, ha⟩
    step as ⟨s2, a2, b2⟩
    have lv : v.val.length = len.val := k2
    have l2 : s2.val.length = len.val := b2
    have la : a.val.length = 16 := by simp
    refine spec_bind (xor_into_spec v s2 (by omega)) fun s3 ⟨l3, h3⟩ => (spec_ok _).2 ⟨_, rfl, by rw [g3]; simpa using l, fun c hc t ht => ?_⟩
    have lb : (back1 s3).val.length = u.val.length := by rw [k3]; simp
    have hcw := place_lt hc ht
    have old := hI c hc t ht
    rw [g3]
    by_cases c1 : c * w.val + t < i1.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, old]
      refine if_congr ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩ rfl rfl
      by_contra c2
      have : c = d.val := by omega
      subst this; omega
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), k3]
      have cd : d.val ≤ c := by
        by_contra c2
        have := place_lt (m := d.val) (c := c) (by omega) ht
        omega
      rw [if_neg (by omega)] at old
      by_cases c2 : c * w.val + t - i1.val < len.val
      · have : c = d.val := by
          by_contra c3
          have := Nat.mul_le_mul_right w.val (show d.val + 1 ≤ c by omega)
          rw [Nat.add_mul, one_mul] at this
          omega
        subst this
        rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, h3 _ (by omega), if_pos (by omega), k1, a2,
          List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by simp; omega), g1, List.getElem!_drop, ← old, to_slice_val,
          ha, getElem!_pos p.val d.val (by simp; omega)]
        congr 2 <;> omega
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), g1, List.getElem!_drop, show i1.val + (c * w.val + t - i1.val) = c * w.val + t by omega,
          old, if_neg]
        rintro ⟨h1, h2, h3⟩
        have : c = d.val := by omega
        subst this; omega
  · rintro it it' s nx ⟨l, hI⟩
    simp only [bundle.add_product_loop0_loop1.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun c hc t ht => ?_⟩
    rw [hI c hc t ht]
    exact if_congr ⟨fun h => h.2, fun h => ⟨hm ▸ hc, h⟩⟩ rfl rfl

theorem tableAt_zero (n t β : ℕ) : tableAt m (Array.repeat 15#usize (Array.repeat 16#usize 0#u64)) n t β = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have : (((Array.repeat 15#usize (Array.repeat 16#usize 0#u64) : Table).val[c]!).val[t]!).val = 0 := by
    rw [Array.repeat_val]
    by_cases h : c < (15#usize : Usize).val
    · rw [getElem!_pos _ c (by simpa using h), List.getElem_replicate, Array.repeat_val]
      exact Residue.replicate_zero rfl _ _
    · rw [getElem!_neg _ c (by simpa using h)]
      exact Residue.replicate_zero (z := (default : U64)) rfl 16 t
  rw [bitAt, this]; simp
theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial

theorem add_product_spec {w : ℕ} (e : small.Small) (out x y : Slice U64) (h : IsSmall e m) (ho : out.val.length = m * w)
    (hx : x.val.length = m * w) (hy : y.val.length = m * w) :
    bundle.add_product e out x y ⦃ r => r.val.length = m * w ∧
      ∀ i < 64 * w, lane m w r.val i = lane m w out.val i + lane m w x.val i * lane m w y.val i ⦄ := by
  unfold bundle.add_product
  have hm := h.2.1
  obtain ⟨h2, h8, -⟩ := h.1.bounds
  have run : bundle.RUN.val = 16 := by simp [bundle.RUN]
  step as ⟨ww, hw⟩
  have hw' : ww.val = w := by
    rw [hw, hm, show (Slice.len out).val = m * w by simpa using ho, Nat.mul_div_cancel_left _ (by omega)]
  subst hw'
  clear hw
  apply WP.spec_bind (Pₘ := fun (r : Slice U64 × Table) => r.1.val.length = m * ww.val ∧
      ∀ i < 64 * ww.val, lane m ww.val r.1.val i = lane m ww.val out.val i + lane m ww.val x.val i * lane m ww.val y.val i)
  · unfold bundle.add_product_loop0
    refine loop.spec_decr_nat (fun s => ww.val - s.2.1.val) (fun s => s.2.1.val ≤ ww.val ∧ s.1.val.length = m * ww.val ∧
      ∀ i < 64 * ww.val, lane m ww.val s.1.val i = lane m ww.val out.val i +
        if i / 64 < s.2.1.val then lane m ww.val x.val i * lane m ww.val y.val i else 0) _ _ _ ?_ ⟨by simp, ho, by simp⟩
    rintro ⟨o, f, p⟩ ⟨hf, lo, hI⟩
    dsimp only at hf lo hI
    simp only [bundle.add_product_loop0.body]
    split
    · rename_i c
      have c : f.val < ww.val := by scalar_tac
      step as ⟨i1, e1⟩
      apply WP.spec_bind (Pₘ := fun (k : Usize) => k.val = min (ww.val - f.val) 16)
      · split
        · step as ⟨k, hk⟩
          scalar_tac
        · rw [WP.spec_ok]; scalar_tac
      intro len hlen
      refine spec_bind (rows_spec x y e.m ww f len _ hm h8 hx hy (by omega) (by omega)) fun p2 q2 => ?_
      refine spec_bind (lower_spec e p2 h) fun p3 q3 => ?_
      refine spec_bind (pour_spec o e.m ww f len p3 hm h8 lo (by omega) (by omega)) fun o1 ⟨l1, q1⟩ => ?_
      step as ⟨f1, ef⟩
      refine ⟨by omega, l1, fun i hi => ?_, by omega⟩
      have old := hI i hi
      by_cases c1 : f.val ≤ i / 64 ∧ i / 64 < f.val + len.val
      · rw [if_neg (by omega), add_zero] at old
        have := q2 (i / 64 - f.val) (by omega) (i % 64)
        rw [← q3 _ (by omega), tableAt_zero, zero_add, show f.val + (i / 64 - f.val) = i / 64 by omega] at this
        rw [if_pos (by omega), ← old, lane_words x.val, lane_words y.val, ← pointAt, ← pointAt, ← this, lane_words, lane_words, tableAt,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [q1 c (Finset.mem_range.1 hc) _ (by omega), if_pos c1, bitAt_xor, add_mul]
      · rw [if_congr (show i / 64 < f1.val ↔ i / 64 < f.val by omega) rfl rfl, ← old, lane_words, lane_words]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [q1 c (Finset.mem_range.1 hc) _ (by omega), if_neg c1]
    · rename_i c
      have c : ww.val ≤ f.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨lo, fun i hi => by rw [hI i hi, if_pos (by omega)]⟩
  · rintro ⟨o, p⟩ hr
    exact spec_bind (Pₘ := fun _ => True) (spec_bind (wipe_each _ (fun _ => spec_bind (wipe_each _ (fun _ => (spec_ok _).2 trivial) _)
      fun _ _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 hr

end Refine.SeedEngine.Batch.Proof.Product
