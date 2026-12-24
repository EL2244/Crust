import Refine.SeedEngine.Proof.Small.Field
/-! # Vectors of points of E -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
variable {m : ℕ} {x y : K}

/-- The inner loop adds one plane to another. -/
theorem add_planeE_spec (into src : Slice U64) (w : Usize) (h1 : into.val.length = w.val) (h2 : src.val.length = w.val) :
    small.Small.add_scaled_loop0_loop0_loop0 ⟨0#usize, w⟩ into src ⦃ r => r.val.length = w.val ∧
      ∀ t < w.val, r.val[t]! = into.val[t]! ^^^ src.val[t]! ⦄ := by
  unfold small.Small.add_scaled_loop0_loop0_loop0
  refine index_loop _ (fun k r => r.val.length = w.val ∧ (∀ t < k, r.val[t]! = into.val[t]! ^^^ src.val[t]!) ∧
    ∀ t, k ≤ t → r.val[t]! = into.val[t]!) _ _ _ into (by simp) ⟨h1, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p, q⟩
    simp only [small.Small.add_scaled_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have hz' : z = into.val[i.val]! ^^^ src.val[i.val]! := by
      rw [← q i.val le_rfl, getElem!_pos s.val _ (by omega), getElem!_pos src.val _ (by omega), ← hu, ← hv]
      exact UScalar.eq_of_val_eq hz
    refine ⟨_, rfl, by simp [hs, l], fun t ht => ?_, fun t ht => ?_⟩
    · by_cases c : t = i.val
      · subst c; rw [hs, ← hz']; simp_lists
      · rw [← p t (by omega), hs]; simp_lists
    · rw [← q t (by omega), hs]; simp_lists
  · rintro it it' s e ⟨l, p, -⟩
    simp only [small.Small.add_scaled_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, p⟩

theorem castK_xor (a b : Bool) : ((a ^^ b).toNat : K) = a.toNat + b.toNat := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-- Adding plane c of v to plane d of l adds the bit of v times z^d to each point. -/
theorem lane_add_plane {w c d : ℕ} {l l' v : List U64} (hd : d < m)
    (h : ∀ e < m, ∀ t < w, l'[e * w + t]! = if e = d then l[e * w + t]! ^^^ v[c * w + t]! else l[e * w + t]!) {i : ℕ} (hi : i < 64 * w) :
    lane m w l' i = lane m w l i + zeta m ^ d * ((bit v (64 * (c * w) + i)).toNat : K) := by
  have hb : ∀ (l : List U64) e, bit l (64 * (e * w) + i) = (l[e * w + i / 64]!).val.testBit (i % 64) := fun l e => by
    rw [bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
  have : ∀ e ∈ Finset.range m, ((bit l' (64 * (e * w) + i)).toNat : K) * zeta m ^ e = ((bit l (64 * (e * w) + i)).toNat : K) * zeta m ^ e +
      if e = d then zeta m ^ d * ((bit v (64 * (c * w) + i)).toNat : K) else 0 := fun e he => by
    rw [hb, hb, hb, h e (by simpa using he) _ (by omega)]
    split
    · rename_i c; subst c
      rw [UScalar.val_xor, Nat.testBit_xor, castK_xor]; ring
    · simp
  rw [lane, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by simpa using hd)]
  rfl

/-- Writing the sum of two planes back changes plane d alone. -/
theorem getElem!_set_plane {w c d : ℕ} {l v r : List U64} (hl : d * w + w ≤ l.length) (hv : c * w + w ≤ v.length) (hr : r.length = w)
    (h : ∀ t < w, r[t]! = (l.slice (d * w) (d * w + w))[t]! ^^^ (v.slice (c * w) (c * w + w))[t]!) (e t : ℕ) (ht : t < w) :
    (l.setSlice! (d * w) r)[e * w + t]! = if e = d then l[e * w + t]! ^^^ v[c * w + t]! else l[e * w + t]! := by
  split
  · subst e
    have := h t ht
    rw [List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega)] at this
    rw [← this, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · rcases Nat.lt_or_gt_of_ne ‹_› with c | c
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]

/-- The middle loop adds the bits of plane c of v times the column. -/
theorem add_columnE_spec (out v : Slice U64) (n w c : Usize) (col : U8) (hn : n.val = m) (hm : m ≤ 8) (hc : c.val < m) (hy : IsE m col y)
    (ho : out.val.length = m * w.val) (hv : v.val.length = m * w.val) :
    small.Small.add_scaled_loop0_loop0 ⟨0#usize, n⟩ out v w col c ⦃ r => r.val.length = m * w.val ∧
      ∀ i < 64 * w.val, lane m w.val r.val i = lane m w.val out.val i + y * ((bit v.val (64 * (c.val * w.val) + i)).toNat : K) ⦄ := by
  unfold small.Small.add_scaled_loop0_loop0
  have big : m * w.val ≤ Usize.max := ho ▸ out.property
  have hcw : (c.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ hc
  refine index_loop _ (fun k r => r.val.length = m * w.val ∧ ∀ i < 64 * w.val, lane m w.val r.val i = lane m w.val out.val i +
    (∑ d ∈ Finset.range k, ((col.val.testBit d).toNat : K) * zeta m ^ d) * ((bit v.val (64 * (c.val * w.val) + i)).toNat : K))
    _ _ _ out (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro d it it' s hd e ⟨l, p⟩
    have hdw : (d.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ (hn ▸ hd)
    rw [Nat.add_mul, one_mul] at hcw hdw
    simp only [small.Small.add_scaled_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    have hbit : b = 1#u8 ↔ col.val.testBit d.val = true := by
      rw [UScalar.eq_equiv, hb, UScalar.val_and, hu, Nat.testBit, Nat.and_comm]; simp
    split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have : i3.val * w.val = d.val * w.val + w.val := by rw [h3, Nat.add_mul, one_mul]
      step as ⟨i4, h4⟩
      step as ⟨into, back, g1, g2, g3⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      have : i6.val * w.val = c.val * w.val + w.val := by rw [h6, Nat.add_mul, one_mul]
      step as ⟨i7, h7⟩
      step as ⟨src, g4, g5⟩
      have : into.val.length = w.val := by have : into.val.length = _ := g2; omega
      have : src.val.length = w.val := by have : src.val.length = _ := g5; omega
      step with add_planeE_spec as ⟨r, g6, g7⟩
      rw [g1, g4, h2, h5, show i4.val = d.val * w.val + w.val by omega, show i7.val = c.val * w.val + w.val by omega] at g7
      have hs : (back r).val = s.val.setSlice! (d.val * w.val) r.val := by rw [g3, h2]; simp
      refine ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun i hi => ?_⟩
      rw [hs, lane_add_plane (hn ▸ hd) (fun e _ t ht => getElem!_set_plane (l ▸ hdw) (hv ▸ hcw) g6 g7 e t ht) hi, p i hi, Finset.sum_range_succ,
        hbit.1 ‹_›]
      simp only [Bool.toNat_true, Nat.cast_one]; ring
    · refine spec_ok _ |>.2 ⟨_, rfl, l, fun i hi => ?_⟩
      have : col.val.testBit d.val = false := by simpa using mt hbit.2 ‹_›
      rw [p i hi, Finset.sum_range_succ, this]; simp
  · rintro it it' s e ⟨l, p⟩
    simp only [small.Small.add_scaled_loop0_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, l, fun i hi => ?_⟩
    rw [p i hi, hn, ← digits_eq _ hy.1, ← hy.2]; rfl

@[step] theorem add_scaled_spec (e : small.Small) (out v : Slice U64) (w : Usize) (a : U8) (h : IsSmall e m) (ha : IsE m a x)
    (ho : out.val.length = m * w.val) (hv : v.val.length = m * w.val) :
    small.Small.add_scaled e out v w a ⦃ r => r.val.length = m * w.val ∧
      ∀ i < 64 * w.val, lane m w.val r.val i = lane m w.val out.val i + x * lane m w.val v.val i ⦄ := by
  unfold small.Small.add_scaled small.Small.add_scaled_loop0
  have hm : m ≤ 8 := by rcases h.1 with c | c | c <;> omega
  refine index_loop _ (fun k (s : Slice U64 × U8) => IsE m s.2 (zeta m ^ k * x) ∧ s.1.val.length = m * w.val ∧
    ∀ i < 64 * w.val, lane m w.val s.1.val i = lane m w.val out.val i +
      x * ∑ c ∈ Finset.range k, ((bit v.val (64 * (c * w.val) + i)).toNat : K) * zeta m ^ c)
    _ _ _ (out, a) (by simp) ⟨by show IsE m a (zeta m ^ 0 * x); rwa [pow_zero, one_mul], ho, by simp⟩ ?_ ?_
  · rintro c it it' ⟨s, col⟩ hc n ⟨hy, l, p⟩
    simp only [small.Small.add_scaled_loop0.body, n, bind_tc_ok]
    refine spec_bind (add_columnE_spec s v e.m w c col h.2.1 hm (h.2.1 ▸ hc) hy l hv) fun r ⟨g1, g2⟩ => ?_
    refine spec_bind (double_spec e col h hy) fun col' g3 => ?_
    rw [← mul_assoc, ← pow_succ'] at g3
    refine spec_ok _ |>.2 ⟨(r, col'), rfl, g3, g1, fun i hi => ?_⟩
    rw [show lane m w.val (r, col').1.val i = _ from g2 i hi, show lane m w.val s.val i = _ from p i hi, Finset.sum_range_succ]; ring
  · rintro it it' ⟨s, col⟩ n ⟨-, l, p⟩
    simp only [small.Small.add_scaled_loop0.body, n, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, l, fun i hi => ?_⟩
    rw [p i hi, h.2.1]; rfl

end Refine.SeedEngine.Proof
