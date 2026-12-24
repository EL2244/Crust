import Sylvanite.Spec.Code.SlotLift
import Sylvanite.Gen.Slot
import Sylvanite.Proof.Impl.FpVal
import Sylvanite.Proof.Math.Slot
/-! mul_t and lift of slot.rs. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
open _root_.Sylvanite.Neg

theorem gi_set (l : List I64) {i : ℕ} (x : I64) (hi : i < l.length) (j : ℕ) :
    gi (l.set i x) j = if j = i then x.val else gi l j := by
  unfold gi; rw [get_set' l x hi]; split_ifs <;> rfl

theorem gi_get (l : List I64) {i : ℕ} (hi : i < l.length) : l[i].val = gi l i := by
  unfold gi; rw [getElem!_pos l i hi]

theorem gi_replicate (n i : ℕ) : gi (List.replicate n 0#i64) i = 0 := by
  unfold gi
  by_cases h : i < n
  · rw [getElem!_pos _ _ (by simpa using h)]; simp
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl

theorem shift_add_loop_spec (c : I64) (n : Usize) (s a : Slice I64) (hs : s.val.length = n.val)
    (ha : a.val.length = n.val) (h1 : ∀ j < n.val, |c.val * gi a.val j| < 2 ^ 63)
    (h2 : ∀ j < n.val, |gi s.val j + c.val * gi a.val j| < 2 ^ 63) :
    slot.shift_add_loop c n s a 0#usize ⦃ r => r.val.length = n.val ∧
      ∀ j < n.val, gi r.val j = gi s.val j + c.val * gi a.val j ⦄ := by
  unfold slot.shift_add_loop
  apply loop.spec_decr_nat (fun (p : Slice I64 × Usize) => n.val - p.2.val)
    (fun p => p.1.val.length = n.val ∧ ∀ j < n.val,
      gi p.1.val j = if j < p.2.val then gi s.val j + c.val * gi a.val j else gi s.val j)
  · rintro ⟨x, j⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.shift_add_loop.body
    split
    · have hj : j.val < n.val := by scalar_tac
      step as ⟨u, hu⟩
      have hu' : u.val = gi a.val j.val := by rw [hu, gi_get]
      have b1 := abs_lt.1 (h1 _ hj)
      have b2 := abs_lt.1 (h2 _ hj)
      rw [← hu'] at b1 b2
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      have hw' : w.val = gi s.val j.val := by rw [hw, gi_get, e2 _ hj]; simp
      step as ⟨y, hy⟩
      step as ⟨x1, hx1⟩
      step as ⟨j1, hj1⟩
      subst hx1
      refine ⟨by simpa using e1, fun k hk => ?_, by omega⟩
      rw [Slice.set_val_eq, gi_set _ _ (by omega), e2 k hk, hy, hw', hv, hu']
      split_ifs <;> first | omega | rfl | (subst_vars; rfl)
    · simp only [WP.spec_ok]
      exact ⟨e1, fun k hk => by rw [e2 k hk, if_pos (by scalar_tac)]⟩
  · exact ⟨hs, fun j _ => by simp⟩

theorem shift_add_spec (s : Slice I64) (i : Usize) (c : I64) (a : Slice I64) (n : Usize)
    (hs : i.val + n.val ≤ s.val.length) (ha : n.val ≤ a.val.length)
    (h1 : ∀ j < n.val, |c.val * gi a.val j| < 2 ^ 63)
    (h2 : ∀ j < n.val, |gi s.val (i.val + j) + c.val * gi a.val j| < 2 ^ 63) :
    slot.shift_add s i c a n ⦃ r => r.val.length = s.val.length ∧ ∀ j, gi r.val j =
      if i.val ≤ j ∧ j < i.val + n.val then gi s.val j + c.val * gi a.val (j - i.val) else gi s.val j ⦄ := by
  unfold slot.shift_add
  step as ⟨e, he⟩
  step as ⟨s1, back, hs1, hl1, hb⟩
  step as ⟨a1, ha1, hl2⟩
  have g1 : ∀ j < n.val, gi s1.val j = gi s.val (i.val + j) := fun j hj => by
    unfold gi; rw [hs1]; simp_lists
  have g2 : ∀ j < n.val, gi a1.val j = gi a.val j := fun j hj => by
    unfold gi; rw [ha1]; simp_lists
  have := shift_add_loop_spec c n s1 a1 (by scalar_tac) hl2 (fun j hj => by rw [g2 j hj]; exact h1 j hj)
    (fun j hj => by rw [g1 j hj, g2 j hj]; exact h2 j hj)
  step with this as ⟨s2, hl, h⟩
  rw [hb]
  refine ⟨by simp, fun j => ?_⟩
  split_ifs with c
  · rw [← g2 _ (by omega), show gi s.val j = gi s1.val (j - i.val) by rw [g1 _ (by omega)]; congr 1; omega,
      ← h _ (by omega)]
    unfold gi; simp_lists
  · unfold gi; simp_lists

/-- mul_t is the product in Z[Y]/(Y^d + 1). -/
theorem mul_t_spec {d : ℕ} [NeZero d] (t a : Slice I64) (M : ℤ) (ht : t.val.length = d)
    (ha : a.val.length = d) (hM : ∀ j < d, |gi a.val j| ≤ M) (h1 : 1 ≤ M)
    (hb : l1 (zpoly d t.val) * M < 2 ^ 63) :
    slot.mul_t t a ⦃ r => r.val.length = d ∧ zpoly d r.val = zpoly d t.val * zpoly d a.val ⦄ := by
  unfold slot.mul_t
  rw [zpoly, l1_ofSeq] at hb
  have bd : ∀ i ≤ d, ∀ j < d, |∑ u ∈ range i, ncTerm d (gi t.val) (gi a.val) j u| < 2 ^ 63 := by
    intro i hi j hj
    refine ((abs_sum_le_sum_abs _ _).trans ?_).trans_lt hb
    rw [sum_mul]
    refine (sum_le_sum fun u hu => abs_ncTerm_le hM hj (by have := mem_range.1 hu; omega)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ => by positivity
  have bt : ∀ i < d, |gi t.val i| * M < 2 ^ 63 := fun i hi =>
    (mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => |gi t.val i|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hi)) (by omega)).trans_lt hb
  step as ⟨z, hz, hz'⟩
  unfold slot.mul_t_loop
  have hd : (Slice.len t).val = d := by simp [ht]
  generalize Slice.len t = n at *
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec I64 × Usize) => d - p.2.val)
    (fun p => p.2.val ≤ d ∧ p.1.val.length = d ∧ ∀ j < d,
      gi p.1.val j = ∑ u ∈ range p.2.val, ncTerm d (gi t.val) (gi a.val) j u)
  · rintro ⟨x, i⟩ ⟨e0, e1, e2⟩
    dsimp only at e0 e1 e2 ⊢
    unfold slot.mul_t_loop.body
    split
    · have hi : i.val < d := by scalar_tac
      step as ⟨c, hc⟩
      have hc' : c.val = gi t.val i.val := by rw [hc, gi_get]
      have bc := bt _ hi
      have pb : ∀ j < d, |c.val * gi a.val j| < 2 ^ 63 := fun j hj => by
        rw [abs_mul, hc']; exact (mul_le_mul_of_nonneg_left (hM j hj) (abs_nonneg _)).trans_lt bc
      have nx : ∀ j < d, |gi x.val j + ncTerm d (gi t.val) (gi a.val) j i.val| < 2 ^ 63 := fun j hj => by
        rw [e2 j hj, ← sum_range_succ]; exact bd _ hi j hj
      apply WP.spec_bind (Pₘ := fun s1 : alloc.vec.Vec I64 => s1.val.length = d ∧ ∀ j < d,
        gi s1.val j = gi x.val j + ncTerm d (gi t.val) (gi a.val) j i.val)
      · split
        · simp only [alloc.vec.Vec.deref_mut, Aeneas.Std.lift, bind_tc_ok]
          step as ⟨m, hm⟩
          have ex : x.slice.val = x.val := rfl
          have := shift_add_spec x.slice i c a m (by rw [ex]; omega) (by omega)
            (fun j hj => pb j (by omega)) (fun j hj => by
              have := nx (i.val + j) (by omega)
              rwa [ncTerm, if_pos (by omega), ← hc', Nat.add_sub_cancel_left] at this)
          step with this as ⟨s3, l3, h3⟩
          have bc2 : |c.val| < 2 ^ 63 := by rw [hc']; nlinarith [abs_nonneg (gi t.val i.val)]
          rw [abs_lt] at bc2
          step as ⟨nc, hnc⟩
          step as ⟨a2, ha2, l2⟩
          have g2 : ∀ j < i.val, gi a2.val j = gi a.val (j + d - i.val) := fun j hj => by
            unfold gi; rw [ha2]; simp_lists; congr 2; omega
          rw [ex] at l3 h3
          have := shift_add_spec s3 0#usize nc a2 i (by simp; omega)
            (by simp only [Slice.length] at l2; omega)
            (fun j hj => by rw [hnc, g2 j hj, neg_mul, abs_neg]; exact pb _ (by omega)) (fun j hj => by
              have := nx j (by omega)
              rw [ncTerm, if_neg (by omega), ← hc'] at this
              simp only [UScalar.ofNatCore_val_eq, zero_add]
              rwa [h3, if_neg (by omega), hnc, g2 j hj, neg_mul])
          step with this as ⟨s7, l7, h7⟩
          refine ⟨l7.trans (l3.trans e1), fun j hj => ?_⟩
          change gi s7.val j = _
          rw [h7, h3, ncTerm, ← hc', hnc]
          simp only [zero_add, zero_le, true_and, Nat.sub_zero]
          split_ifs <;> first | omega | rfl | rw [g2 _ (by omega), neg_mul]
        · have : c.val = 0 := by scalar_tac
          simp only [WP.spec_ok]
          exact ⟨e1, fun j _ => by simp [ncTerm, ← hc', this]⟩
      · rintro s1 ⟨l1, g1⟩
        step as ⟨i1, hi1⟩
        exact ⟨by omega, l1, fun j hj => by rw [g1 j hj, e2 j hj, hi1, sum_range_succ], by omega⟩
    · have : i.val = d := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨e1, ?_⟩
      rw [zpoly, zpoly, zpoly, mul_ofSeq]
      exact ofSeq_congr fun j hj => by rw [e2 j hj, this]
  · exact ⟨by simp, by simp [hz, hd], fun j _ => by simp [hz, gi_replicate]⟩

theorem fixed_spec (c : Slice U128) (k : Slice I64) (hk : k.val.length = c.val.length)
    (hb : ∀ j < c.val.length, |gi k.val j| ≤ 2 ^ 16) :
    slot.fixed c k ⦃ r => r.val.length = c.val.length ∧ ∀ j < c.val.length, gi r.val j =
      (gi k.val j - (c.val[j]!.val : ℤ) / 2 ^ 96 / 2 ^ 31) * 2 ^ 32 + (c.val[j]!.val : ℤ) / 2 ^ 96 ⦄ := by
  unfold slot.fixed
  step as ⟨z, hz, hz'⟩
  unfold slot.fixed_loop
  have hd : (Slice.len c).val = c.val.length := by simp
  generalize Slice.len c = n at *
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec I64 × Usize) => n.val - p.2.val)
    (fun p => p.1.val.length = n.val ∧ ∀ j < p.2.val, j < n.val → gi p.1.val j =
      (gi k.val j - (c.val[j]!.val : ℤ) / 2 ^ 96 / 2 ^ 31) * 2 ^ 32 + (c.val[j]!.val : ℤ) / 2 ^ 96)
  · rintro ⟨x, i⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.fixed_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨u, hu⟩
      have hu' : u = c.val[i.val]! := by rw [hu, getElem!_pos]
      step as ⟨v, hv⟩
      have ub : u.val < 2 ^ 128 := u.hBounds
      have hv' : v.val = u.val / 2 ^ 96 := by rw [hv, Nat.shiftRight_eq_div_pow]
      step as ⟨h, hh⟩
      have hh' : h.val = (u.val : ℤ) / 2 ^ 96 := by
        rw [hh, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp <;> omega
      step as ⟨w, hw⟩
      have hw' : w.val = gi k.val i.val := by rw [hw, gi_get]
      have := abs_le.1 (hb _ (hd ▸ hi))
      step as ⟨s, hs⟩
      have hs' : s.val = h.val / 2 ^ 31 := by rw [hs, Int.shiftRight_eq_div_pow]; rfl
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨y, hy⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨j1, hj1⟩
      subst hb
      refine ⟨by simpa using e1, fun j hj hn => ?_, by omega⟩
      rw [alloc.vec.Vec.set_val_eq, gi_set _ _ (by omega)]
      split_ifs with e
      · subst e; rw [← hu']; omega
      · exact e2 j (by omega) hn
    · simp only [WP.spec_ok]
      exact ⟨by omega, fun j hj => e2 j (by scalar_tac) (by omega)⟩
  · exact ⟨by simp [hz], by simp⟩

theorem round32_spec (s : alloc.vec.Vec I64) (hb : ∀ j < s.val.length, |gi s.val j| < 2 ^ 63 - 2 ^ 31) :
    slot.round32 s ⦃ r => r.val.length = s.val.length ∧
      ∀ j < s.val.length, gi r.val j = (gi s.val j + 2 ^ 31) / 2 ^ 32 ⦄ := by
  unfold slot.round32 slot.round32_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec I64 × Usize) => s.val.length - p.2.val)
    (fun p => p.1.val.length = s.val.length ∧ ∀ j < s.val.length, gi p.1.val j =
      if j < p.2.val then (gi s.val j + 2 ^ 31) / 2 ^ 32 else gi s.val j)
  · rintro ⟨x, i⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.round32_loop.body
    dsimp only
    split
    · have hi : i.val < s.val.length := by scalar_tac
      step as ⟨u, hu⟩
      have hu' : u.val = gi s.val i.val := by rw [hu, gi_get, e2 _ hi]; simp
      have := abs_lt.1 (hb _ hi)
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      have hw' : w.val = v.val / 2 ^ 32 := by rw [hw, Int.shiftRight_eq_div_pow]; rfl
      step as ⟨_, back, _, hb⟩
      step as ⟨j1, hj1⟩
      subst hb
      refine ⟨by simpa using e1, fun j hj => ?_, by omega⟩
      rw [alloc.vec.Vec.set_val_eq, gi_set _ _ (by omega), e2 j hj]
      split_ifs <;> first | omega | (subst_vars; omega)
    · simp only [WP.spec_ok]
      exact ⟨e1, fun j hj => by rw [e2 j hj, if_pos (by scalar_tac)]⟩
  · exact ⟨rfl, by simp⟩

theorem coeff_zpoly {d : ℕ} [NeZero d] (l : List I64) (j : Fin d) : coeff (zpoly d l) j = gi l j := by
  simp [zpoly, ofSeq]

theorem deref_val {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- l holds the coset centre of μ. -/
def IsCentre (P : Params) (l : List U128) (μ : P.F) : Prop :=
  l.length = P.d ∧ ∀ j : Fin P.d, (l[j.val]!.val : ℤ) = P.centre μ j

/-- lift is t k + short μ, which is t (k + c - round c) for c = μ t' / p (Params.p_mul_lift). -/
theorem lift_spec' {L : Usize} (P : Params) (s : slot.Slots L) (hl : s.t.val.length = P.d)
    (ht : zpoly P.d s.t.val = P.t) (h1 : l1 P.t ≤ 2 ^ 14) {μ : P.F} (c : Slice U128) (k : Slice I64)
    (hc : IsCentre P c.val μ) (hk : k.val.length = P.d) (hb : ∀ j < P.d, |gi k.val j| ≤ 2 ^ 16) :
    s.lift_with c k ⦃ r => r.val.length = P.d ∧
      zpoly P.d r.val = P.t * zpoly P.d k.val + P.short μ ⦄ := by
  unfold slot.Slots.lift_with
  obtain ⟨cl, hc⟩ := hc
  have := fixed_spec c k (by omega) (by rw [cl]; exact hb)
  step with this as ⟨a, la, ha⟩
  rw [cl] at la ha
  have hM : ∀ j < P.d, |gi a.val j| ≤ 2 ^ 48 + 2 ^ 32 := fun j hj => by
    have := abs_le.1 (hb j hj)
    have ub : c.val[j]!.val < 2 ^ 128 := c.val[j]!.hBounds
    rw [ha j hj, abs_le]; omega
  have l0 := l1_nonneg P.t
  have := mul_t_spec (d := P.d) s.t.deref a.deref (2 ^ 48 + 2 ^ 32) (by rwa [deref_val]) (by rwa [deref_val])
    (by rwa [deref_val]) (by norm_num) (by rw [deref_val, ht]; omega)
  step with this as ⟨m, lm, hm⟩
  rw [deref_val, deref_val] at hm
  have ea : zpoly P.d a.val = ofCoeff (P.fix μ (zpoly P.d k.val)) := by
    apply coeff.injective; funext j
    rw [coeff_zpoly, coeff_ofCoeff, ha j j.2, Params.fix, coeff_zpoly, hc]
  have := round32_spec m (fun j hj => by
    have := abs_coeff_mul_le_l1 P.t (zpoly P.d a.val) (M := 2 ^ 48 + 2 ^ 32)
      (fun k => by rw [coeff_zpoly]; exact hM k k.2) ⟨j, lm ▸ hj⟩
    rw [← ht, ← hm, coeff_zpoly, ht] at this
    exact this.trans_lt (by omega))
  apply WP.spec_mono this
  rintro r ⟨lr, hr⟩
  refine ⟨lr.trans lm, ?_⟩
  apply coeff.injective; funext j
  rw [coeff_zpoly, hr j (by rw [lm]; exact j.2), ← coeff_zpoly m.val j, hm, ht, ea, P.round_fix μ _ (by omega)]

end Sylvanite.Impl
