import Refine.RimeEarned.Proof.Groups.Class.Solve
/-! # The loops of solve -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {x : groups.class.Class}
theorem bits_val : groups.class.BITS.val = 24 := by unfold groups.class.BITS; rfl
theorem shl24 (u : I64) (h : 0 ≤ u.val ∧ u.val ≤ 2 ^ 14) : (u <<< groups.class.BITS : Result I64) ⦃ r => r.val = 2 ^ 24 * u.val ⦄ := by
  have := bits_val
  step as ⟨r, hr⟩
  rw [hr, this, Int.shiftLeft_eq, mul_comm (2 ^ 24 : ℤ), show I64.size = 2 ^ 64 by simp [I64.size, I64.numBits]]
  exact Signed.b64 (z := u.val * 2 ^ 24) (by rw [abs_lt]; omega)
theorem start_spec (h : Pre x ρ) {n} (s : Solved ρ n) (w : Table) (hw : ∀ z < 9, ∀ j < 3, j ≠ 0 → entry w z j = many ρ n (z + 1) (j + 1))
    (a e : Usize) (ha : 1 ≤ a.val ∧ a.val ≤ m ρ) (he : e.val = m ρ + 1) (u : I64) (hu : u.val = (ρ.den * bar ρ : ℕ))
    (v : alloc.vec.Vec I64) (hv : v.length = m ρ + 1) : groups.class.Class.solve_loop0 ⟨a, e⟩ x.row x.alpha x.weights u w v
      ⦃ r => r.length = m ρ + 1 ∧ ∀ t, a.val ≤ t → t ≤ m ρ → (r.val[t]!).val = left ρ n 0 t ⦄ := by
  have := h.three.ranges
  have hv : v.val.length = m ρ + 1 := hv
  have su := s.unit
  unfold groups.class.Class.solve_loop0
  refine spec_mono (fill_list (·.val) _ (fun t (y : I64) => y.val = left ρ n 0 t) _ _ v (by omega) (by omega) ?_ ?_)
    fun r hr => ⟨hr.1.trans hv, fun t h1 h2 => hr.2.1 t h1 (by omega)⟩
  · intro t it it' r h0 ht en hl _ _
    simp only [groups.class.Class.solve_loop0.body, en, bind_tc_ok, lift]
    refine spec_bind (shl24 u (by omega)) fun i hi => ?_
    have e1 := to_i64 t (by omega)
    have q : i.val.tdiv (UScalar.hcast .I64 t).val = (2 ^ 24 * ρ.den * bar ρ / t.val : ℕ) := by
      rw [hi, hu, e1, Int.tdiv_eq_ediv_of_nonneg (by positivity), mul_assoc]; push_cast; rfl
    have q' : 2 ^ 24 * ρ.den * bar ρ / t.val ≤ 2 ^ 24 * (ρ.den * bar ρ) := by rw [mul_assoc]; exact Nat.div_le_self _ _
    step as ⟨i2, h2⟩
    rw [q] at h2
    refine spec_bind (covered_spec h s w hw t (by omega)) fun c ⟨c1, c2⟩ => ?_
    rw [abs_le] at c2
    step as ⟨y, hy⟩
    refine spec_bind (vec_mut r t (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => (spec_ok _).2 ⟨_, y, ?_, hb y, rfl⟩
    rw [hy, h2, c1]; rfl
  · intro it it' r en
    unfold groups.class.Class.solve_loop0.body
    simp [en]
theorem turns_spec (h : Pre x ρ) {n} (hn : n = ρ.T ∨ n = ρ.N) (s : Solved ρ n) (w : Table)
    (hw : ∀ z < 9, ∀ j < 3, entry w z j = if j = 0 then 0 else many ρ n (z + 1) (j + 1))
    (a e mm : Usize) (ha : a.val = n - ρ.T + 1) (he : e.val = ρ.N - n + 2) (hm : mm.val = m ρ)
    (v : alloc.vec.Vec I64) (hv : v.length = m ρ + 1 ∧ ∀ t, a.val ≤ t → t ≤ m ρ → (v.val[t]!).val = left ρ n 0 t) :
    groups.class.Class.solve_loop1 ⟨1#usize, e⟩ x.row x.alpha x.weights mm w a v 0#i64
      ⦃ w' v' off => (∀ z < 9, ∀ j < 3, entry w' z j = W ρ n (z + 1) (j + 1)) ∧ v'.length = m ρ + 1 ∧
        (∀ t, a.val ≤ t → t ≤ m ρ → v'.val[t]! = 0#i64) ∧ off = 0#i64 ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.solve_loop1
  refine index_loop _ (fun k (y : Table × alloc.vec.Vec I64 × I64) => 1 ≤ k ∧
    (∀ z < 9, ∀ j < 3, entry y.1 z j = if j = 0 then (if z + 1 < k then W ρ n (z + 1) 1 else 0) else many ρ n (z + 1) (j + 1)) ∧
    y.2.1.val.length = m ρ + 1 ∧ (∀ t, a.val ≤ t → t ≤ m ρ → (y.2.1.val[t]!).val = left ρ n (k - 1) t) ∧ y.2.2 = 0#i64) _ _ _ _
    (by simp; omega) ⟨by simp, fun z hz j hj => by simpa using hw z hz j hj, hv.1, hv.2, rfl⟩ ?_ ?_
  · rintro z it it' ⟨w1, v1, off⟩ hz en ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    obtain ⟨x1, x2, x3⟩ := s.exact z.val (by omega) h1 (by omega)
    have kr := kappa_range h.three z.val
    have : z.val ≤ mm.val := by omega
    simp only [groups.class.Class.solve_loop1.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (vec_index v1 i1 (by omega)) fun y hy => spec_bind (h.kappa z) fun k ek => ?_
    have ey : y.val = left ρ n (z.val - 1) (m ρ - z.val + 1) := by rw [hy, h4 _ (by omega) (by omega), hi1, hi, hm]
    have by' := abs_le.1 (s.left (z.val - 1) (by omega) (m ρ - z.val + 1) (by omega) (by omega) (by omega) (by omega))
    step as ⟨i4, hi4⟩
    step as ⟨a2, back, ha2, hback⟩
    step as ⟨u, hu⟩
    rw [ey, ek, x1] at hu
    step as ⟨a3, ha3⟩
    step as ⟨i6, hi6⟩
    have ew (p q : ℕ) : entry (back a3) p q = if p = z.val - 1 ∧ q = 0 then u.val else entry w1 p q := by
      rw [hback, ha3, ha2, ← getElem!_pos w1.val, entry_set w1 i4 0#usize (by omega) (by simp), hi4]; rfl
    generalize back a3 = w2 at ew ⊢
    refine entry_read w2 i6 0#usize (by omega) (by simp) _ fun u' hu' => ?_
    rw [ew, if_pos ⟨hi6, rfl⟩, hu] at hu'
    refine spec_bind (lower_spec h _ h3 a z (by omega) h1 u' (hu' ▸ x2) fun t t1 t2 => by
      rw [show (_ : Slice I64).val = v1.val from rfl, h4 t t1 t2]
      exact s.left _ (by omega) t (by omega) (by omega) t2 (by omega)) fun v2 ⟨l1, l2⟩ => spec_bind h.small fun g hg => ?_
    have A : ∀ p < 9, ∀ j < 3, entry w2 p j =
        if j = 0 then (if p + 1 < z.val + 1 then W ρ n (p + 1) 1 else 0) else many ρ n (p + 1) (j + 1) := fun p hp j hj => by
      rw [ew, h2 p hp j hj]
      by_cases c : j = 0
      · by_cases d : p = z.val - 1
        · rw [if_pos ⟨d, c⟩, if_pos c, if_pos (by omega), hu, d, Nat.sub_add_cancel h1]
        · rw [if_neg fun q => d q.1, if_pos c, if_pos c]
          exact if_congr (by omega) rfl rfl
      · rw [if_neg fun q => c q.2, if_neg c, if_neg c]
    have B : ∀ t, a.val ≤ t → t ≤ m ρ → (v2.val[t]!).val = left ρ n (z.val + 1 - 1) t := fun t t1 t2 => by
      rw [l2 t t1 t2, show (_ : Slice I64).val = v1.val from rfl, h4 t t1 t2, hu', Nat.add_sub_cancel]
      conv_rhs => rw [show z.val = z.val - 1 + 1 by omega, left]
      rw [Nat.sub_add_cancel h1, W, if_neg (by simp), if_pos (by omega), show m ρ - (z.val - 1) = m ρ - z.val + 1 by omega]
    split_ifs with c
    · have c : 3 < z.val := hg ▸ c
      step as ⟨i9, hi9⟩
      refine entry_read w2 i9 0#usize (by omega) (by simp) _ fun u2 hu2 => ?_
      rw [ew, if_pos ⟨hi9, rfl⟩, hu] at hu2
      refine spec_bind (shl24 1#i64 (by simp)) fun i11 h11 => ?_
      step as ⟨i12, h12⟩
      refine ⟨_, rfl, by omega, A, l1, B, ?_⟩
      show off ||| (u2 &&& i12) = 0#i64
      rw [h5, low_zero u2 i12 (by rw [h12, h11]; rfl) (hu2 ▸ x3 c)]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, by omega, A, l1, B, h5⟩
  · rintro it it' ⟨w1, v1, off⟩ en ⟨-, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    simp only [groups.class.Class.solve_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun z hz j hj => ?_, h3, fun t t1 t2 => IScalar.eq_of_val_eq ?_, h5⟩
    · rw [h2 z hz j hj, he]
      by_cases c : j = 0
      · rw [if_pos c, c]
        split_ifs with d
        · rfl
        · rw [W, if_neg (by simp), if_neg (by omega)]
      · rw [if_neg c, W, if_pos (by omega)]
    · rw [h4 t t1 t2, he]
      exact s.zero t (by omega) (by omega) t2
theorem rest_spec (a e : Usize) (hae : a.val ≤ e.val) (v : alloc.vec.Vec I64) (hv : e.val ≤ v.length)
    (h : ∀ t, a.val ≤ t → t < e.val → v.val[t]! = 0#i64) : groups.class.Class.solve_loop2 ⟨a, e⟩ v 0#i64 ⦃ r => r = 0#i64 ⦄ := by
  unfold groups.class.Class.solve_loop2
  refine index_loop _ (fun k (r : I64) => a.val ≤ k ∧ r = 0#i64) _ _ _ _ hae ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro t it it' r ht en ⟨h1, rfl⟩
    simp only [groups.class.Class.solve_loop2.body, en, bind_tc_ok, lift]
    refine spec_bind (vec_index v t (ht.trans_le hv)) fun y hy => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [hy, h t.val h1 ht]; rfl
  · rintro it it' r en ⟨-, h2⟩
    simp only [groups.class.Class.solve_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem solve_spec (h : Pre x ρ) (n : Usize) (hn : n.val = ρ.T ∨ n.val = ρ.N) (γ : Array I64 3#usize)
    (h0 : (γ.val[0]!).val * (ρ.den * bar ρ : ℕ) = many ρ n.val 2 2) (h1 : (γ.val[1]!).val * (ρ.den * bar ρ : ℕ) = many ρ n.val 3 2)
    (h2 : (γ.val[2]!).val * (ρ.den * bar ρ : ℕ) = many ρ n.val 3 3) : groups.class.Class.solve x n γ
      ⦃ o => ∃ w, o = some w ∧ ∀ z < 9, ∀ j < 3, entry w z j = W ρ n.val (z + 1) (j + 1) ⦄ := by
  have := h.three.ranges
  have := @usize_big
  have s := h.three.solved hn
  have su := s.unit
  have bd := h.row.sizes.den
  have m0 := s.many 2 (by omega) 2 (by omega)
  have m1 := s.many 3 (by omega) 2 (by omega)
  have m2 := s.many 3 (by omega) 3 (by omega)
  unfold groups.class.Class.solve
  refine spec_bind h.m fun mm hm => spec_bind (den_spec h.row) fun d hd => ?_
  simp only [lift, bind_tc_ok]
  have ed : (UScalar.hcast .I64 d).val = ρ.den := by rw [UScalar.hcast_val_eq, hd]; exact Signed.b64 (by rw [abs_lt]; omega)
  refine spec_bind h.bar fun b hb => ?_
  have eu : (UScalar.hcast .I64 d).val * b.val = (ρ.den * bar ρ : ℕ) := by rw [ed, hb]; push_cast; rfl
  step as ⟨u, hu⟩
  rw [eu] at hu
  rw [← hu] at h0 h1 h2
  refine spec_bind (array_index γ 0#usize (by simp)) fun g0 e0 => ?_
  have h0 : g0.val * u.val = many ρ n.val 2 2 := e0 ▸ h0
  step as ⟨i4, h4⟩
  step as ⟨a1, back, ha1, hback⟩
  step as ⟨a2, ha2⟩
  refine spec_bind (array_index γ 1#usize (by simp)) fun g1 e1 => ?_
  have h1 : g1.val * u.val = many ρ n.val 3 2 := e1 ▸ h1
  step as ⟨i6, h6⟩
  have w1 (p q : ℕ) (hp : p < 9) (hq : q < 3) : entry (back a2) p q = if p = 1 ∧ q = 1 then i4.val else 0 := by
    rw [hback, ha2, ha1, ← getElem!_pos (Array.repeat 9#usize _).val]
    refine (entry_set _ 1#usize 1#usize (by simp) (by simp) _ p q).trans (if_congr Iff.rfl rfl ?_)
    rw [entry, getElem!_pos _ p (by simpa), getElem!_pos _ q (by simpa)]
    simp only [Array.repeat_val, List.getElem_replicate]; rfl
  generalize back a2 = t1 at w1 ⊢
  step as ⟨a3, back1, ha3, hback1⟩
  step as ⟨a4, ha4⟩
  refine spec_bind (array_index γ 2#usize (by simp)) fun g2 e2 => ?_
  have h2 : g2.val * u.val = many ρ n.val 3 3 := e2 ▸ h2
  step as ⟨i8, h8⟩
  have w2 (p q : ℕ) : entry (back1 a4) p q = if p = 2 ∧ q = 1 then i6.val else entry t1 p q := by
    rw [hback1, ha4, ha3, ← getElem!_pos t1.val]
    exact entry_set _ 2#usize 1#usize (by simp) (by simp) _ p q
  generalize back1 a4 = t2 at w2 ⊢
  step as ⟨a5, back2, ha5, hback2⟩
  step as ⟨a6, ha6⟩
  have w3 (p q : ℕ) : entry (back2 a6) p q = if p = 2 ∧ q = 2 then i8.val else entry t2 p q := by
    rw [hback2, ha6, ha5, ← getElem!_pos t2.val]
    exact entry_set _ 2#usize 2#usize (by simp) (by simp) _ p q
  generalize back2 a6 = t3 at w3 ⊢
  have hw : ∀ z < 9, ∀ j < 3, entry t3 z j = if j = 0 then 0 else many ρ n.val (z + 1) (j + 1) := fun z hz j hj => by
    rw [w3, w2, w1 z j hz hj, h4, h6, h8, h0, h1, h2]
    by_cases c : j = 0
    · simp [c]
    · rw [if_neg c, s.other z hz j hj c]
      split_ifs <;> first | rfl | omega
  refine spec_bind h.t fun t ht => ?_
  have : t.val ≤ n.val ∧ n.val ≤ ρ.N := by omega
  step as ⟨i10, h10⟩
  step as ⟨a, ha⟩
  step as ⟨i11, h11⟩
  step as ⟨v, _, lv⟩
  step as ⟨i12, h12⟩
  refine spec_bind (start_spec h s t3 (fun z hz j hj c => by rw [hw z hz j hj, if_neg c]) a i12 (by omega) (by omega) u hu v (by omega))
    fun v1 hv1 => spec_bind h.n fun nn hnn => ?_
  step as ⟨i14, h14⟩
  step as ⟨i15, h15⟩
  refine spec_bind (turns_spec h hn s t3 hw a i15 mm (by omega) (by omega) hm v1 hv1) fun ⟨w', v2, off⟩ ⟨r1, r2, r3, r4⟩ => ?_
  step as ⟨i16, h16⟩
  rw [r4]
  refine spec_bind (rest_spec a i16 (by omega) v2 (by omega) fun t t1 t2 => r3 t t1 (by omega)) fun o ho => ?_
  rw [if_pos ho]
  exact (spec_ok _).2 ⟨_, rfl, r1⟩
end Refine.RimeEarned.Groups
