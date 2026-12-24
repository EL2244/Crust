import Refine.GraupelFhe.Proof.WeightsRoots
/-! # Short weights -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-- The state of times_basis after k turns. -/
def basisState (t : ℕ → ℤ) (a : ℕ) : ℕ → (ℕ → ℤ) × ℤ
  | 0 => (fun _ => 0, 0)
  | i + 1 => let s := basisState t a i; let e := (2 ^ i % 5 + 2 ^ a % 5) % 5
    if e = 0 then (s.1, t i) else (fun m => if m = [0, 0, 1, 3, 2].getD e 0 then t i else s.1 m, s.2)

theorem log_eq : ∀ n < 5, weights.times_basis.LOG.val[n]!.val = [0, 0, 1, 3, 2].getD n 0 ∧ [0, 0, 1, 3, 2].getD n 0 < 4 := by
  unfold weights.times_basis.LOG
  decide +kernel

theorem times_basis_spec (t : Array I64 4#usize) (a : Usize) (T : ℕ → ℤ) (M : ℕ → ℤ) (ht : ∀ i < 4, t.val[i]!.val = T i)
    (hM : ∀ m < 4, (basisState T a.val 4).1 m - (basisState T a.val 4).2 = M m ∧ |M m| ≤ 2 ^ 20) :
    weights.times_basis t a ⦃ c => ∀ m < 4, c.val[m]!.val = M m ⦄ := by
  unfold weights.times_basis
  have l : weights.times_basis_loop { start := 0#usize, «end» := 4#usize } t a (Array.repeat 4#usize 0#i64) 0#i64
      ⦃ s => (∀ m < 4, s.1.val[m]!.val = (basisState T a.val 4).1 m) ∧ s.2.val = (basisState T a.val 4).2 ⦄ := by
    unfold weights.times_basis_loop
    refine index_loop _ (fun k s => (∀ m < 4, s.1.val[m]!.val = (basisState T a.val k).1 m) ∧ s.2.val = (basisState T a.val k).2)
      _ _ _ _ (by simp) ⟨fun m hm => by interval_cases m <;> rfl, rfl⟩
      (fun i it it' ⟨out, c⟩ hi en ⟨h1, h2⟩ => ?_) (fun it it' ⟨out, c⟩ en h => ?_)
    · have hi' : i.val < 4 := by simpa using hi
      simp only at h1 h2
      simp only [weights.times_basis_loop.body, en, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have b1 : i1.val < 5 := e1 ▸ Nat.mod_lt _ (by simp)
      have b2 : i2.val < 5 := e2 ▸ Nat.mod_lt _ (by simp)
      step as ⟨i3, e3⟩
      step as ⟨e, ee⟩
      have he : e.val = (2 ^ i.val % 5 + 2 ^ a.val % 5) % 5 := by rw [ee, e3, e1, e2]; rfl
      split
      · have h0 : e.val = 0 := by scalar_tac
        step as ⟨c1, hc⟩
        refine ⟨(out, c1), rfl, ?_⟩
        simp only [basisState, ← he, h0, if_true]
        exact ⟨h1, by rw [← ht _ hi', hc]; simp [hi']⟩
      · have h0 : e.val ≠ 0 := by scalar_tac
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        have he5 : e.val < 5 := by omega
        have h5 : i5.val = [0, 0, 1, 3, 2].getD e.val 0 := by rw [← (log_eq _ he5).1, e5]; simp [he5]
        have b5 : i5.val < 4 := h5 ▸ (log_eq _ he5).2
        step as ⟨a1, ha⟩
        refine ⟨(a1, c), rfl, ?_⟩
        simp only [basisState, ← he, h0, if_false, ← h5]
        refine ⟨fun m hm => ?_, h2⟩
        rw [ha]
        split_ifs with c
        · subst c
          rw [← ht _ hi', e4]
          simp [hi', b5]
        · rw [← h1 m hm]
          simp [Ne.symm c, hm]
    · simp only [weights.times_basis_loop.body, en, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with l as ⟨out, c, h1, h2⟩
  have g (m : ℕ) (hm : m < 4) : (out.val[m]'(by simpa using hm)).val - c.val = M m ∧ -2 ^ 20 ≤ M m ∧ M m ≤ 2 ^ 20 := by
    rw [← (hM m hm).1, ← h1 m hm, h2, ← abs_le, h1 m hm, (hM m hm).1]
    exact ⟨by rw [← (hM m hm).1, ← h1 m hm]; simp [hm], (hM m hm).2⟩
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  have g2 := g 2 (by omega)
  have g3 := g 3 (by omega)
  step*
  intro m hm
  interval_cases m <;> simp_all

theorem product_bound {x c : ℤ} (hx : |x| ≤ 2 ^ 40) (hc : |c| ≤ 2 ^ 20) : -2 ^ 60 ≤ x * c ∧ x * c ≤ 2 ^ 60 := by
  rw [← abs_le, abs_mul]
  exact (mul_le_mul hx hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem transposed_spec (t x : Array I64 4#usize) (T : ℕ → ℤ) (rows : Fin 4 → Fin 4 → ℤ) (X : Zeta5) (ht : ∀ i < 4, t.val[i]!.val = T i)
    (hM : ∀ a m : Fin 4, (basisState T a 4).1 m - (basisState T a 4).2 = rows a m ∧ |rows a m| ≤ 2 ^ 20)
    (hx : ∀ i : Fin 4, x.val[i.val]!.val = X i ∧ |X i| ≤ 2 ^ 40) :
    weights.transposed t x ⦃ r => ∀ a : Fin 4, r.val[a.val]!.val = ∑ i, rows a i * X i ⦄ := by
  unfold weights.transposed weights.transposed_loop
  refine spec_mono (fill_loop _ (fun a (v : I64) => v.val = ∑ i, rows (Fin.ofNat 4 a) i * X i) _ _ _ (by simp) (by simp)
    (fun a it it' out _ ha en _ _ => ?_) (fun it it' out en => by simp [weights.transposed_loop.body, en])) fun r h a => ?_
  · have ha' : a.val < 4 := by simpa using ha
    simp only [weights.transposed_loop.body, en, bind_tc_ok]
    have ea : Fin.ofNat 4 a.val = ⟨a.val, ha'⟩ := Fin.ext (Nat.mod_eq_of_lt ha')
    step with times_basis_spec t a T (fun m => rows ⟨a.val, ha'⟩ (Fin.ofNat 4 m)) ht (fun m hm => by
      have := hM ⟨a.val, ha'⟩ ⟨m, hm⟩
      rwa [show Fin.ofNat 4 m = ⟨m, hm⟩ from Fin.ext (Nat.mod_eq_of_lt hm)]) as ⟨c, hc⟩
    have g (i : Fin 4) : (x.val[i.val]'(by simp)).val * (c.val[i.val]'(by simp)).val = rows ⟨a.val, ha'⟩ i * X i ∧
        -2 ^ 60 ≤ rows ⟨a.val, ha'⟩ i * X i ∧ rows ⟨a.val, ha'⟩ i * X i ≤ 2 ^ 60 := by
      have e1 := (hx i).1
      have e2 := hc i i.isLt
      rw [show Fin.ofNat 4 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e2
      refine ⟨?_, mul_comm (X i) _ ▸ product_bound (hx i).2 (hM _ i).2⟩
      rw [← e1, ← e2, mul_comm]
      simp
    have g0 := g 0
    have g1 := g 1
    have g2 := g 2
    have g3 := g 3
    step as ⟨x0, p0⟩
    step as ⟨c0, q0⟩
    have r0 : x0.val * c0.val = rows ⟨a.val, ha'⟩ 0 * X 0 := by rw [p0, q0]; exact g0.1
    step as ⟨m0, s0⟩
    step as ⟨x1, p1⟩
    step as ⟨c1, q1⟩
    have r1 : x1.val * c1.val = rows ⟨a.val, ha'⟩ 1 * X 1 := by rw [p1, q1]; exact g1.1
    step as ⟨m1, s1⟩
    step as ⟨a1, u1⟩
    step as ⟨x2, p2⟩
    step as ⟨c2, q2⟩
    have r2 : x2.val * c2.val = rows ⟨a.val, ha'⟩ 2 * X 2 := by rw [p2, q2]; exact g2.1
    step as ⟨m2, s2⟩
    step as ⟨a2, u2⟩
    step as ⟨x3, p3⟩
    step as ⟨c3, q3⟩
    have r3 : x3.val * c3.val = rows ⟨a.val, ha'⟩ 3 * X 3 := by rw [p3, q3]; exact g3.1
    step as ⟨m3, s3⟩
    step as ⟨a3, u3⟩
    step as ⟨o, ho⟩
    refine ⟨a3, ?_, by rw [ho]⟩
    rw [ea, Fin.sum_univ_four]
    omega
  · have := h.1 a.val (by simp) (by simp)
    rwa [show Fin.ofNat 4 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.isLt)] at this

@[step] theorem shift_spec : weights.nearest.SHIFT ⦃ r => r.val = 8388608 ⦄ := by
  unfold weights.nearest.SHIFT
  step as ⟨i, e⟩
  rw [e, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]; decide +kernel

@[step] theorem nearest_spec (y : I64) (h : |y.val| ≤ 2 ^ 22 * 349707832321) : weights.nearest y ⦃ r => r.val = nearestP4 y.val ⦄ := by
  have hb := nearest_bounds y.val
  rw [abs_le] at h
  unfold weights.nearest
  step with IScalar.cast_inBounds_spec as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step with UScalar.hcast_inBounds_spec as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e1] at e2
  have m4 : i3.val * i2.val = 8388608 * 349707832321 := by rw [e2, e3]; rfl
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step with UScalar.hcast_inBounds_spec as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step with IScalar.hcast_inBounds_spec as ⟨pos, ep⟩
  step as ⟨i10, e10⟩
  step with UScalar.cast_inBounds_spec as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  have q : (i13.val : ℤ) = nearestP4 y.val + 8388608 := by
    rw [e13, e12, e11, e10]
    omega
  step with UScalar.hcast_inBounds_spec as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  step with IScalar.cast_inBounds_spec as ⟨i16, e16⟩
  step as ⟨r, er⟩
  omega

theorem rows_bound {rows : Fin 4 → Fin 4 → ℤ} {X : Zeta5} {B : ℤ} (hr : ∀ a i, |rows a i| ≤ 2 ^ 20) (hx : ∀ i, |X i| ≤ B) (a : Fin 4) :
    |∑ i, rows a i * X i| ≤ 2 ^ 22 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 20 * B) fun i _ => ?_).trans (by simp; linarith))
  rw [abs_mul]
  exact mul_le_mul (hr a i) (hx i) (abs_nonneg _) (by norm_num)
theorem pi_facts : (∀ i < 4, weights.PI_4.val[i]!.val = [-529061, -806786, -529061, -806786].getD i 0) ∧ ∀ a m : Fin 4,
    (basisState ([-529061, -806786, -529061, -806786].getD · 0) a 4).1 m -
      (basisState ([-529061, -806786, -529061, -806786].getD · 0) a 4).2 = piRows a m ∧ |piRows a m| ≤ 2 ^ 20 := by
  unfold weights.PI_4
  decide +kernel
theorem cofactor_facts : (∀ i < 4, weights.COFACTOR_4.val[i]!.val = [-806786, -529061, -806786, -529061].getD i 0) ∧ ∀ a m : Fin 4,
    (basisState ([-806786, -529061, -806786, -529061].getD · 0) a 4).1 m -
      (basisState ([-806786, -529061, -806786, -529061].getD · 0) a 4).2 = cofactorRows a m ∧ |cofactorRows a m| ≤ 2 ^ 20 := by
  unfold weights.COFACTOR_4
  decide +kernel
theorem at_four (x : Array I64 4#usize) (i : Fin 4) : (x.val[i.val]'(by simp)) = x.val[i.val]! := by simp

theorem short_spec (x : Array I64 4#usize) (X : Zeta5) (hx : ∀ i : Fin 4, x.val[i.val]!.val = X i ∧ 0 ≤ X i ∧ X i < 349707832321) :
    weights.short x ⦃ r => ∀ a : Fin 4, r.val[a.val]!.val = shortOf X a ⦄ := by
  unfold weights.short
  have hX (i : Fin 4) : |X i| ≤ 349707832321 := abs_le.2 ⟨by have := hx i; omega, (hx i).2.2.le⟩
  step with transposed_spec _ x _ cofactorRows X cofactor_facts.1 cofactor_facts.2
    (fun i => ⟨(hx i).1, (hX i).trans (by norm_num)⟩) as ⟨y, hy⟩
  simp only [← across_tpBar] at hy
  set Y := acrossMul (fourthPower tpBar) X
  have hY (a : Fin 4) : |Y a| ≤ 2 ^ 22 * 349707832321 := by
    simp only [Y, across_tpBar]; exact rows_bound (fun a i => (cofactor_facts.2 a i).2) hX a
  have gy (a : Fin 4) : (y.val[a.val]'(by simp)).val = Y a := by rw [at_four, hy]
  step as ⟨y0, p0⟩
  have v0 : y0.val = Y 0 := p0 ▸ gy 0
  step with nearest_spec y0 (v0 ▸ hY 0) as ⟨n0, q0⟩
  step as ⟨y1, p1⟩
  have v1 : y1.val = Y 1 := p1 ▸ gy 1
  step with nearest_spec y1 (v1 ▸ hY 1) as ⟨n1, q1⟩
  step as ⟨y2, p2⟩
  have v2 : y2.val = Y 2 := p2 ▸ gy 2
  step with nearest_spec y2 (v2 ▸ hY 2) as ⟨n2, q2⟩
  step as ⟨y3, p3⟩
  have v3 : y3.val = Y 3 := p3 ▸ gy 3
  step with nearest_spec y3 (v3 ▸ hY 3) as ⟨n3, q3⟩
  have hN (a : Fin 4) : |nearestP4 (Y a)| ≤ 2 ^ 40 := by
    have := nearest_bounds (Y a)
    have := abs_le.1 (hY a)
    rw [abs_le]; omega
  have hn (i : Fin 4) : (Array.make 4#usize [n0, n1, n2, n3]).val[i.val]!.val = nearestP4 (Y i) ∧ |nearestP4 (Y i)| ≤ 2 ^ 40 := by
    refine ⟨?_, hN i⟩
    fin_cases i
    · exact v0 ▸ q0
    · exact v1 ▸ q1
    · exact v2 ▸ q2
    · exact v3 ▸ q3
  step with transposed_spec _ _ _ piRows _ pi_facts.1 pi_facts.2 hn as ⟨z, hz⟩
  simp only [← across_tp] at hz
  have g (a : Fin 4) : (x.val[a.val]'(by simp)).val - (z.val[a.val]'(by simp)).val = shortOf X a ∧
      -2 ^ 21 ≤ shortOf X a ∧ shortOf X a ≤ 2 ^ 21 := ⟨by rw [at_four, at_four, (hx a).1, hz]; rfl, shortOf_bound X a⟩
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  step as ⟨x0, a0⟩
  step as ⟨z0, b0⟩
  have c0 : x0.val - z0.val = shortOf X 0 := by rw [a0, b0]; exact g0.1
  step as ⟨d0, e0⟩
  step as ⟨x1, a1⟩
  step as ⟨z1, b1⟩
  have c1 : x1.val - z1.val = shortOf X 1 := by rw [a1, b1]; exact g1.1
  step as ⟨d1, e1⟩
  step as ⟨x2, a2⟩
  step as ⟨z2, b2⟩
  have c2 : x2.val - z2.val = shortOf X 2 := by rw [a2, b2]; exact g2.1
  step as ⟨d2, e2⟩
  step as ⟨x3, a3⟩
  step as ⟨z3, b3⟩
  have c3 : x3.val - z3.val = shortOf X 3 := by rw [a3, b3]; exact g3.1
  step as ⟨d3, e3⟩
  intro a
  fin_cases a
  · exact e0.trans c0
  · exact e1.trans c1
  · exact e2.trans c2
  · exact e3.trans c3

/-- The weight on row r after the four weights of each group are reduced. -/
def shortAt (W : ℕ → ℤ) (r : ℕ) : ℤ := shortOf (fun a => W (60 * a.val + r % 60)) (Fin.ofNat 4 (r / 60))

theorem shorten_spec (w : Array I64 240#usize) (W : ℕ → ℤ) (hw : ∀ r < 240, w.val[r]!.val = W r ∧ 0 ≤ W r ∧ W r < 349707832321) :
    weights.shorten w ⦃ o => ∀ r < 240, o.val[r]!.val = shortAt W r ⦄ := by
  unfold weights.shorten plaintext.ROWS
  step as ⟨n, hn⟩
  unfold weights.shorten_loop
  refine index_loop _ (fun t o => ∀ r < 240, o.val[r]!.val = if r % 60 < t then shortAt W r else W r) _ _ _ _ (by simp)
    (fun r hr => by simpa using (hw r hr).1) (fun t it it' o ht en ho => ?_) (fun it it' o en ho => ?_)
  · have ht' : t.val < 60 := by omega
    simp only [weights.shorten_loop.body, en, bind_tc_ok]
    have g (j : ℕ) (hj : j < 240) (h : j % 60 = t.val) : (o.val[j]'(by simpa using hj)).val = W j := by
      have := ho j hj
      rw [if_neg (by omega)] at this
      simpa [hj] using this
    step as ⟨x0, a0⟩
    step as ⟨i1, e1⟩
    step as ⟨x1, a1⟩
    step as ⟨i3, e3⟩
    step as ⟨x2, a2⟩
    step as ⟨i5, e5⟩
    step as ⟨x3, a3⟩
    have hx (i : Fin 4) : (Array.make 4#usize [x0, x1, x2, x3]).val[i.val]!.val = W (60 * i.val + t.val) ∧
        0 ≤ W (60 * i.val + t.val) ∧ W (60 * i.val + t.val) < 349707832321 := by
      refine ⟨?_, (hw _ (by omega)).2⟩
      fin_cases i
      · exact (a0 ▸ g _ (by omega) (by omega) : x0.val = _).trans (by simp)
      · exact (a1 ▸ g _ (by omega) (by omega) : x1.val = _).trans (by simp [e1])
      · exact (a2 ▸ g _ (by omega) (by omega) : x2.val = _).trans (by simp [e3])
      · exact (a3 ▸ g _ (by omega) (by omega) : x3.val = _).trans (by simp [e5])
    step with short_spec _ _ hx as ⟨x, hs⟩
    have k (a : Fin 4) : (x.val[a.val]'(by simp)).val = shortAt W (60 * a.val + t.val) := by
      rw [at_four, hs, shortAt, show (60 * a.val + t.val) % 60 = t.val by omega, show (60 * a.val + t.val) / 60 = a.val by omega]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt a.isLt).symm
    step as ⟨s0, b0⟩
    step as ⟨w1, c1⟩
    step as ⟨s1, b1⟩
    step as ⟨j1, f1⟩
    step as ⟨w2, c2⟩
    step as ⟨s2, b2⟩
    step as ⟨j2, f2⟩
    step as ⟨w3, c3⟩
    step as ⟨s3, b3⟩
    step as ⟨j3, f3⟩
    step as ⟨w4, c4⟩
    have k0 : s0.val = shortAt W t.val := (b0 ▸ k 0 : s0.val = _).trans (by simp)
    have k1 : s1.val = shortAt W j1.val := (b1 ▸ k 1 : s1.val = _).trans (by simp [f1])
    have k2 : s2.val = shortAt W j2.val := (b2 ▸ k 2 : s2.val = _).trans (by simp [f2])
    have k3 : s3.val = shortAt W j3.val := (b3 ▸ k 3 : s3.val = _).trans (by simp [f3])
    refine ⟨w4, rfl, fun r hr => ?_⟩
    have set (a : Array I64 240#usize) (j : Usize) (v : I64) (hj : j.val < 240) :
        (a.set j v).val[r]! = if r = j.val then v else a.val[r]! := by
      split_ifs with c
      · subst c; simp [hj]
      · simp [Ne.symm c, hr]
    rw [c4, set _ _ _ (by omega), c3, set _ _ _ (by omega), c2, set _ _ _ (by omega), c1, set _ _ _ (by omega)]
    have := ho r hr
    split_ifs at this ⊢ <;> first | omega | (subst_vars; assumption)
  · simp only [weights.shorten_loop.body, en, bind_tc_ok]
    exact ⟨o, rfl, fun r hr => by rw [ho r hr, if_pos (by omega)]⟩

end Refine.GraupelFhe
