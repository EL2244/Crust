import Refine.MoulinUnaided.Proof.Mac
/-! # src/online.rs: the weights that extend three coordinates to the cover rows -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset
attribute [local step] fp_from_i64

/-! ## The weights of the extension -/
theorem hcast64 (j : Usize) (h : j.val ≤ 429) : (UScalar.hcast IScalarTy.I64 j).val = j.val := by
  simp only [UScalar.hcast_val_eq]
  rw [Int.bmod_eq_of_le] <;> (simp; try omega)

/-- Ext_j(a) = w₀(j) a₀ + w₁(j) a₁ + w₂(j) a₂ for the polynomial through a at 1, 2, 3. -/
def extW (j : ℤ) : Fin 3 → ℤ := ![(j - 2) * (j - 3) / 2, -(j - 1) * (j - 3), (j - 1) * (j - 2) / 2]

theorem extension_spec (j : Usize) (h1 : 1 ≤ j.val) (h2 : j.val ≤ 429) :
    online.extension j ⦃ r => ∀ b : Fin 3, Word r.val[b.val]! ((extW j.val b : ℤ) : Fp) ⦄ := by
  unfold online.extension
  step as ⟨j1, e⟩
  have hj : j1.val = j.val := by rw [e]; exact hcast64 j h2
  have j0 : (1 : ℤ) ≤ j.val := by exact_mod_cast h1
  have j4 : (j.val : ℤ) ≤ 429 := by exact_mod_cast h2
  have sq1 : 0 ≤ ((j.val : ℤ) - 2) * (j.val - 3) := by
    rcases le_or_gt (j.val : ℤ) 2 with h | h <;> nlinarith
  have sq2 : 0 ≤ ((j.val : ℤ) - 1) * (j.val - 2) := by
    rcases le_or_gt (j.val : ℤ) 1 with h | h <;> nlinarith
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have p1 : 0 ≤ a.val * b.val ∧ a.val * b.val ≤ 429 * 429 := by rw [ha, hb, hj]; constructor <;> nlinarith
  step as ⟨c, hc⟩
  obtain ⟨d, hd1, hd⟩ := IScalar.div_spec (x := c) (y := 2#i64) (by simp) (by simp)
  simp only [hd1, bind_tc_ok]
  step as ⟨f0, hf0⟩
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  have p2 : -(429 * 429) ≤ e2.val * e3.val ∧ e2.val * e3.val ≤ 429 * 429 := by
    rw [he2, he1, he3, hj]; constructor <;> nlinarith
  step as ⟨e4, he4⟩
  step as ⟨f1, hf1⟩
  step as ⟨g1, hg1⟩
  step as ⟨g2, hg2⟩
  have p3 : 0 ≤ g1.val * g2.val ∧ g1.val * g2.val ≤ 429 * 429 := by rw [hg1, hg2, hj]; constructor <;> nlinarith
  step as ⟨g3, hg3⟩
  obtain ⟨g4, hg5, hg4⟩ := IScalar.div_spec (x := g3) (y := 2#i64) (by simp) (by simp)
  simp only [hg5, bind_tc_ok]
  step as ⟨f2, hf2⟩
  intro k
  fin_cases k
  · refine Word.congr (by simpa using hf0) ?_
    simp only [extW]; rw [hd, hc, ha, hb, hj, Int.tdiv_eq_ediv_of_nonneg sq1]; rfl
  · refine Word.congr (by simpa using hf1) ?_
    simp only [extW]; rw [he4, he2, he1, he3, hj]; push_cast; ring
  · refine Word.congr (by simpa using hf2) ?_
    simp only [extW]; rw [hg4, hg3, hg1, hg2, hj, Int.tdiv_eq_ediv_of_nonneg sq2]; rfl

theorem two_ne : (2 : Fp) ≠ 0 := by decide
theorem extW_cast (j : ℕ) :
    ((extW j 0 : ℤ) : Fp) = ((j : Fp) - 2) * (j - 3) / 2 ∧ ((extW j 1 : ℤ) : Fp) = -(((j : Fp) - 1) * (j - 3)) ∧
    ((extW j 2 : ℤ) : Fp) = ((j : Fp) - 1) * (j - 2) / 2 := by
  have e1 : (2 : ℤ) ∣ ((j : ℤ) - 2) * (j - 3) := by
    have := Int.even_mul_succ_self ((j : ℤ) - 3)
    rw [show (j : ℤ) - 3 + 1 = j - 2 by ring, mul_comm] at this
    exact even_iff_two_dvd.1 this
  have e2 : (2 : ℤ) ∣ ((j : ℤ) - 1) * (j - 2) := by
    have := Int.even_mul_succ_self ((j : ℤ) - 2)
    rw [show (j : ℤ) - 2 + 1 = j - 1 by ring, mul_comm] at this
    exact even_iff_two_dvd.1 this
  refine ⟨?_, ?_, ?_⟩ <;> simp only [extW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  · rw [Int.cast_div e1 (by exact_mod_cast two_ne)]; push_cast; ring
  · push_cast; ring
  · rw [Int.cast_div e2 (by exact_mod_cast two_ne)]; push_cast; ring
/-- The extension at point r is the weighted sum of the coordinates. -/
theorem extend_point (a : F) (r : ℕ) :
    extend a (point r) = ∑ b : Fin 3, ((extW (r + 1 : ℕ) b : ℤ) : Fp) * coords a b := by
  obtain ⟨w0, w1, w2⟩ := extW_cast (r + 1)
  simp only [extend, Fin.sum_univ_three, point, w0, w1, w2]
  have u0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have u1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have u2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [u0, u1, u2]
  simp only [prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), prod_singleton]
  have h2 := two_ne
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  have d1 : (1 : Fp) - 2 = -1 := by ring
  have d2 : (1 : Fp) - 3 = -2 := by ring
  have d3 : (2 : Fp) - 1 = 1 := by ring
  have d4 : (2 : Fp) - 3 = -1 := by ring
  have d5 : (3 : Fp) - 1 = 2 := by ring
  have d6 : (3 : Fp) - 2 = 1 := by ring
  rw [d1, d2, d3, d4, d5, d6]
  field_simp

/-! ## Loops -/
/-- A loop that pushes one value a turn and hands back a value c beside its vector. -/
theorem push_loop_with {α β σ γ : Type} [Inhabited α] (R : α → β → Prop) (val : σ → List α) {n : ℕ} (x : Fin n → β) (c : γ)
    (body : Span × σ → Result (ControlFlow (Span × σ) (γ × σ))) {b : Usize} (hb : b.val = n) {s : σ} (h0 : val s = [])
    (hs : ∀ (i : Usize) it it' s (hi : i.val < n), nextOf it = ok (some i, it') → (val s).length = i.val →
      body (it, s) ⦃ t => ∃ s' a, t = cont (it', s') ∧ val s' = val s ++ [a] ∧ R a (x ⟨i, hi⟩) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (c, s))) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.1 = c ∧ Upto R n (val r.2) x ⦄ := by
  refine index_loop body (fun k s => Upto R k (val s) x) _ _ _ s (by simp) (by rw [h0]; exact Upto.nil) ?_ ?_
  · intro i it it' s hi e h
    refine spec_mono (hs i it it' s (hb ▸ hi) e h.1) ?_
    rintro _ ⟨s', a, rfl, hv, ha⟩
    exact ⟨s', rfl, hv ▸ h.push _ ha⟩
  · intro it it' s e h
    rw [hd it it' s e]; exact (spec_ok _).2 ⟨_, rfl, rfl, hb ▸ h⟩
end Refine.MoulinUnaided
