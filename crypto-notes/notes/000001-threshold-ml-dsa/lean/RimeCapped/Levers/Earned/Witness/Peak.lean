import RimeCapped.Levers.Witness.Admit
/-! # The vector flat lies under the peak 132 -/
noncomputable section
namespace RimeCapped.Levers.Earned.Wit
open Classical Finset Function Real Matrix Common Negacyclic
open RimeCapped.Wit (ent gersh gram_apply gram_sum times_apply abs_ent)
open Levers.Wit (flat shifts flat_shifts Under)
variable {n N : ℕ}

/-- If C Cᵀ is w times the unit matrix plus E, and E stretches no vector by more than R, then C stretches none by more than the root of w + R. -/
theorem peak_of_rest {C E : Matrix (Fin N) (Fin N) ℝ} {w R : ℝ} (hw : 0 ≤ w) (hR : 0 < R) (e : C * Cᵀ = w • 1 + E)
    (h : ∀ y, ∑ p, (E *ᵥ y) p ^ 2 ≤ R ^ 2 * (y ⬝ᵥ y)) (x : Fin N → ℝ) : ∑ p, (C *ᵥ x) p ^ 2 ≤ (w + R) * (x ⬝ᵥ x) := by
  have sq' (v : Fin N → ℝ) : ∑ p, v p ^ 2 = v ⬝ᵥ v := by simp only [sq, dotProduct]
  set y := C *ᵥ x with hy
  have S0 : 0 ≤ y ⬝ᵥ y := sq' y ▸ sum_nonneg fun _ _ => sq_nonneg _
  have X0 : 0 ≤ x ⬝ᵥ x := sq' x ▸ sum_nonneg fun _ _ => sq_nonneg _
  have a : y ⬝ᵥ E *ᵥ y ≤ R * (y ⬝ᵥ y) := by
    have c := sum_mul_sq_le_sq_mul_sq univ y (E *ᵥ y)
    rw [sq' y] at c
    exact abs_le_of_sq_le_sq' (c.trans (by nlinarith [mul_le_mul_of_nonneg_left (h y) S0])) (by positivity) |>.2
  have b : (Cᵀ *ᵥ y) ⬝ᵥ (Cᵀ *ᵥ y) ≤ (w + R) * (y ⬝ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, e, add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, smul_dotProduct, dotProduct_comm (E *ᵥ y)]
    simp only [smul_eq_mul]; linarith
  have c := sum_mul_sq_le_sq_mul_sq univ (Cᵀ *ᵥ y) x
  have d : ∑ p, (Cᵀ *ᵥ y) p * x p = y ⬝ᵥ y := by
    show (Cᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ C *ᵥ x
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [d, sq', sq'] at c
  rw [sq']
  rcases S0.eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b X0]) z

/-- The products of flat with its shifts, less 48 at the place 0, from digits of four bits. -/
def digit (k : ℕ) : ℤ := ((106410496887962828249452544769823927474021525898677955058603921528150412426988721096614618031404603749730396215503501107438640637685546084490404298046356701750700369357093097776076004312304965571847094560660335194390100931814444875158538147377249320502171233268268444255791740842235964050395510059754914875768 >>> (4 * k) % 16 : ℕ) : ℤ) - 8
def rest (k : Fin 256) : ℤ := digit k
def term (k e : ℕ) : ℤ := (if e ≤ k then digit (k - e) else -digit (k + 256 - e)) * if e = 0 then digit 0 else -digit (256 - e)
def terms (k : ℕ) : ℕ → ℤ | 0 => 0 | e + 1 => terms k e + term k e
theorem shifts_rest : ∀ k, shifts k = (if k = 0 then 48 else 0) + rest k := by decide +kernel
theorem terms_sum : ∑ k : Fin 256, |terms k 256| ≤ 84 ^ 2 := by decide +kernel
theorem rest_terms (k : Fin 256) : mul rest (conj rest) k = terms k 256 := by
  have t (e) : terms k e = ∑ i ∈ range e, term k i := by induction e <;> simp [terms, sum_range_succ, *]
  rw [t, mul, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  have := k.2; have := e.2
  simp only [term, conj, rest, Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.sub_def, Fin.neg_def]
  congr 1 <;> split_ifs <;> first | rfl | (congr 1; omega) | (congr 2; omega)
theorem gram_rest : times n flat * (times n flat)ᵀ = (48 : ℝ) • 1 + times n rest := by
  ext p p'
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective p'
  rw [gram_apply, flat_shifts, Matrix.add_apply, times_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ent, shifts_rest, sub_eq_zero]
  by_cases a : s = r
  · subst a
    by_cases b : i = j
    · subst b; simp
    · simp [b]
  · simp [a, Ne.symm a]
theorem flat_narrow : Under 132 := fun n x => by
  refine (peak_of_rest (R := 84) (by norm_num) (by norm_num) gram_rest (gersh _ univ (by norm_num) fun p _ => ?_) x).trans_eq (by norm_num)
  have a := gram_sum rest (|·|) abs_zero (fun _ => True) p
  simp only [filter_true, ← Int.cast_abs, abs_ent, rest_terms] at a
  rw [a]
  exact ((Equiv.subLeft p.modNat).sum_comp fun k => ((|terms k 256| : ℤ) : ℝ)).trans_le (by exact_mod_cast terms_sum)
end RimeCapped.Levers.Earned.Wit
