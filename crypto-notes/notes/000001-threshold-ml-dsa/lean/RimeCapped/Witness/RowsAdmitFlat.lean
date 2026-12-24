import RimeCapped.Witness.RowsClaims
import RimeCapped.Witness.RowsAdmitForm
import Common.Tools.RingConj
/-! # The products of the challenge flat with its own shifts -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Matrix Common Row Negacyclic
variable {n : ℕ}

/-- The entry of the product by a, inside one polynomial. -/
def ent (a : Challenge) (i k : Fin 256) : ℤ := if k ≤ i then a (i - k) else -a (i - k)
theorem mul_single (a : Challenge) (i k : Fin 256) : mul a (Pi.single k 1) i = ent a i k := by
  rw [mul, sum_eq_single k (fun e _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) fun h => absurd (mem_univ _) h, Pi.single_eq_same, mul_one, ent]
theorem ent_conj (c : Challenge) (e j : Fin 256) : ent (conj c) e j = ent c j e := by
  rcases lt_trichotomy e j with h | rfl | h
  · simp [ent, conj, h.le, h.not_ge, sub_eq_zero, h.ne]
  · simp [ent, conj]
  · simp [ent, conj, h.le, h.not_ge, sub_eq_zero, h.ne']
theorem ent_gram (c : Challenge) (i j : Fin 256) : ∑ e, ent c i e * ent c j e = ent (mul c (conj c)) i j := by
  rw [← mul_single, mul_assoc', mul]
  exact sum_congr rfl fun e _ => by rw [mul_single, ent_conj]; rfl
theorem times_apply (c : Challenge) (r s : Fin n) (i k : Fin 256) :
    times n c (finProdFinEquiv (r, i)) (finProdFinEquiv (s, k)) = if s = r then (ent c i k : ℝ) else 0 := by
  simp only [times, of_apply, scale, ringMul, divNat_pair, modNat_pair, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs with h
  · simp [h, ent, apply_ite (Int.cast (R := ℝ))]
  · simp [Ne.symm h]
theorem gram_apply (c : Challenge) (r s : Fin n) (i j : Fin 256) : (times n c * (times n c)ᵀ) (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j)) =
    if s = r then (ent (mul c (conj c)) i j : ℝ) else 0 := by
  rw [mul_apply, sum_places]
  simp only [transpose_apply, times_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  split_ifs with h
  · subst h; simp [← ent_gram]
  · exact sum_eq_zero fun t _ => by split_ifs with a b <;> first | rfl | exact absurd (a.symm.trans b) h
/-- A sum over the places of one row of G that meet E. -/
theorem gram_sum (c : Challenge) (f : ℝ → ℝ) (f0 : f 0 = 0) (E : Fin 256 → Prop) [DecidablePred E] (p : Fin (n * 256)) :
    ∑ p' ∈ ({p' | E p'.modNat} : Finset (Fin (n * 256))), f ((times n c * (times n c)ᵀ) p p') = ∑ j with E j, f (ent (mul c (conj c)) p.modNat j) := by
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [sum_filter, sum_places, sum_eq_single r (fun s _ h => sum_eq_zero fun j _ => by rw [gram_apply, if_neg h, f0, ite_self])
    fun h => absurd (mem_univ _) h, sum_filter]
  simp only [gram_apply, modNat_pair, if_true]

/-- The coefficients of flat times its conjugate. -/
def auto (k : Fin 256) : ℤ := [49, -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, -1, 1, -1, -1, -1, -2, 0, 0, 0, 0, 0, 1, 1, 3, -3, -2, 2, 0, 0, -3, 0, -1, -2, 2, 2, 0, 2, -4, 2, 0, 2, 3, 0, -2, 0, -2, 0, -1, -2, -1, 0, 1, -2, 3, 0, 1, -1, -1, -1, -1, -1, 0, 1, -1, 1, -1, 1, -2, -2, 2, 0, -1, 0, 1, 2, 0, 0, -1, -1, -1, 0, 2, -1, 0, -1, -1, -2, -1, 1, -2, 1, 1, 1, 0, 2, 2, 1, -3, 0, 1, -1, 1, -1, -2, 3, -1, -1, 0, 2, 3, 1, 0, -1, -3, -2, 0, 1, 1, -3, 2, 1, -1, 1, -1, 0, 3, -1, -2, -2, 0, -1, -1, -1, 2, -1, 1, 2, 1, 1, 0, 1, -2, 0, 1, 1, 1, 0, 0, -2, -1, 0, 1, 0, -2, 2, 2, -1, 1, -1, 1, -1, 0, 1, 1, 1, 1, 1, -1, 0, -3, 2, -1, 0, 1, 2, 1, 0, 2, 0, 2, 0, -3, -2, 0, -2, 4, -2, 0, -2, -2, 2, 1, 0, 3, 0, 0, -2, 2, 3, -3, -1, -1, 0, 0, 0, 0, 0, 2, 1, 1, 1, -1, 1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1].getD k 0
/-- The coefficients of flat from two masks of bits. -/
def bit (k : ℕ) : ℤ := ((14474042428215825624416963564802818351602418114084776112128656775177228649496 >>> k % 2 : ℕ) : ℤ) -
  (904634334571340775897973821512701193673892720615237955018311890411848728578 >>> k % 2 : ℕ)
def term (k e : ℕ) : ℤ := (if e ≤ k then bit (k - e) else -bit (k + 256 - e)) * if e = 0 then bit 0 else -bit (256 - e)
def terms (k : ℕ) : ℕ → ℤ | 0 => 0 | e + 1 => terms k e + term k e
theorem flat_bit : ∀ k, flat k = bit k := by decide +kernel
theorem terms_auto : ∀ k : Fin 256, terms k 256 = auto k := by decide +kernel
theorem flat_auto : mul flat (conj flat) = auto := funext fun k => by
  have t (e) : terms k e = ∑ i ∈ range e, term k i := by induction e <;> simp [terms, sum_range_succ, *]
  rw [← terms_auto, t, mul, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  have := k.2; have := e.2
  simp only [term, conj, flat_bit, Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.sub_def, Fin.neg_def]
  congr 1 <;> split_ifs <;> first | rfl | (congr 1; omega) | (congr 2; omega)
theorem abs_ent (a : Challenge) (i k : Fin 256) : |ent a i k| = |a (i - k)| := by unfold ent; split_ifs <;> simp
theorem auto_sums : ∑ k, |auto k| = 307 ∧ ∑ k, |auto k| ^ 2 = 2875 := by decide +kernel
theorem auto_near : ∀ i : Fin 256, i.val < 40 → ∑ j with j.val < 40, |auto (i - j)| ≤ 68 ∧ ∑ j with j.val < 40, |auto (i - j)| ^ 2 ≤ 2422 := by
  decide +kernel
attribute [local irreducible] Ball in
set_option linter.constructorNameAsVariable false in
theorem flat_ball : flat ∈ Ball := mem_ball.2 (by decide +kernel)
theorem gram_diag (p : Fin (n * 256)) : (times n flat * (times n flat)ᵀ) p p = 49 := by
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [gram_apply, if_pos rfl, flat_auto, ent, if_pos le_rfl, sub_self, show auto 0 = 49 by decide +kernel]; norm_num
theorem gram_all (p : Fin (n * 256)) : ∑ p', |(times n flat * (times n flat)ᵀ) p p'| ≤ 307 ∧ ∑ p', (times n flat * (times n flat)ᵀ) p p' ^ 2 ≤ 2875 := by
  have a := gram_sum flat (|·|) abs_zero (fun _ => True) p
  have b := gram_sum flat (|·| ^ 2) (by simp) (fun _ => True) p
  simp only [filter_true, flat_auto, ← Int.cast_abs, abs_ent, sq_abs] at a b
  rw [a, b]
  exact ⟨((Equiv.subLeft p.modNat).sum_comp fun k => ((|auto k| : ℤ) : ℝ)).trans_le (by exact_mod_cast auto_sums.1.le),
    ((Equiv.subLeft p.modNat).sum_comp fun k => ((|auto k| : ℤ) : ℝ) ^ 2).trans_le (by exact_mod_cast auto_sums.2.le)⟩
theorem gram_near {m : ℕ} (hm : m ≤ 40) (p : Fin (n * 256)) (hp : p.modNat.val < m) : let J : Finset (Fin (n * 256)) := {p' | p'.modNat.val < m}
    ∑ p' ∈ J, |(times n flat * (times n flat)ᵀ) p p'| ≤ 68 ∧ ∑ p' ∈ J, (times n flat * (times n flat)ᵀ) p p' ^ 2 ≤ 2422 := by
  have a := gram_sum flat (|·|) abs_zero (·.val < m) p
  have b := gram_sum flat (|·| ^ 2) (by simp) (·.val < m) p
  simp only [flat_auto, ← Int.cast_abs, abs_ent, sq_abs] at a b
  have s : univ.filter (fun j : Fin 256 => j.val < m) ⊆ univ.filter (·.val < 40) := fun j h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.trans_le hm⟩
  obtain ⟨u, v⟩ := auto_near _ (hp.trans_le hm)
  intro J
  rw [a, b]
  exact ⟨by exact_mod_cast (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => abs_nonneg _).trans u,
    by exact_mod_cast (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _).trans v⟩
theorem flat_peak : Peak 490 flat := fun v => by
  have := gersh (times 1 flat) univ (R := 307) (by norm_num) (fun p _ => (gram_all p).1) v
  rw [times_mulVec, ← energy_eq_dot] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v))
end RimeCapped.Wit
