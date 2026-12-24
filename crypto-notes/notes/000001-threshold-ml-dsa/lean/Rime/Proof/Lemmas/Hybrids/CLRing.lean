import Rime.Proof.Lemmas.Hybrids.CSoundDefs

open Finset Matrix Polynomial
set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul toPoly coeff_toPoly rmul_eval rmul_map)

noncomputable abbrev Fp : ℝ[X] := X ^ 256 + 1
noncomputable def ev (u : Fin 256 → ℝ) : AdjoinRoot Fp :=
  ∑ i, AdjoinRoot.of Fp (u i) * AdjoinRoot.root Fp ^ (i : ℕ)

lemma root_pow : AdjoinRoot.root Fp ^ 256 = -1 := by
  have := AdjoinRoot.eval₂_root Fp
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at this
  linear_combination this

lemma ev_rmul (a b : Fin 256 → ℝ) : ev (rmul a b) = ev a * ev b := by
  unfold ev
  rw [← rmul_eval _ root_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rmul_map (AdjoinRoot.of Fp)]

lemma ev_eq_mk (u : Fin 256 → ℝ) : ev u = AdjoinRoot.mk Fp (toPoly u) := by
  simp [ev, toPoly, map_sum]

lemma ev_injective : Function.Injective ev := by
  intro u w h
  rw [ev_eq_mk, ev_eq_mk, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero] at h
  have hm : Fp.Monic := by simpa using Polynomial.monic_X_pow_add_C (1 : ℝ) (by norm_num : (256 : ℕ) ≠ 0)
  have hd : Fp.degree = 256 := by
    simpa using Polynomial.degree_X_pow_add_C (by norm_num : 0 < 256) (1 : ℝ)
  have hlt : (toPoly u - toPoly w).degree < Fp.degree := by
    rw [hd]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_) <;>
      exact Polynomial.degree_sum_fin_lt _
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hlt
  funext i
  have := congrArg (fun p => p.coeff i) h0
  simp only [Polynomial.coeff_sub, coeff_toPoly, Polynomial.coeff_zero] at this
  linarith

theorem rmul_assoc' (a b c : Fin 256 → ℝ) : rmul a (rmul b c) = rmul (rmul a b) c :=
  ev_injective (by rw [ev_rmul, ev_rmul, ev_rmul, ev_rmul, mul_assoc])

lemma nega_add' (a b : Fin 256 → ℝ) : nega (a + b) = nega a + nega b := by
  ext i j; simp only [nega, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
lemma nega_smul' (s : ℝ) (b : Fin 256 → ℝ) : nega (s • b) = s • nega b := by
  ext i j; simp only [nega, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma Q_add (a b x : Fin 256 → ℝ) : Q (a + b) x = Q a x + Q b x := by
  simp [Q, nega_add', Matrix.add_mulVec, dotProduct_add]
lemma Q_smul (s : ℝ) (b x : Fin 256 → ℝ) : Q (s • b) x = s * Q b x := by
  simp [Q, nega_smul', Matrix.smul_mulVec, dotProduct_smul]

theorem SA_iff (a : Fin 256 → ℝ) : SA a ↔ ∀ m : Fin 256, m ≠ 0 → a (-m) = -a m := by
  constructor
  · intro h m hm
    have e := congrFun (congrFun h 0) m
    simp only [Matrix.transpose_apply, nega] at e
    have h1 : ¬ m ≤ 0 := by
      intro h'; exact hm (le_antisymm h' (Fin.zero_le m))
    rw [if_pos (Fin.zero_le m), if_neg h1, sub_zero, zero_sub] at e
    linarith
  · intro h
    ext i j
    simp only [Matrix.transpose_apply, nega]
    by_cases hij : i = j
    · subst hij; simp
    have hne : i - j ≠ 0 := sub_ne_zero.2 hij
    have hneg : j - i = -(i - j) := by rw [neg_sub]
    rcases lt_or_gt_of_ne hij with hl | hl
    · rw [if_neg (not_le.2 hl), if_pos hl.le, hneg, h _ hne]
    · rw [if_pos hl.le, if_neg (not_le.2 hl), hneg, h _ hne, neg_neg]

theorem sq_norm {a : Fin 256 → ℝ} (ha : SA a) (x : Fin 256 → ℝ) :
    (nega a *ᵥ x) ⬝ᵥ (nega a *ᵥ x) = Q (rmul a a) x := by
  have hT : (nega a)ᵀ = nega a := ha
  unfold Q
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  change x ⬝ᵥ rmul a (rmul a x) = _
  rw [rmul_assoc']; rfl

theorem SA_sq {a : Fin 256 → ℝ} (ha : SA a) : SA (rmul a a) := by
  have hM : nega (rmul a a) = nega a * nega a := by
    have h : ∀ x, nega (rmul a a) *ᵥ x = (nega a * nega a) *ᵥ x := fun x => by
      rw [← Matrix.mulVec_mulVec]; exact (rmul_assoc' a a x).symm
    exact Matrix.toLin'.injective (LinearMap.ext fun x => by simp only [Matrix.toLin'_apply]; exact h x)
  have hT : (nega a)ᵀ = nega a := ha
  change (nega (rmul a a))ᵀ = nega (rmul a a)
  rw [hM, Matrix.transpose_mul, hT]

theorem SA_toR (s : ℝ) (e : Array ℤ) : SA (toR s e) := by
  rw [SA_iff]
  intro m hm
  have hm0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
  have hv : (-m).1 = 256 - m.1 := by rw [Fin.val_neg']; omega
  simp only [toR, hv]
  have hl := m.2
  by_cases h1 : 1 ≤ m.1 ∧ m.1 ≤ 127
  · rw [if_neg (by omega), if_pos (by omega), if_pos h1, show 256 - (256 - m.1) = m.1 by omega]
    ring
  · by_cases h2 : 129 ≤ m.1
    · rw [if_pos (by omega), if_neg h1, if_pos h2]; ring
    · have : m.1 = 128 := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]; ring

theorem toR_zero (s : ℝ) (e : Array ℤ) : toR s e 0 = 0 := by simp [toR]

noncomputable def Aext (a : Fin 256 → ℝ) (i : ℕ) : ℝ :=
  if h : i < 256 then a ⟨i, h⟩ else if h' : i < 512 then -a ⟨i - 256, by omega⟩ else 0

theorem ext_eq (s : ℝ) (e : Array ℤ) (i : ℕ) (hi : i < 512) : (ext e i : ℝ) / s = Aext (toR s e) i := by
  unfold ext Aext toR
  have h512 : i % 512 = i := Nat.mod_eq_of_lt hi
  simp only [h512]
  by_cases h1 : 1 ≤ i ∧ i ≤ 127
  · rw [if_pos h1, dif_pos (by omega), if_pos h1]
  by_cases h2 : 129 ≤ i ∧ i ≤ 255
  · rw [if_neg h1, if_pos h2, dif_pos (by omega), if_neg (by omega), if_pos (by omega)]
    push_cast; ring
  by_cases h3 : 257 ≤ i ∧ i ≤ 383
  · rw [if_neg h1, if_neg h2, if_pos h3, dif_neg (by omega), dif_pos hi]
    rw [if_pos (show 1 ≤ i - 256 ∧ i - 256 ≤ 127 by omega)]; push_cast; ring
  by_cases h4 : 385 ≤ i ∧ i ≤ 511
  · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, dif_neg (by omega), dif_pos hi]
    rw [if_neg (show ¬ (1 ≤ i - 256 ∧ i - 256 ≤ 127) by omega), if_pos (show 129 ≤ i - 256 by omega)]
    have : 256 - (i - 256) = 512 - i := by omega
    rw [this]; push_cast; ring
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    have : i = 0 ∨ i = 128 ∨ i = 256 ∨ i = 384 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num

lemma rmul_self_term (a : Fin 256 → ℝ) (i m : Fin 256) :
    nega a (i + m) m * a (i + m) = a i * Aext a (i.1 + m.1) := by
  have hv := Fin.val_add i m
  have hi := i.2
  have hm := m.2
  by_cases h : i.1 + m.1 < 256
  · have hv' : (i + m).1 = i.1 + m.1 := by rw [hv, Nat.mod_eq_of_lt h]
    have hle : m ≤ i + m := by rw [Fin.le_def, hv']; omega
    simp only [nega, if_pos hle, add_sub_cancel_right, Aext, dif_pos h]
    rw [show (i + m) = (⟨i.1 + m.1, h⟩ : Fin 256) from Fin.ext hv']
  · have hv' : (i + m).1 = i.1 + m.1 - 256 := by
      rw [hv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hle : ¬ m ≤ i + m := by rw [Fin.le_def, hv']; omega
    simp only [nega, if_neg hle, add_sub_cancel_right, Aext, dif_neg h, dif_pos (show i.1 + m.1 < 512 by omega)]
    rw [show (i + m) = (⟨i.1 + m.1 - 256, by omega⟩ : Fin 256) from Fin.ext hv']; ring

theorem rmul_self_eq {a : Fin 256 → ℝ} (ha : SA a) (m : Fin 256) :
    rmul a a m = ∑ i ∈ range 256, (if h : i < 256 then a ⟨i, h⟩ else 0) * Aext a (i + m.1) := by
  have hT : (nega a)ᵀ = nega a := ha
  have e1 : rmul a a m = ∑ j, nega a j m * a j := by
    unfold rmul
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hT j) m
    simp only [Matrix.transpose_apply] at this
    rw [this]
  rw [e1, ← Equiv.sum_comp (Equiv.addRight m) (fun j => nega a j m * a j)]
  simp only [Equiv.coe_addRight, rmul_self_term]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < 256 then a ⟨i, h⟩ else 0) * Aext a (i + m.1)) 256]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

theorem square_eq (s : ℝ) (hs : s ≠ 0) (e : Array ℤ) (m : Fin 256) :
    rmul (toR s e) (toR s e) m = (square e m.1 : ℝ) / s ^ 2 := by
  rw [rmul_self_eq (SA_toR s e), square]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < 256 := Finset.mem_range.1 hi
  rw [dif_pos hi', ← ext_eq s e (i + m.1) (by omega), pow_two]
  have := ext_eq s e i (by omega)
  simp only [Aext, dif_pos hi'] at this
  rw [← this]
  field_simp

end Rime.Lemmas.Hybrids.C
