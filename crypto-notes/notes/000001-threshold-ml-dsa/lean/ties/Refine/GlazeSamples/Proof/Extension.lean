import Refine.GlazeSamples.Statement.Extension
/-! # Elements of K and their coefficients -/
noncomputable section
namespace Refine.GlazeSamples.Kq
open Polynomial Finset
open Glaze (F)

theorem monic : (X ^ 5 - C 2 : F[X]).Monic := monic_X_pow_sub_C (2 : F) (by decide : 5 ≠ 0)
theorem degree_five : (X ^ 5 - C 2 : F[X]).degree = 5 := by
  have : Fact (1 < Moulin.P) := ⟨by decide⟩
  exact degree_X_pow_sub_C (by decide) _
theorem root_five : (AdjoinRoot.root _ : Kq) ^ 5 = 2 := by
  have := AdjoinRoot.eval₂_root (X ^ 5 - C 2 : F[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at this
  rw [this]; exact map_ofNat _ 2
theorem coords_add (a b : Kq) : (a + b).coords = a.coords + b.coords := by funext i; simp [coords]
theorem coords_sub (a b : Kq) : (a - b).coords = a.coords - b.coords := by funext i; simp [coords]
theorem coords_neg (a : Kq) : (-a).coords = -a.coords := by funext i; simp [coords]
theorem coords_zero : (0 : Kq).coords = 0 := by funext i; simp [coords]
theorem coords_smul (x : F) (a : Kq) : (x • a).coords = x • a.coords := by funext i; simp [coords]
theorem of_eq (v : Fin 5 → F) : Kq.of v = AdjoinRoot.mk _ (∑ i : Fin 5, monomial i.val (v i)) := by
  rw [Kq.of, map_sum]; refine sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]; rfl
theorem coords_of (v : Fin 5 → F) : (Kq.of v).coords = v := by
  have : Fact (1 < Moulin.P) := ⟨by decide⟩
  funext i
  have d : (∑ i : Fin 5, monomial i.val (v i) : F[X]).degree < (X ^ 5 - C 2 : F[X]).degree := by
    rw [degree_five]; simp only [← C_mul_X_pow_eq_monomial]; exact degree_sum_fin_lt v
  rw [coords, of_eq, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff monic).2 d, finsetSum_coeff]
  simp [coeff_monomial, Fin.val_inj]
theorem of_coords (e : Kq) : Kq.of e.coords = e := by
  have : Fact (1 < Moulin.P) := ⟨by decide⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective e
  have d : (p %ₘ (X ^ 5 - C 2 : F[X])).degree < 5 := degree_five ▸ degree_modByMonic_lt p monic
  rw [of_eq]; simp only [coords, AdjoinRoot.modByMonicHom_mk]
  rw [← AdjoinRoot.mk_leftInverse monic (AdjoinRoot.mk _ p), AdjoinRoot.modByMonicHom_mk]; congr 1
  ext n; rw [finsetSum_coeff]; simp only [coeff_monomial]
  by_cases h : n < 5
  · rw [sum_eq_single ⟨n, h⟩ (fun b _ e => if_neg fun x => e (Fin.ext x)) (by simp), if_pos rfl]
  · rw [coeff_eq_zero_of_degree_lt (d.trans_le (by exact_mod_cast not_lt.1 h))]
    exact sum_eq_zero fun b _ => if_neg (by omega)
theorem ext {a b : Kq} (h : a.coords = b.coords) : a = b := by rw [← of_coords a, h, of_coords]
theorem of_mul (u v : Fin 5 → F) : Kq.of u * Kq.of v = Kq.of fun i => ∑ j : Fin 5, (if j ≤ i then 1 else 2) * u j * v (i - j) := by
  have r := root_five
  simp only [Kq.of, Fin.sum_univ_five, Algebra.smul_def]
  generalize (AdjoinRoot.root _ : Kq) = x at r
  simp only [Fin.isValue, Fin.reduceLE, Fin.reduceSub, le_refl, if_true, if_false, map_add, map_mul, map_one, map_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    sub_zero, sub_self, Fin.zero_le]
  linear_combination (exp := 1) (algebraMap F Kq (u 1) * algebraMap F Kq (v 4) + algebraMap F Kq (u 2) * algebraMap F Kq (v 3) + algebraMap F Kq (u 3) * algebraMap F Kq (v 2) +
    algebraMap F Kq (u 4) * algebraMap F Kq (v 1) + x * (algebraMap F Kq (u 2) * algebraMap F Kq (v 4) + algebraMap F Kq (u 3) * algebraMap F Kq (v 3) +
    algebraMap F Kq (u 4) * algebraMap F Kq (v 2)) + x ^ 2 * (algebraMap F Kq (u 3) * algebraMap F Kq (v 4) + algebraMap F Kq (u 4) * algebraMap F Kq (v 3)) +
    x ^ 3 * (algebraMap F Kq (u 4) * algebraMap F Kq (v 4))) * r
theorem coords_mul (a b : Kq) : (a * b).coords = fun i => ∑ j : Fin 5, (if j ≤ i then 1 else 2) * a.coords j * b.coords (i - j) := by
  conv_lhs => rw [← of_coords a, ← of_coords b, of_mul, coords_of]
theorem coords_lift (x : F) : (algebraMap F Kq x).coords = Pi.single 0 x := by
  rw [← coords_of (Pi.single 0 x)]; congr 1; simp [Kq.of, Fin.sum_univ_five, Algebra.smul_def]
theorem coords_root (c : Fin 5) : Kq.coords (AdjoinRoot.root _ ^ c.val) = Pi.single c 1 := by
  rw [← coords_of (Pi.single c 1)]; congr 1; rw [Kq.of, sum_eq_single c (fun b _ e => by simp [e]) (by simp)]; simp

end Refine.GlazeSamples.Kq
