import MoulinUnaided.Proof.Box.AlgField
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Alg
open Classical Finset Function Polynomial Common
open Common (Vec unif)
open scoped ENNReal

theorem spot_inj {i j : ℕ} (hi : i < 429) (hj : j < 429) (h : spot i = spot j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by unfold Moulin.P; omega), Nat.mod_eq_of_lt (by unfold Moulin.P; omega)] at this
  omega
theorem spot_three : Injective fun i : Fin 3 => spot i := fun i j h => Fin.ext (spot_inj (by omega) (by omega) h)
theorem spot_all : Injective fun i : Fin 429 => spot i := fun i j h => Fin.ext (spot_inj i.2 j.2 h)

section
variable {S : Type} [AddCommGroup S] [Module Fp S]
theorem ext_add (a a' : Fin 3 → S) (x : Fp) : ext (a + a') x = ext a x + ext a' x := by
  simp only [ext, Pi.add_apply, smul_add, sum_add_distrib]
theorem ext_smul (c : Fp) (a : Fin 3 → S) (x : Fp) : ext (c • a) x = c • ext a x := by
  simp only [ext, Pi.smul_apply, smul_sum, smul_comm c]
theorem ext_zero (x : Fp) : ext (0 : Fin 3 → S) x = 0 := by simp only [ext, Pi.zero_apply, smul_zero, sum_const_zero]
end
def extPoly (a : Fin 3 → Fp) : Fp[X] := Lagrange.interpolate univ (fun i : Fin 3 => spot i) a
theorem ext_eq_eval (a : Fin 3 → Fp) (x : Fp) : ext a x = (extPoly a).eval x := by
  simp only [ext, extPoly, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finsetSum, eval_mul,
    eval_prod, eval_C, eval_sub, eval_X, div_eq_inv_mul, smul_eq_mul, mul_comm (a _)]
theorem ext_at_spot (a : Fin 3 → Fp) (i : Fin 3) : ext a (spot i) = a i := by
  rw [ext_eq_eval]; exact Lagrange.eval_interpolate_at_node a spot_three.injOn (mem_univ i)
theorem eq_zero_of_three {v : Fin 3 → Fp} (Z : Finset (Fin 429)) (hZ : 3 ≤ #Z) (h : ∀ i ∈ Z, ext v (spot i) = 0) :
    v = 0 := by
  have hp : extPoly v = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero Z spot_all.injOn ?_ fun i hi => (ext_eq_eval _ _).symm.trans (h i hi)
    refine (Lagrange.degree_interpolate_lt v spot_three.injOn).trans_le ?_
    rw [card_univ, Fintype.card_fin]; exact_mod_cast hZ
  funext i; rw [← ext_at_spot v i, ext_eq_eval, hp, eval_zero]; rfl
theorem exists_points {v : Fin 3 → Fp} (hv : v ≠ 0) :
    ∃ f : Fin 427 → Fin 429, Injective f ∧ ∀ j, ext v (spot (f j)) ≠ 0 := by
  have h1 : #{i : Fin 429 | ext v (spot i) = 0} < 3 :=
    not_le.1 fun h => hv (eq_zero_of_three _ h fun i hi => (mem_filter.1 hi).2)
  have h2 := card_filter_add_card_filter_not (s := univ) fun i : Fin 429 => ext v (spot i) = 0
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : 427 ≤ #{i : Fin 429 | ¬ ext v (spot i) = 0} := by omega
  exact ⟨orderEmbOfCardLe _ h3, (orderEmbOfCardLe _ h3).injective, fun j => (mem_filter.1 (orderEmbOfCardLe_mem _ h3 j)).2⟩

theorem lay_add (x x' : Fin 429 → Moulin.F) : lay (x + x') = lay x + lay x' := by
  funext n; simp only [lay, Pi.add_apply, map_add, mul_add, sum_add_distrib]
theorem lay_zero : lay 0 = 0 := by
  funext n; simp only [lay, Pi.zero_apply, map_zero, mul_zero, sum_const_zero]
theorem cov_zero (α : Fin 429 → Moulin.F) : cov 0 α = 0 := by
  simp only [cov, map_zero, ext_zero, zero_smul]; exact lay_zero
theorem cov_add (v : Moulin.F) (α α' : Fin 429 → Moulin.F) : cov v (α + α') = cov v α + cov v α' := by
  simp only [cov, Pi.add_apply, smul_add]; exact lay_add _ _
theorem powers_onto {F ι : Type} [Field F] [Fintype ι] {n : ℕ} (p c : ι → F) (f : Fin n → ι) (hf : Injective (p ∘ f))
    (hc : ∀ j, c (f j) ≠ 0) (τ : Fin n → F) : ∃ β : ι → F, ∀ g : Fin n, ∑ i, p i ^ g.val * (c i * β i) = τ g := by
  have hu : IsUnit (Matrix.vandermonde (p ∘ f)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.2 hf))
  obtain ⟨b, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hu τ
  refine ⟨fun i => ∑ j, if f j = i then b j / c i else 0, fun g => ?_⟩
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Function.comp_apply]
  exact sum_congr rfl fun j _ => by field_simp [hc j]
theorem cov_onto {v : Moulin.F} (hv : v ≠ 0) : Surjective (cov v) := fun y => by
  obtain ⟨f, hf, hc⟩ := exists_points (mt coords.map_eq_zero_iff.1 hv)
  choose β hβ using fun l : Fin 3 => powers_onto (fun i : Fin 429 => spot i) (fun i => ext (coords v) (spot i)) f
    (spot_all.comp hf) hc fun g => nth y (427 * l.val + g.val)
  refine ⟨fun i => Proof.elem fun l => β l i, funext fun n => ?_⟩
  have hn := n.2
  have e : 427 * (Fin.ofNat 3 (n.val / 427)).val + n.val % 427 = n.val := by rw [Fin.val_ofNat]; omega
  have := hβ (.ofNat 3 (n / 427)) ⟨n % 427, Nat.mod_lt _ (by norm_num)⟩
  simp only [e, nth, n.2, dif_pos] at this
  simpa only [cov, lay, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
theorem _root_.MoulinUnaided.Box.coversHold : Covers := ⟨fun c a a' x => by rw [ext_add, ext_smul, smul_eq_mul], ext_at_spot, lay_add, cov_zero,
  fun v hv F => avg_unif_onto (AddMonoidHom.mk' (cov v) (cov_add v)) (cov_onto hv) F⟩
end MoulinUnaided.Box.Alg
