import Ml87.Glaze.Moulin.Proof.Engine.FormLawSecrets
-- A copy of `Moulin.Proof.Engine.FormLawMod`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {Q' ι : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))
attribute [local irreducible] family elt

theorem below_eq {N : ℕ} [hN : NeZero N] :
    lawOf a (below N : Prog Q' R ℤ) = (PMF.uniformOfFintype (Fin N)).map fun i => (i.val : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.ne; omega⟩
  show (PMF.uniformOfFintype (Fin (n + 1))).bind (fun i => PMF.pure (i.val : ℤ)) = _
  rfl
theorem uniform_snd {K M : ℕ} [NeZero K] [NeZero M] :
    (PMF.uniformOfFintype (Fin K × Fin M)).map Prod.snd = PMF.uniformOfFintype (Fin M) := by
  refine PMF.ext fun b => ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_ite_eq _ _ _]
  simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hK : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  rw [ENNReal.mul_inv (Or.inl hK) (Or.inl (ENNReal.natCast_ne_top K)), ← mul_assoc,
    ENNReal.mul_inv_cancel hK (ENNReal.natCast_ne_top K), one_mul]
theorem below_mod {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    (lawOf a (below (K * M) : Prog Q' R ℤ)).map (fun z : ℤ => z % (M : ℤ)) = lawOf a (below M) := by
  have : NeZero K := ⟨by omega⟩; have : NeZero M := ⟨by omega⟩
  rw [below_eq a, below_eq a, PMF.map_comp]
  have hU : PMF.uniformOfFintype (Fin (K * M)) = (PMF.uniformOfFintype (Fin K × Fin M)).map finProdFinEquiv := by
    refine PMF.ext fun y => ?_
    rw [Base.map_apply_equiv, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]; simp
  rw [hU, PMF.map_comp, ← uniform_snd (K := K) (M := M), PMF.map_comp]
  congr 1; funext x
  simp only [Function.comp_apply, finProdFinEquiv_apply_val]
  push_cast
  rw [Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2.isLt)
theorem co_pos_poly {d M : ℕ} (v : Fin (16384 / d) → ℤ) (i : ℕ) (hi : i < 16384) :
    co (pos M (poly d (nth v))) i = co (poly d (nth v)) i % M := by
  rw [pos, co_onCo, if_pos hi]
theorem co_poly_emod {d M : ℕ} (v : Fin (16384 / d) → ℤ) (i : ℕ) :
    co (poly d (nth v)) i % M = co (poly d (nth fun i => v i % M)) i := by
  rw [co_poly, co_poly]
  split_ifs with h
  · rw [nth_at _ h.2, nth_at _ h.2]
  · simp
theorem pos_poly {d M : ℕ} (v : Fin (16384 / d) → ℤ) :
    pos M (poly d (nth v)) = poly d (nth fun i => v i % M) := by
  apply ext_co
  intro i hi
  rw [co_pos_poly v i hi, co_poly_emod v i]
theorem elt_below_mod {d K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    (lawOf a (elt d (below (K * M)) : Prog Q' R O)).map (pos M) = lawOf a (elt d (below M)) := by
  rw [lawOf_elt_family, lawOf_elt_family, PMF.map_comp]
  have h2 : lawOf a (family fun _ : Fin (16384 / d) => (fun z : ℤ => z % (M : ℤ)) <$> (below (K * M) : Prog Q' R ℤ)) =
      lawOf a (family fun _ : Fin (16384 / d) => (below M : Prog Q' R ℤ)) :=
    lawOf_family_congr _ _ fun _ => by rw [lawOf_map, below_mod a hK hM]
  rw [← h2, lawOf_family_map, PMF.map_comp]
  simp only [Function.comp_def, pos_poly]
theorem pos_pos {M N : ℕ} (hMN : M ∣ N) (x : O) : pos M (pos N x) = pos M x := by
  refine ext_co fun i hi => ?_
  rw [pos, pos, co_onCo, co_onCo, co_onCo, if_pos hi, if_pos hi, if_pos hi]
  exact Int.emod_emod_of_dvd _ (by exact_mod_cast hMN)
end Moulin.Engine.Hiding
