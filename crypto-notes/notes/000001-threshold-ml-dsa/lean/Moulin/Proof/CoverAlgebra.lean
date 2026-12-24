import Moulin.Statement.Cover
import Moulin.Proof.Uniform
/-! # The algebra of the MAC check and the cover

`Ext` is the value of a polynomial of degree below 3. If `δ` is not 0, this polynomial has two roots at most. So 427 of
the 429 points are left, and the powers of 427 distinct points form an invertible matrix. -/
noncomputable section
namespace Moulin.Cover
open Classical Common Finset Function Polynomial Moulin.Proof

theorem fieldSize : FieldSize := by
  rw [FieldSize, ← Nat.card_eq_fintype_card, Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem point_inj {i j : ℕ} (hi : i < 429) (hj : j < 429) (h : point i = point j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by unfold P; omega), Nat.mod_eq_of_lt (by unfold P; omega)] at this
  omega
theorem point_three : Injective fun i : Fin 3 => point i := fun i j h => Fin.ext (point_inj (by omega) (by omega) h)
theorem point_all : Injective fun i : Fin 429 => point i := fun i j h => Fin.ext (point_inj i.2 j.2 h)

theorem extend_add (a a' : F) (x : Fp) : extend (a + a') x = extend a x + extend a' x := by
  simp only [extend, map_add, Pi.add_apply, mul_add, sum_add_distrib]
theorem extend_zero (x : Fp) : extend 0 x = 0 := by simp only [extend, map_zero, Pi.zero_apply, mul_zero, sum_const_zero]
/-- The polynomial of degree below 3 that takes the coordinates of `a` at 1, 2 and 3. -/
def extPoly (a : F) : Fp[X] := Lagrange.interpolate univ (fun i : Fin 3 => point i) (coords a)
theorem extend_eq_eval (a : F) (x : Fp) : extend a x = (extPoly a).eval x := by
  simp only [extend, extPoly, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, eval_finsetSum, eval_mul,
    eval_prod, eval_C, eval_sub, eval_X, div_eq_inv_mul, mul_comm (coords a _)]
theorem extend_point (a : F) (i : Fin 3) : extend a (point i) = coords a i := by
  rw [extend_eq_eval]; exact Lagrange.eval_interpolate_at_node _ point_three.injOn (mem_univ i)
theorem eq_zero_of_three {v : F} (Z : Finset (Fin 429)) (hZ : 3 ≤ #Z) (h : ∀ i ∈ Z, extend v (point i) = 0) : v = 0 := by
  have hp : extPoly v = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero Z point_all.injOn ?_ fun i hi => (extend_eq_eval _ _).symm.trans (h i hi)
    refine (Lagrange.degree_interpolate_lt _ point_three.injOn).trans_le ?_
    rw [card_univ, Fintype.card_fin]; exact_mod_cast hZ
  refine coords.map_eq_zero_iff.1 (funext fun i => ?_)
  rw [← extend_point v i, extend_eq_eval, hp, eval_zero]; rfl
theorem exists_points {v : F} (hv : v ≠ 0) : ∃ f : Fin 427 → Fin 429, Injective f ∧ ∀ j, extend v (point (f j)) ≠ 0 := by
  have h1 : #{i : Fin 429 | extend v (point i) = 0} < 3 :=
    not_le.1 fun h => hv (eq_zero_of_three _ h fun i hi => (mem_filter.1 hi).2)
  have h2 := card_filter_add_card_filter_not (s := univ) fun i : Fin 429 => extend v (point i) = 0
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : 427 ≤ #{i : Fin 429 | ¬ extend v (point i) = 0} := by omega
  exact ⟨orderEmbOfCardLe _ h3, (orderEmbOfCardLe _ h3).injective, fun j => (mem_filter.1 (orderEmbOfCardLe_mem _ h3 j)).2⟩

theorem spread_add (x x' : Fin 429 → F) : spread (x + x') = spread x + spread x' := by
  funext n; simp only [spread, Pi.add_apply, map_add, mul_add, sum_add_distrib]
theorem cover_zero (Δ : Fin 429 → F) : cover 0 Δ = 0 := by
  funext n; simp only [cover, spread, extend_zero, zero_smul, map_zero, Pi.zero_apply, mul_zero, sum_const_zero]
theorem cover_add (v : F) (Δ Δ' : Fin 429 → F) : cover v (Δ + Δ') = cover v Δ + cover v Δ' := by
  simp only [cover, Pi.add_apply, smul_add]; exact spread_add _ _
/-- Let `n` of the points `p` be distinct and have weights `c` other than 0. Then the weighted sums of the first `n` powers
take every value. -/
theorem powers_onto {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (p c : ι → K) (f : Fin n → ι) (hf : Injective (p ∘ f))
    (hc : ∀ j, c (f j) ≠ 0) (τ : Fin n → K) : ∃ β : ι → K, ∀ g : Fin n, ∑ i, p i ^ g.val * (c i * β i) = τ g := by
  have hu : IsUnit (Matrix.vandermonde (p ∘ f)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.2 hf))
  obtain ⟨b, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hu τ
  refine ⟨fun i => ∑ j, if f j = i then b j / c i else 0, fun g => ?_⟩
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Function.comp_apply]
  exact sum_congr rfl fun j _ => by field_simp [hc j]
theorem cover_onto {v : F} (hv : v ≠ 0) : Surjective (cover v) := fun y => by
  obtain ⟨f, hf, hc⟩ := exists_points hv
  choose β hβ using fun l : Fin 3 => powers_onto (fun i : Fin 429 => point i) (fun i => extend v (point i)) f
    (point_all.comp hf) hc fun g => if h : 427 * l.val + g.val < 5 * 256 then y ⟨_, h⟩ else 0
  refine ⟨fun i => coords.symm fun l => β l i, funext fun n => ?_⟩
  have hn := n.2
  have e : 427 * (Fin.ofNat 3 (n.val / 427)).val + n.val % 427 = n.val := by rw [Fin.val_ofNat]; omega
  have := hβ (.ofNat 3 (n / 427)) ⟨n % 427, Nat.mod_lt _ (by norm_num)⟩
  simp only [e, n.2, dif_pos] at this
  simpa only [cover, spread, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
theorem hides : Hides := ⟨cover_zero, fun δ h => map_unif_onto (AddMonoidHom.mk' (cover δ) (cover_add δ)) (cover_onto h)⟩

theorem macCheck : MacCheck := fun Rows _ e he => by
  refine map_unif_onto (AddMonoidHom.mk' (fun a : Rows → F => ∑ i, a i * e i) fun a a' => ?_) fun y => ?_
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
  · obtain ⟨j, hj⟩ := ne_iff.1 he
    refine ⟨Pi.single j (y / e j), ?_⟩
    simp only [AddMonoidHom.mk'_apply, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact div_mul_cancel₀ _ hj

section
variable {Rows : Type} [Fintype Rows] {κ : Rows → Type} [∀ ρ, Fintype (κ ρ)] (c : (ρ : Rows) → Claim (κ ρ)) (sum : F)
theorem masked_add (S S' : Shares κ) : (S + S').masked c = S.masked c + S'.masked c := by
  simp only [Shares.masked, Claim.check, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib, sum_sub_distrib]
  ring
omit [Fintype Rows] [∀ ρ, Fintype (κ ρ)] in
theorem shares_cover_add (S S' : Shares κ) : (S + S').cover sum = S.cover sum + S'.cover sum := by
  rw [Shares.cover, Shares.cover, Shares.cover, ← spread_add]
  refine congrArg spread (funext fun j => ?_)
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]; abel
theorem masked_total {M : Type} [CommRing M] [Algebra M F] (m : (ρ : Rows) → κ ρ → M) (K : Keys Rows) : (total m K : Shares κ).masked c = ∑ ρ, K.1 ρ * (c ρ).error (m ρ) - K.2.1 := by
  simp only [Shares.masked, Claim.check, Claim.error, total, mul_smul_comm, mul_comm (K.1 _), sub_mul, sum_mul, smul_mul_assoc]
omit [Fintype Rows] [∀ ρ, Fintype (κ ρ)] in
theorem cover_total {M : Type} [CommRing M] [Algebra M F] (m : (ρ : Rows) → κ ρ → M) (K : Keys Rows) : (total m K : Shares κ).cover sum = cover (K.2.1 + sum) K.2.2 := by
  simp only [Shares.cover, cover, total, extend_add, add_smul]
theorem masked_sub (S S' : Shares κ) : (S - S').masked c = S.masked c - S'.masked c := by
  rw [eq_sub_iff_add_eq, ← masked_add, sub_add_cancel]
omit [Fintype Rows] [∀ ρ, Fintype (κ ρ)] in
theorem shares_cover_sub (S S' : Shares κ) : (S - S').cover sum = S.cover sum - S'.cover sum := by
  rw [eq_sub_iff_add_eq, ← shares_cover_add, sub_add_cancel]
end
theorem sums : Sums := fun _ _ _ _ c sum =>
  ⟨fun S S' => ⟨masked_add c S S', shares_cover_add sum S S'⟩, fun _ _ _ m K => ⟨masked_total c m K, cover_total sum m K⟩⟩

theorem acceptBit : AcceptBit := fun ρ v r => by
  have hr : r.val / 2 ^ 37 < 120 := by have := ZMod.val_lt r; unfold P at this; omega
  have e (j : Fin 120) : (r.val / 2 ^ 37 = j) = (j = ⟨_, hr⟩) := propext ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  simp only [Claim.error, e, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, Accepts]
  by_cases h : Admitted ρ v (r.val / 2 ^ 37)
  · simp only [h, if_true, sub_self]
  · simp only [h, if_false, zero_sub, neg_eq_zero, one_ne_zero]

theorem openedDigits : OpenedDigits := fun mw dw W => by
  have e : ∑ l, mw l • basis l = coords.symm mw := (basis.equivFun_symm_apply mw).symm
  rw [Claim.error, e, sub_eq_zero, coords.symm.injective.eq_iff, eq_sub_iff_add_eq', eq_comm]
theorem openedValue : OpenedValue := fun κ _ a m v₀ v => by
  have e : ∑ k, m k • algebraMap Fp F (a k) = algebraMap Fp F (∑ k, a k * m k) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_comm]
  rw [Claim.error, e, sub_eq_zero, (algebraMap Fp F).injective.eq_iff, eq_sub_iff_add_eq', eq_comm]
theorem numbers : Numbers := by unfold Numbers P; norm_num

theorem coords_symm (a : Fin 3 → Fp) : coords.symm a = ∑ l, a l • AdjoinRoot.root (X ^ 3 - C 7 : Fp[X]) ^ l.val := by
  rw [show coords.symm a = basis.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [basis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl
theorem fieldProduct : FieldProduct := fun x y => by
  intro a b
  have hY : AdjoinRoot.root (X ^ 3 - C 7 : Fp[X]) ^ 3 = 7 := by
    rw [root_X_pow_sub_C_pow]; exact map_ofNat _ 7
  rw [← coords.symm_apply_apply x, ← coords.symm_apply_apply y, ← LinearEquiv.eq_symm_apply]
  simp only [coords_symm, Fin.sum_univ_three, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two]
  generalize algebraMap Fp F = f
  generalize AdjoinRoot.root (X ^ 3 - C 7 : Fp[X]) = Y at *
  linear_combination (f (a 1) * f (b 2) + f (a 2) * f (b 1) + f (a 2) * f (b 2) * Y) * hY

theorem loading : Loading := fun ι k => by
  refine ⟨fun χ j => by simp [loadError], fun a e t ha χ χ' h h' => ?_, fun χ e t hx h => ?_⟩
  · obtain ⟨j, hj⟩ := ne_iff.1 ha
    refine mul_right_cancel₀ hj ?_
    have h1 := h j; have h2 := h' j; unfold loadError at h1 h2
    linear_combination h1 - h2
  · have ht (j) : t j = e * k j := by have := h j; simp only [loadError, Pi.zero_apply] at this; linear_combination -this
    have he : e ≠ 0 := fun h0 => hx (Prod.ext h0 (funext fun j => (ht j).trans (by rw [h0, zero_mul]; rfl)))
    funext j; rw [ht, mul_div_cancel_left₀ _ he]
end Moulin.Cover
