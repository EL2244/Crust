import Ml87.Glaze.Moulin.Engine.Simulator
-- A copy of `Moulin.Proof.Engine.HintRing`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ}

omit [Fintype ι] in
theorem build_add (x y : Coord d → ℤ) : build (x + y) = build x + build y := by
  funext i
  simp only [build, poly, Pi.add_apply, ← sum_add_distrib, ← add_smul]
  refine sum_congr rfl fun n _ => ?_
  congr 1; unfold nth; split_ifs <;> simp
omit [Fintype ι] in
theorem build_smul (a : ℕ) (x : Coord d → ℤ) : build (a • x) = (a : ℤ) • build x := by
  funext i
  simp only [build, poly, Pi.smul_apply, smul_sum, smul_smul]
  refine sum_congr rfl fun n _ => ?_
  congr 1; unfold nth; split_ifs <;> simp
def rows (d : ι → ℕ) (d' : κ → ℕ) (f : (ι → O) → κ → O) : Matrix (Coord d') (Coord d) ℝ :=
  fun r k => co (f (build (Pi.single k 1)) r.1) (d' r.1 * r.2)
def root (d : ι → ℕ) (d' : κ → ℕ) (f : (ι → O) → κ → O) (s b : ℝ) : Matrix (Coord d') (Coord d') ℝ :=
  open scoped MatrixOrder in CFC.sqrt ((s ^ 2 - 6.25) • 1 - b • (rows d d' f * (rows d d' f)ᵀ))
variable {d' : κ → ℕ} {f : (ι → O) → κ → O}

omit [Fintype κ] in
theorem expand (hadd : ∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y)) (x : Coord d → ℤ) :
    f (build x) = ∑ k, x k • f (build (Pi.single k 1)) := by
  let φ : (Coord d → ℤ) →+ (κ → O) := AddMonoidHom.mk' (fun x => f (build x)) hadd
  have h1 : x = ∑ k, x k • (Pi.single k 1 : Coord d → ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine sum_congr rfl fun k _ => ?_
    ext j; simp [Pi.single_apply]
  change φ x = ∑ k, x k • φ (Pi.single k 1)
  conv_lhs => rw [h1]
  rw [map_sum]; simp only [map_zsmul]
omit [Fintype κ] in
theorem co_rows (hadd : ∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y)) (x : Coord d → ℤ)
    (r : Coord d') : (co (f (build x) r.1) (d' r.1 * r.2) : ℝ) = (rows d d' f *ᵥ fun k => (x k : ℝ)) r := by
  rw [expand hadd x]
  simp only [mulVec, dotProduct, rows, co, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
  push_cast
  exact sum_congr rfl fun k _ => mul_comm _ _
omit [Fintype κ] in
theorem image_rows (_hd : ∀ r, d' r ∣ 16384) (hadd : ∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y))
    (hin : ∀ x : Coord d → ℤ, ∀ r, In (d' r) (f (build x) r)) (x : Coord d → ℤ) :
    ∃ t : Coord d' → ℤ, f (build x) = build t ∧ ∀ r, (t r : ℝ) = (rows d d' f *ᵥ fun k => (x k : ℝ)) r := by
  refine ⟨fun r => co (f (build x) r.1) (d' r.1 * r.2), funext fun r => (hin x r).symm.trans ?_, co_rows hadd x⟩
  unfold strand build poly
  refine sum_congr rfl fun n hn => ?_
  simp only [nth, dif_pos (mem_range.mp hn), add_zero]

theorem sum_sq_le_len2 (hd : ∀ r, d' r ∣ 16384) (v : κ → O) :
    ∑ p : Coord d', co (v p.1) (d' p.1 * p.2) ^ 2 ≤ len2 v := by
  unfold len2
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun r _ => ?_
  have hpos : 0 < d' r := Nat.pos_of_dvd_of_pos (hd r) (by norm_num)
  rw [Fin.sum_univ_eq_sum_range fun n => co (v r) (d' r * n) ^ 2,
    ← sum_image (f := fun i => co (v r) i ^ 2) fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpos h]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hn) hpos).trans_eq (Nat.mul_div_cancel' (hd r)))

theorem nonneg_of_int {n : Type} [Fintype n] (q : (n → ℝ) → ℝ) (hq : Continuous q)
    (hhom : ∀ (c : ℝ) x, q (c • x) = c ^ 2 * q x) (h : ∀ z : n → ℤ, 0 ≤ q fun k => (z k : ℝ)) (x : n → ℝ) :
    0 ≤ q x := by
  let y : ℕ → n → ℝ := fun N => ((N : ℝ) + 1)⁻¹ • fun k => (⌊((N : ℝ) + 1) * x k⌋ : ℝ)
  have hy : ∀ N, 0 ≤ q (y N) := fun N => by
    simp only [y, hhom]; exact mul_nonneg (sq_nonneg _) (h _)
  have ht : Filter.Tendsto y Filter.atTop (nhds x) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N : ℕ => x k - ((N : ℝ) + 1)⁻¹) (h := fun _ => x k)
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds (fun N => ?_) (fun N => ?_)
    · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      simp only [y, Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div, le_div_iff₀ hN, sub_mul, inv_mul_cancel₀ hN.ne']
      have := Int.sub_one_lt_floor (((N : ℝ) + 1) * x k)
      linarith
    · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      simp only [y, Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div, div_le_iff₀ hN]
      have := Int.floor_le (((N : ℝ) + 1) * x k)
      linarith
  exact ge_of_tendsto ((hq.tendsto x).comp ht) (Filter.Eventually.of_forall hy)

theorem norm_real (hd : ∀ r, d' r ∣ 16384) (hadd : ∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y))
    {a c : ℝ}
    (hnorm : ∀ x : Coord d → ℤ, a ^ 2 * (len2 (f (build x)) : ℝ) ≤ c * ∑ k, (x k : ℝ) ^ 2) (x : Coord d → ℝ) :
    a ^ 2 * ((rows d d' f *ᵥ x) ⬝ᵥ (rows d d' f *ᵥ x)) ≤ c * (x ⬝ᵥ x) := by
  have key := nonneg_of_int (fun x => c * (x ⬝ᵥ x) - a ^ 2 * ((rows d d' f *ᵥ x) ⬝ᵥ (rows d d' f *ᵥ x)))
    (by fun_prop) (fun c' x => by simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
    (fun z => ?_) x
  · linarith
  have h1 : (rows d d' f *ᵥ fun k => (z k : ℝ)) ⬝ᵥ (rows d d' f *ᵥ fun k => (z k : ℝ)) ≤ (len2 (f (build z)) : ℝ) := by
    simp only [dotProduct, ← co_rows hadd z, ← sq]
    exact_mod_cast sum_sq_le_len2 hd (f (build z))
  have h3 : ((fun k => (z k : ℝ)) ⬝ᵥ fun k => (z k : ℝ)) = ∑ k, (z k : ℝ) ^ 2 := by simp [dotProduct, sq]
  rw [h3]
  nlinarith [hnorm z, mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]

theorem norm_transpose {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) {b τ : ℝ} (hb : 0 ≤ b) (hτ : 0 < τ)
    (h : ∀ x, b * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) ≤ τ * (x ⬝ᵥ x)) (y : m → ℝ) :
    b * ((Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y)) ≤ τ * (y ⬝ᵥ y) := by
  set u := Mᵀ *ᵥ y
  have hu : u ⬝ᵥ u = y ⬝ᵥ (M *ᵥ u) := by
    simp only [u, dotProduct_mulVec, mulVec_transpose]
  have h0 : 0 ≤ (τ • y - b • (M *ᵥ u)) ⬝ᵥ (τ • y - b • (M *ᵥ u)) := dotProduct_self_star_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (M *ᵥ u) y, ← hu] at h0
  have h1 := mul_le_mul_of_nonneg_left (h u) hb
  exact le_of_mul_le_mul_left (by nlinarith) hτ

theorem root_spec (hd : ∀ r, d' r ∣ 16384) (hadd : ∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y))
    (_hin : ∀ x : Coord d → ℤ, ∀ r, In (d' r) (f (build x) r)) {a μ s : ℝ} (hμ : 0 < μ) (hs : 3 ≤ s)
    (hnorm : ∀ x : Coord d → ℤ, a ^ 2 * (len2 (f (build x)) : ℝ) ≤ μ * (s ^ 2 - 6.25) * ∑ k, (x k : ℝ) ^ 2) :
    root d d' f s (a ^ 2 / μ) * (root d d' f s (a ^ 2 / μ))ᵀ =
      (s ^ 2 - 6.25) • 1 - (a ^ 2 / μ) • (rows d d' f * (rows d d' f)ᵀ) := by
  set M := rows d d' f
  set τ := s ^ 2 - 6.25
  have hτ : 0 < τ := by simp only [τ]; nlinarith
  have hb : 0 ≤ a ^ 2 / μ := div_nonneg (sq_nonneg a) hμ.le
  have hM : ∀ x, a ^ 2 / μ * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) ≤ τ * (x ⬝ᵥ x) := fun x => by
    have := norm_real hd hadd (c := μ * τ) hnorm x
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ]; nlinarith
  set A : Matrix (Coord d') (Coord d') ℝ := τ • 1 - (a ^ 2 / μ) • (M * Mᵀ)
  have hA : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial]
      simp [A, transpose_sub, transpose_smul, Matrix.transpose_mul]
    · have h1 := norm_transpose M hb hτ hM y
      have h2 : y ⬝ᵥ ((M * Mᵀ) *ᵥ y) = (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
      simp only [star_trivial, A, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, h2]
      linarith
  open scoped MatrixOrder in
  have hex : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
    have h0 : 0 ≤ A := hA.nonneg
    have hs : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
    have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
      have := hs.star_eq
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    rw [ht]; exact CFC.sqrt_mul_sqrt_self A h0
  exact hex
end Moulin.Engine.Hint
