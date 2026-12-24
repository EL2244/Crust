import Moulin.Proof.Engine.KerLat
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.KerCount`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Module
open scoped ENNReal
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (b : Basis (Fin n) ℤ R) {N w k D F : ℕ}

omit [IsDomain R] in
theorem null_iff_mem (M : ℕ) (x : R) : Null b M x ↔ x ∈ Ideal.span {(M : R)} := by
  rw [Ideal.mem_span_singleton']
  constructor
  · intro h
    choose c hc using h
    refine ⟨b.equivFun.symm c, b.ext_elem fun i => ?_⟩
    have e : b.repr (b.equivFun.symm c) i = c i := congrFun (b.equivFun.apply_symm_apply c) i
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, e, hc i, nsmul_eq_mul]
  · rintro ⟨z, rfl⟩ i
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
omit [IsDomain R] in
theorem repr_ofFin (a : Fin n → Fin N) (i : Fin n) : b.repr (ofFin b a) i = (a i).val :=
  congrFun (b.repr_sum_self fun i => ((a i).val : ℤ)) i
omit [IsDomain R] in
theorem residues_bijective (N : ℕ) :
    Function.Bijective fun a : Fin n → Fin (N + 1) => Ideal.Quotient.mk (Ideal.span {((N + 1 : ℕ) : R)}) (ofFin b a) := by
  constructor
  · intro a a' h
    funext i
    have h1 := (null_iff_mem b _ _).2 (Ideal.Quotient.eq.1 h) i
    rw [map_sub, Finsupp.sub_apply, repr_ofFin, repr_ofFin] at h1
    have h2 := (a i).2
    have h3 := (a' i).2
    have h4 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    ext; omega
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 (i : Fin n) := Int.emod_nonneg (b.repr z i) (b := (N + 1 : ℕ)) (by omega)
    have h1 (i : Fin n) := Int.emod_lt_of_pos (b.repr z i) (b := (N + 1 : ℕ)) (by omega)
    refine ⟨fun i => ⟨(b.repr z i % (N + 1 : ℕ)).toNat, by have := h0 i; have := h1 i; omega⟩, ?_⟩
    refine Ideal.Quotient.eq.2 ((null_iff_mem b _ _).1 fun i => ?_)
    rw [map_sub, Finsupp.sub_apply, repr_ofFin, Int.toNat_of_nonneg (h0 i)]
    exact Int.dvd_emod_sub_self
theorem mean_flat_test {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) :
    mean (unif α) (fun a => if p a then 1 else 0) = (#{a | p a} : ℝ≥0∞) / Fintype.card α := by
  unfold mean
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum, sum_boole]
  rw [mul_comm, div_eq_mul_inv]
theorem mean_flat_rows {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) :
    mean (unif (Fin k → α)) (fun A => ∏ i, g (A i)) = mean (unif α) g ^ k := by
  unfold mean
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum]
  rw [← Fintype.prod_sum fun (_ : Fin k) a => g a, mul_pow, ← ENNReal.inv_pow]
  simp
theorem card_mul_index_le (hb : Turns b) (hw : Thin b (N + 1) w) (I : Ideal R) (hN : ((N + 1 : ℕ) : R) ∈ I) {x : R}
    (hx : x ∈ I) (h0 : x ≠ 0) (hD : Box b D x) (F : ℕ) :
    #{f ∈ boxed b F | f ∈ I} * I.toAddSubgroup.index ≤ ((2 * F + D) * w) ^ n := by
  have ex : ∃ m, ∃ y ∈ I, y ≠ 0 ∧ Box b m y := ⟨D, x, hx, h0, hD⟩
  set m := Nat.find ex
  have hmD : m ≤ D := Nat.find_min' ex ⟨x, hx, h0, hD⟩
  obtain ⟨y, hy, hy0, hym⟩ := Nat.find_spec ex
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hy0 (b.ext_elem fun i => by
    have := hym i
    rw [map_zero, Finsupp.zero_apply]; omega)
  obtain ⟨z, hz, hz0, hzw⟩ := hw I hN y hy hy0 m hym
  have h1 : I.toAddSubgroup.index ≤ (w * m) ^ n := by
    have h := (index_sq_le b hb I hz hz0).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hzw n)
    rw [← pow_mul, mul_comm 2, pow_mul] at h
    exact_mod_cast (abs_le_of_sq_le_sq' h (by positivity)).2
  have h2 := card_box_le b I.toAddSubgroup hm (fun u hu hb => by
    by_contra hu0
    exact Nat.find_min ex (show m - 1 < m by omega) ⟨u, hu, hu0, hb⟩) F {f ∈ boxed b F | f ∈ I} fun u hu =>
      ⟨(mem_filter.1 hu).2, (mem_boxed b).1 (mem_filter.1 hu).1⟩
  refine (Nat.mul_le_mul h2 h1).trans ?_
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ n
  have := Nat.div_mul_le_self (2 * F) m
  calc (2 * F / m + 1) * (w * m) = (2 * F / m * m + m) * w := by ring
    _ ≤ _ := by gcongr

theorem row_le (hb : Turns b) (hw : Thin b (N + 1) w) (d : Fin k → R) (hd : ∀ e, Box b D (d e)) (h0 : d ≠ 0) :
    mean (unif (Fin k → Fin n → Fin (N + 1)))
      (fun a => if ∃ f, Box b F f ∧ Null b (N + 1) (∑ e, ofFin b (a e) * d e + f) then 1 else 0) ≤
    ((((2 * F + D) * w : ℕ) : ℝ≥0∞) / (N + 1 : ℕ)) ^ n := by
  set J := Ideal.span {((N + 1 : ℕ) : R)}
  set π := Ideal.Quotient.mk J
  let τ : (Fin n → Fin (N + 1)) ≃ R ⧸ J := .ofBijective _ (residues_bijective b N)
  let _ : Fintype (R ⧸ J) := .ofEquiv _ τ
  set H : Ideal (R ⧸ J) := Ideal.span (Set.range fun e => π (d e))
  let ψ : (Fin k → R ⧸ J) →+ H :=
    { toFun := fun a => ⟨∑ e, a e * π (d e), Ideal.mem_span_range_iff_exists_fun.2 ⟨a, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun a a' => by ext; simp [add_mul, sum_add_distrib] }
  have hψ : Function.Surjective ψ := fun h => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 h.2
    exact ⟨a, Subtype.ext ha⟩
  let p : H → Prop := fun h => ∃ f, Box b F f ∧ h.1 + π f = 0
  have e1 (a : Fin k → Fin n → Fin (N + 1)) : (∃ f, Box b F f ∧ Null b (N + 1) (∑ e, ofFin b (a e) * d e + f)) ↔
      p (ψ (Equiv.piCongrRight (fun _ => τ) a)) := by
    refine exists_congr fun f => and_congr_right fun _ => ?_
    rw [null_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum]
    simp only [map_mul]
    rfl
  simp only [e1]
  rw [mean_flat_equiv (Equiv.piCongrRight fun _ => τ) fun a => if p (ψ a) then 1 else 0,
    mean_flat_onto ψ hψ fun h => if p h then 1 else 0, mean_flat_test]
  set I := H.comap π
  obtain ⟨e, he⟩ := Function.ne_iff.1 h0
  have hN : ((N + 1 : ℕ) : R) ∈ I := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact H.zero_mem
  have h1 := card_mul_index_le b hb hw I hN (x := d e) (Ideal.subset_span ⟨e, rfl⟩) he (hd e) F
  have h2 : #{h | p h} ≤ #{f ∈ boxed b F | f ∈ I} := by
    refine (card_le_card_of_injOn (fun h : H => h.1) (fun h hh => ?_) Subtype.val_injective.injOn).trans
      (card_image_le (f := fun f => -π f))
    obtain ⟨f, hf, e⟩ := (mem_filter.1 hh).2
    refine mem_coe.2 (mem_image.2 ⟨f, mem_filter.2 ⟨(mem_boxed b).2 hf, ?_⟩, (eq_neg_of_add_eq_zero_left e).symm⟩)
    rw [Ideal.mem_comap, eq_neg_of_add_eq_zero_right e]
    exact H.neg_mem h.2
  have h3 : Fintype.card H * I.toAddSubgroup.index = (N + 1) ^ n := by
    have := H.toAddSubgroup.card_mul_index
    rw [← H.toAddSubgroup.index_comap_of_surjective (f := π.toAddMonoidHom) Ideal.Quotient.mk_surjective,
      ← Nat.card_congr τ] at this
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ] at this
    convert this using 2 <;> rfl
  have h4 : (I.toAddSubgroup.index : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [Nat.cast_eq_zero.1 h] at h3
    exact absurd h3.symm (by positivity)
  rw [← ENNReal.mul_div_mul_right _ _ h4 (ENNReal.natCast_ne_top _), ← Nat.cast_mul, ← Nat.cast_mul, h3,
    div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  gcongr
  exact (Nat.mul_le_mul_right _ h2).trans h1
theorem matrix_le (hb : Turns b) (hw : Thin b (N + 1) w) (hF : F ≤ N) :
    mean (unif (Fin k → Fin k → Fin n → Fin (N + 1)))
      (fun A => if ∀ d f : Fin k → R, (∀ i, Box b D (d i) ∧ Box b F (f i)) →
        (∀ i, Null b (N + 1) (∑ e, ofFin b (A i e) * d e + f i)) → d = 0 ∧ f = 0 then 0 else 1) ≤
    ((((2 * D + 1) * ((2 * F + D) * w) : ℕ) : ℝ≥0∞) / (N + 1 : ℕ)) ^ (n * k) := by
  set S := (Fintype.piFinset fun _ : Fin k => boxed b D).erase 0
  let g (d : Fin k → R) (a : Fin k → Fin n → Fin (N + 1)) : ℝ≥0∞ :=
    if ∃ f, Box b F f ∧ Null b (N + 1) (∑ e, ofFin b (a e) * d e + f) then 1 else 0
  refine (mean_mono _ (g' := fun A => ∑ d ∈ S, ∏ i, g d (A i)) fun A _ => ?_).trans ?_
  · split_ifs with h
    · exact zero_le
    push Not at h
    obtain ⟨d, f, hs, hn, h0⟩ := h
    have hd : d ≠ 0 := by
      rintro rfl
      refine h0 rfl (funext fun i => b.ext_elem fun j => ?_)
      have h1 := hn i j
      have h2 := (hs i).2 j
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at h1
      rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]
      exact Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d => ∏ i, g d (A i)) (fun _ _ => zero_le)
      (mem_erase.2 ⟨hd, Fintype.mem_piFinset.2 fun i => (mem_boxed b).2 (hs i).1⟩))
    exact (prod_eq_one fun i _ => if_pos ⟨f i, (hs i).2, hn i⟩).symm
  rw [mean_sum]
  simp only [mean_flat_rows]
  refine (sum_le_card_nsmul S _ ((((((2 * F + D) * w : ℕ) : ℝ≥0∞) / (N + 1 : ℕ)) ^ n) ^ k) fun d hd => ?_).trans ?_
  · exact pow_le_pow_left' (row_le b hb hw d
      (fun e => (mem_boxed b).1 (Fintype.mem_piFinset.1 (mem_erase.1 hd).2 e)) (mem_erase.1 hd).1) k
  have hS : #S ≤ (2 * D + 1) ^ (n * k) := by
    refine card_erase_le.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (card_boxed b D) k
  rw [nsmul_eq_mul, ← pow_mul, Nat.cast_mul (2 * D + 1), mul_div_assoc, mul_pow, ← Nat.cast_pow]
  gcongr
end Moulin.Engine.Ker
