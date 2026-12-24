import Aggregate.Inner.Proof.ListBound.Factor
import Aggregate.Inner.Proof.ListBound.Interp

namespace Aggregate.Circuit.ListBound
open Polynomial

theorem factorBound_add (n D A l B b h b' h' : ℕ) :
    factorBound n D A l B (b + b') (h + h') = factorBound n D A l B b h + factorBound n D A l B b' h' := by
  unfold factorBound; push_cast; ring

section
variable {F ι : Type*} [Field F] [Fintype ι]

theorem factorBound_nonneg (n D A l B b h : ℕ) (hDA : D < A) (hAn : A ≤ n) (hB : 1 ≤ B) :
    0 ≤ factorBound n D A l B b h := by
  have h1 : (D : ℚ) + 1 ≤ A := by exact_mod_cast hDA
  have h2 : (A : ℚ) ≤ n := by exact_mod_cast hAn
  have h3 : (1 : ℚ) ≤ B := by exact_mod_cast hB
  have hc : (0 : ℚ) ≤ ((n : ℚ) - D) / ((A : ℚ) - D) := div_nonneg (by linarith) (by linarith)
  have h4 : (0 : ℚ) ≤ (n : ℚ) - D - 1 := by linarith
  have h5 : (0 : ℚ) ≤ 2 * (B : ℚ) - 1 := by linarith
  unfold factorBound; positivity

theorem all_factors [Infinite F] (ω : ι → F) (hω : Function.Injective ω) (D A l B : ℕ)
    (hD : 1 ≤ D) (hDA : D < A) (hAn : A ≤ Fintype.card ι) (hB : 1 ≤ B) (u : ℕ → ι → F)
    (p : F → F[X]) (S : F → Finset ι) (Q : F[X][X][X]) :
    Q ≠ 0 → Q.natDegree ≤ B → ∀ Z : Finset F, (∀ z ∈ Z, Witness ω D A l u p S z) →
      (∀ z ∈ Z, evalEval (C z) (p z) Q = 0) →
      (Z.card : ℚ) ≤ factorBound (Fintype.card ι) D A l B Q.natDegree (degZ Q) := by
  classical
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact absurd rfl h
  | unit Q hu =>
    intro _ _ Z _ hz
    have : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz' =>
      (hu.map (evalEvalRingHom (C z) (p z))).ne_zero (hz z hz')
    rw [this]
    simpa using factorBound_nonneg _ D A l B _ _ hDA hAn hB
  | mul a i ha hi ih =>
    intro _ hdeg Z hW hz
    rw [natDegree_mul hi.ne_zero ha] at hdeg ⊢
    rw [degZ_mul hi.ne_zero ha, factorBound_add]
    have h1 := irred_factor ω hω D A l B hD hDA hAn hB u p S i hi (by omega)
      (Z.filter fun z => evalEval (C z) (p z) i = 0)
      (fun z hz' => hW z (Finset.mem_filter.1 hz').1) (fun z hz' => (Finset.mem_filter.1 hz').2)
    have h2 := ih ha (by omega) (Z.filter fun z => ¬ evalEval (C z) (p z) i = 0)
      (fun z hz' => hW z (Finset.mem_filter.1 hz').1) (fun z hz' => by
        have := hz z (Finset.mem_filter.1 hz').1
        rw [evalEval_mul, mul_eq_zero] at this
        exact this.resolve_left (Finset.mem_filter.1 hz').2)
    rw [← Finset.card_filter_add_card_filter_not (s := Z) (fun z => evalEval (C z) (p z) i = 0), Nat.cast_add]
    linarith

structure Params (n D A l m B H M : ℕ) : Prop where
  hD : 1 ≤ D
  hDA : D < A
  hAn : A ≤ n
  hl : 1 ≤ l
  hm : 1 ≤ m
  hB : 1 ≤ B
  hH : 1 ≤ H
  hM : 1 ≤ M
  hMA : M ≤ m * A
  hDB : D * B < M
  hlB : l * B ≤ H
  hmB : m - 1 ≤ B
  hN : n * ∑ b ∈ Finset.range m, (m - b) * (H + 1 - l * b)
        < ∑ j ∈ Finset.range (B + 1), (M - D * j) * (H + 1 - l * j)

theorem mca_infinite [Infinite F] (ω : ι → F) (hω : Function.Injective ω) {D A l m B H M : ℕ}
    (P : Params (Fintype.card ι) D A l m B H M) (u : ℕ → ι → F)
    (Z : Finset F) (hZ : ∀ z ∈ Z, Exceptional ω D A l u z) :
    (Z.card : ℚ) ≤ mcaBound (Fintype.card ι) D A l B H := by
  classical
  obtain ⟨Q, hQ0, hQB, hQH, hQ⟩ := interp ω hω D A l m B H M P.hMA P.hDB P.hlB (by have := P.hmB; omega) P.hN u
  have : ∀ z, ∃ (pz : F[X]) (Sz : Finset ι), z ∈ Z → A ≤ Sz.card ∧ pz.natDegree ≤ D ∧
      (∀ x ∈ Sz, pz.eval (ω x) = (uZ u l x).eval z) ∧ ¬ ∀ j ≤ l, InCode ω D Sz (u j) := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨S, h1, ⟨p, h2, h3⟩, h4⟩ := hZ z hz
      exact ⟨p, S, fun _ => ⟨h1, h2, fun x hx => by rw [h3 x hx, eval_uZ], h4⟩⟩
    · exact ⟨0, ∅, fun h => absurd h hz⟩
  choose p S hpS using this
  have h := all_factors ω hω D A l B P.hD P.hDA P.hAn P.hB u p S Q hQ0 hQB Z
    (fun z hz => ⟨(hpS z hz).1, (hpS z hz).2.1, (hpS z hz).2.2.1, (hpS z hz).2.2.2⟩)
    (fun z hz => hQ z (p z) (S z) (hpS z hz).1 (hpS z hz).2.1 (hpS z hz).2.2.1)
  have hadd := factorBound_add (Fintype.card ι) D A l B Q.natDegree (degZ Q) (B - Q.natDegree) (H - degZ Q)
  rw [Nat.add_sub_cancel' hQB, Nat.add_sub_cancel' hQH] at hadd
  have hnn := factorBound_nonneg (Fintype.card ι) D A l B (B - Q.natDegree) (H - degZ Q) P.hDA P.hAn P.hB
  have : mcaBound (Fintype.card ι) D A l B H = factorBound (Fintype.card ι) D A l B B H := rfl
  linarith

def InCodeW {W : Type*} (ω : ι → F) (D : ℕ) (S : Finset ι) (f : ι → W → F) : Prop :=
  ∀ c, InCode ω D S fun x => f x c

def ExceptionalW {W : Type*} (ω : ι → F) (D A l : ℕ) (u : ℕ → ι → W → F) (z : F) : Prop :=
  ∃ S : Finset ι, A ≤ S.card ∧
    InCodeW ω D S (fun x c => ∑ j ∈ Finset.range (l + 1), z ^ j * u j x c) ∧
    ¬ ∀ j ≤ l, InCodeW ω D S (u j)

omit [Fintype ι] in
theorem exceptional_pack {W K : Type*} [Fintype W] [Field K] [Algebra F K] (bs : W → K)
    (hbs : LinearIndependent F bs) (ω : ι → F) (D A l : ℕ) (u : ℕ → ι → W → F) (z : F)
    (hz : ExceptionalW ω D A l u z) :
    Exceptional (fun x => algebraMap F K (ω x)) D A l (fun j x => ∑ c, u j x c • bs c) (algebraMap F K z) := by
  classical
  obtain ⟨S, hS, hin, hout⟩ := hz
  refine ⟨S, hS, ?_, fun hall => hout fun j hj c => ?_⟩
  · choose p hp hpe using hin
    refine ⟨∑ c, C (bs c) * (p c).map (algebraMap F K), ?_, fun x hx => ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun c _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hp c))
    · simp only [eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply,
        coe_aeval_eq_eval, hpe _ x hx, map_sum, map_mul, map_pow, Finset.mul_sum, Algebra.smul_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ·
    obtain ⟨π, hπ⟩ : ∃ π : K →ₗ[F] F, ∀ c', π (bs c') = if c' = c then 1 else 0 := by
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination F bs)
        (LinearMap.ker_eq_bot.2 hbs)
      refine ⟨(Finsupp.lapply c).comp g, fun c' => ?_⟩
      have := LinearMap.congr_fun hg (Finsupp.single c' 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
      simp [this, Finsupp.single_apply]
    obtain ⟨v, hv, hve⟩ := hall j hj
    refine ⟨∑ i ∈ Finset.range (D + 1), C (π (v.coeff i)) * X ^ i, ?_, fun x hx => ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hi)
    · have h1 := congrArg π (hve x hx)
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hv), map_sum, map_sum] at h1
      have h2 : ∀ i, π (v.coeff i * algebraMap F K (ω x) ^ i) = π (v.coeff i) * ω x ^ i := fun i => by
        rw [← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      simp only [h2, map_smul, hπ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at h1
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact h1

theorem mca_interleaved {W : Type*} [Fintype W] (ω : ι → F) (hω : Function.Injective ω) {D A l m B H M : ℕ}
    (P : Params (Fintype.card ι) D A l m B H M) (u : ℕ → ι → W → F)
    (Z : Finset F) (hZ : ∀ z ∈ Z, ExceptionalW ω D A l u z) :
    (Z.card : ℚ) ≤ mcaBound (Fintype.card ι) D A l B H := by
  classical
  let K := FractionRing F[X]
  have hinj : Function.Injective (algebraMap F[X] K) := IsFractionRing.injective _ _
  have : Infinite K := Infinite.of_injective _ hinj
  let e := Fintype.equivFin W
  let bs : W → K := fun c => algebraMap F[X] K (X ^ (e c : ℕ))
  have hbs : LinearIndependent F bs := by
    have h1 : LinearIndependent F fun i : ℕ => (X ^ i : F[X]) := by
      have := (basisMonomials F).linearIndependent
      simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using this
    have h2 := h1.comp (fun c : W => (e c : ℕ)) (Fin.val_injective.comp e.injective)
    exact h2.map' (IsScalarTower.toAlgHom F F[X] K).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hFK : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have := mca_infinite (fun x => algebraMap F K (ω x)) (hFK.comp hω) P (fun j x => ∑ c, u j x c • bs c)
    (Z.image (algebraMap F K)) (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      exact exceptional_pack bs hbs ω D A l u z' (hZ z' hz'))
  rwa [Finset.card_image_of_injective _ hFK] at this

end
end Aggregate.Circuit.ListBound
