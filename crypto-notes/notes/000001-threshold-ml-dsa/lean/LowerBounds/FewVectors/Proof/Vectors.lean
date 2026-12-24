import LowerBounds.FewVectors.Proof.Count
/-! # The bound on the number of hidden vectors -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike Matrix
open scoped InnerProductSpace

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {N T m : ℕ}

/-- Pairs of a signer set and a member are pairs of a set outside a coalition and a member. -/
theorem pairs (hN : T ≤ N) (hm : m = N - T + 1) (f : Finset (Fin N) → Fin N → ℝ) :
    ∑ S : Sets N T, ∑ h ∈ S.1, f (insert h S.1ᶜ) h = ∑ x : Sets N m, ∑ h ∈ x.1, f x.1 h := by
  have c {k l : ℕ} (hk : k + l = N + 1) (S : Sets N k) {h : Fin N} (hh : h ∈ S.1) : #(insert h S.1ᶜ) = l := by
    have := card_pos.2 ⟨h, hh⟩
    have := card_le_univ S.1
    rw [card_insert_of_notMem (by simpa using hh), card_compl, S.2, Fintype.card_fin] at *
    omega
  have back (S : Finset (Fin N)) {h : Fin N} (hh : h ∈ S) : insert h (insert h Sᶜ)ᶜ = S := by
    ext j; by_cases e : j = h <;> simp [e, hh]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p hp => ⟨⟨insert p.2 p.1.1ᶜ, c (by omega) p.1 (mem_sigma.1 hp).2⟩, p.2⟩)
    (fun p hp => ⟨⟨insert p.2 p.1.1ᶜ, c (by omega) p.1 (mem_sigma.1 hp).2⟩, p.2⟩) (by simp) (by simp) ?_ ?_ (by simp)
  · rintro ⟨S, h⟩ hp
    simp only [back S.1 (mem_sigma.1 hp).2]
  · rintro ⟨S, h⟩ hp
    simp only [back S.1 (mem_sigma.1 hp).2]

theorem ladder_ge {q : ℕ} (hq : q ≤ N) {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ q) :
    (((N : ℝ) + 1) / (q + 1)) ^ c ≤ ladder N q c := by
  have main (n : ℕ) (hn : n + q ≤ N) : (((N : ℝ) + 1) / (N - n + 1)) ^ c ≤ ∏ t ∈ range n, ((N : ℝ) - t) / (N - t - c) := by
    induction n with
    | zero => simp [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
    | succ n ih =>
      have h1 : (n : ℝ) + 1 + q ≤ N := by exact_mod_cast hn
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have k0 : (0 : ℝ) < N - n := by linarith
      have k1 : (0 : ℝ) < N - n - c := by linarith
      have e : ((N : ℝ) + 1) / (N - (n + 1 : ℕ) + 1) = (N + 1) / (N - n + 1) * ((N - n + 1) / (N - n)) := by
        push_cast
        rw [show (N : ℝ) - (n + 1) + 1 = N - n by ring]
        field_simp
      rw [prod_range_succ, e, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul (ih (by omega)) ?_ (by positivity) (le_trans (by positivity) (ih (by omega)))
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity)]
      have a := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) - n + 1) / (N - n) by positivity)
      have b := Real.log_le_sub_one_of_pos (div_pos k1 k0)
      rw [← inv_div (N - n : ℝ), Real.log_inv] at b
      have ea : ((N : ℝ) - n + 1) / (N - n) - 1 = 1 / (N - n) := by field_simp; ring
      have eb : (((N : ℝ) - n) / (N - n - c))⁻¹ - 1 = -(c * (1 / (N - n))) := by field_simp; ring
      rw [ea] at a
      rw [eb] at b
      nlinarith [mul_le_mul_of_nonneg_left a h0]
  have := main (N - q) (by omega)
  rwa [Nat.cast_sub hq, sub_sub_cancel] at this

theorem room_mono {q : ℕ} {c c' ε : ℝ} (hε : 0 < ε) (h : c ≤ c') (hc : c' ≤ q) : room N q 1 c ε ≤ room N q 1 c' ε := by
  have e (c : ℝ) : 1 * ε ^ (1 - c / q) * (ε + q) ^ (c / q) = ε * ((ε + q) / ε) ^ (c / q) := by
    rw [Real.div_rpow (by positivity) hε.le, Real.rpow_sub hε, Real.rpow_one]
    ring
  have pos (t : ℕ) (ht : t ∈ range (N - q)) : (0 : ℝ) < N - t - c' ∧ (0 : ℝ) ≤ N - t := by
    have : (t : ℝ) + q < N := by have := mem_range.1 ht; exact_mod_cast (by omega : t + q < N)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [room, room, e, e]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ (by gcongr)) hε.le)
    (prod_le_prod₀ (fun t ht => div_nonneg (pos t ht).2 (by linarith [(pos t ht).1])) fun t ht =>
      div_le_div_of_nonneg_left (pos t ht).2 (pos t ht).1 (by linarith))
    (prod_nonneg fun t ht => div_nonneg (pos t ht).2 (by linarith [(pos t ht).1])) (by positivity)
  rw [le_div_iff₀ hε]
  linarith [Nat.cast_nonneg (α := ℝ) q]

namespace Sharing
variable (s : Sharing 𝕜 E N T)

/-- The sharing in which each party holds the span of its parts and no more. -/
def trim : Sharing 𝕜 E N T :=
  ⟨s.key, s.span, s.part, fun S _ hh => Submodule.subset_span ⟨S, hh, rfl⟩, s.sum_part⟩

theorem span_le (h : Fin N) : s.span h ≤ s.held h :=
  Submodule.span_le.2 fun _ ⟨S, hh, e⟩ => e ▸ s.part_held S h hh

theorem hidden_trim (hN : T ≤ N) : s.hidden ≤ s.trim.hidden :=
  s.trim.le_hidden hN fun _ hJ _ hu => s.hidden_le hJ (iSup₂_mono (fun j _ => s.span_le j) hu)

theorem key_mem (hN : T ≤ N) : s.key ∈ ⨆ h, s.held h := by
  obtain ⟨S⟩ := sets_nonempty hN
  rw [← s.sum_part S]
  exact Submodule.sum_mem _ fun h hh => le_iSup s.held h (s.part_held S h hh)

variable [FiniteDimensional 𝕜 E]

/-- The part of the key that a coalition lacks, scaled to length 1. -/
theorem exists_unit (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) {r : ℝ} (h0 : 0 < r) (hr : r ≤ s.hidden) :
    ∃ ψ : Finset (Fin N) → E, ∀ x, #x = m → ‖ψ x‖ = 1 ∧ (∀ j ∉ x, ψ x ∈ (s.held j)ᗮ) ∧ ψ x ∈ ⨆ h, s.held h ∧
      ∃ r' : ℝ, r ≤ r' ∧ ⟪ψ x, s.key⟫_𝕜 = r' := by
  let V (x : Finset (Fin N)) : Submodule 𝕜 E := ⨆ j ∈ xᶜ, s.held j
  let a (x : Finset (Fin N)) : E := s.key - (V x).starProjection s.key
  refine ⟨fun x => ((‖a x‖⁻¹ : ℝ) : 𝕜) • a x, fun x hx => ?_⟩
  have h1 : r ≤ ‖a x‖ := hr.trans (s.hidden_le (by rw [card_compl, Fintype.card_fin]; omega)
    ((V x).starProjection_apply_mem _))
  have h2 : 0 < ‖a x‖ := h0.trans_le h1
  have h3 : a x ∈ (V x)ᗮ := (V x).sub_starProjection_mem_orthogonal _
  refine ⟨?_, fun j hj => Submodule.smul_mem _ _ (Submodule.orthogonal_le (le_iSup₂_of_le j (mem_compl.2 hj) le_rfl) h3),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (s.key_mem hN)
      (iSup₂_le (fun j _ => le_iSup s.held j) ((V x).starProjection_apply_mem _))), ‖a x‖, h1, ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (by positivity), inv_mul_cancel₀ h2.ne']
  · have e : ⟪a x, s.key⟫_𝕜 = ((‖a x‖ ^ 2 : ℝ) : 𝕜) := by
      have z := Submodule.inner_left_of_mem_orthogonal ((V x).starProjection_apply_mem s.key) h3
      rw [ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      conv_rhs => rw [show a x = s.key - (V x).starProjection s.key from rfl, inner_sub_right]
      rw [z, sub_zero]
    rw [inner_smul_left, conj_ofReal, e, ← ofReal_mul, sq, inv_mul_cancel_left₀ h2.ne']

/-- These vectors are seen often enough, and need room. -/
theorem exists_seen (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) {r : ℝ} (h0 : 0 < r) (hr : r ≤ s.hidden) :
    0 < s.longest ∧ ∃ c : ℝ, m / (s.longest / r ^ 2) ≤ c ∧ 0 ≤ c ∧ c ≤ m ∧
      ladder N m c ≤ finrank 𝕜 (⨆ h, s.held h : Submodule 𝕜 E) ∧ ∀ ε > 0, ∀ Z > 0,
        ∑ j, (finrank 𝕜 (s.held j) : ℝ) + ε * finrank 𝕜 (⨆ h, s.held h : Submodule 𝕜 E) ≤ Z → room N m 1 c ε ≤ Z := by
  obtain ⟨ψ, hψ⟩ := s.exists_unit hT hN hm h0 hr
  let σ (x : Sets N m) : E →ₗ[𝕜] E := InnerProductSpace.rankOne 𝕜 (ψ x.1) (ψ x.1)
  have t1 (x : Sets N m) : tr (σ x) = 1 := by simp [σ, tr, InnerProductSpace.trace_rankOne, (hψ x.1 x.2).1]
  have H : States s.held σ :=
    ⟨fun x => (ContinuousLinearMap.isPositive_toLinearMap_iff _).2 (InnerProductSpace.isPositive_rankOne_self _),
      fun x => (t1 x).le, fun x j hj u => Submodule.smul_mem _ _ ((hψ x.1 x.2).2.1 j hj)⟩
  have hC : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hW : tr (∑ x, σ x) = N.choose m := by simp [tr_sum, t1]
  set c := tr (FewVectors.tests s.held * ∑ x, σ x) / N.choose m with hc
  have hg : tr (FewVectors.tests s.held * ∑ x, σ x) = c * tr (∑ x, σ x) := by rw [hW, hc, div_mul_cancel₀ _ hC.ne']
  obtain ⟨c0, c1⟩ := H.mean_mem (hW ▸ hC) hg
  have hQ (x : Sets N m) (u : E) : σ x u ∈ ⨆ h, s.held h := Submodule.smul_mem _ _ (hψ x.1 x.2).2.2.1
  have dim := H.dim (by omega) (hW ▸ hC) hg _ hQ
  rw [hW, div_self hC.ne', one_mul] at dim
  have rm (ε : ℝ) (hε : 0 < ε) (Z : ℝ) (hZ : 0 < Z) := H.room_le (by omega) (by omega) hε (hW ▸ hC) hg _ hQ hZ
  rw [hW, div_self hC.ne'] at rm
  -- the factor is at least m / c
  let z (x : Finset (Fin N)) (h : Fin N) : ℝ := ‖(s.held h).starProjection (ψ x)‖
  have seen : ∑ x : Sets N m, ∑ h ∈ x.1, z x.1 h ^ 2 = c * N.choose m := by
    rw [← hW, ← hg, mul_sum, tr_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [tr_tests, ← sum_subset (subset_univ x.1) fun j _ hj => tr_proj_zero (H.orth x j hj)]
    refine sum_congr rfl fun h _ => ?_
    have e : proj (s.held h) * σ x = InnerProductSpace.rankOne 𝕜 ((s.held h).starProjection (ψ x.1)) (ψ x.1) := by
      ext u; simp [σ]
    rw [tr, e, InnerProductSpace.trace_rankOne, ← form_proj]
    rfl
  have each (S : Sets N T) (h) (hh : h ∈ S.1) : r ≤ z (insert h S.1ᶜ) h * ‖s.part S h‖ := by
    obtain ⟨-, h2, -, r', h5, h4⟩ := hψ (insert h S.1ᶜ) (by
      rw [card_insert_of_notMem (by simpa using hh), card_compl, S.2, Fintype.card_fin, hm])
    have e : ⟪ψ (insert h S.1ᶜ), s.part S h⟫_𝕜 = r' := by
      rw [← h4, ← s.sum_part S, inner_sum, ← add_sum_erase _ _ hh, sum_eq_zero, add_zero]
      intro j hj
      exact Submodule.inner_left_of_mem_orthogonal (s.part_held S j (mem_of_mem_erase hj))
        (h2 j (by simpa [and_comm] using hj))
    rw [← (s.held h).starProjection_eq_self_iff.2 (s.part_held S h hh), ← Submodule.inner_starProjection_left_eq_right] at e
    have := re_inner_le_norm (𝕜 := 𝕜) ((s.held h).starProjection (ψ (insert h S.1ᶜ))) (s.part S h)
    rw [e, ofReal_re] at this
    exact h5.trans this
  have count : ∑ S : Sets N T, ∑ h ∈ S.1, (1 : ℝ) = m * N.choose m := by
    rw [pairs hN hm fun _ _ => 1]
    simp [fun x : Sets N m => x.2, mul_comm]
  have long : ∑ S : Sets N T, ∑ h ∈ S.1, ‖s.part S h‖ ^ 2 ≤ m * N.choose m * s.longest := by
    rw [← count, sum_mul]
    refine sum_le_sum fun S _ => ?_
    have := s.le_longest S
    rw [div_le_iff₀ (by exact_mod_cast hT)] at this
    simpa [S.2, mul_comm] using this
  have low : m * N.choose m * r ≤ ∑ S : Sets N T, ∑ h ∈ S.1, z (insert h S.1ᶜ) h * ‖s.part S h‖ := by
    rw [← count, sum_mul]
    exact sum_le_sum fun S _ => by rw [sum_mul]; exact sum_le_sum fun h hh => by rw [one_mul]; exact each S h hh
  have cs := sum_mul_sq_le_sq_mul_sq (univ.sigma fun S : Sets N T => S.1) (fun p => z (insert p.2 p.1.1ᶜ) p.2)
    fun p => ‖s.part p.1 p.2‖
  rw [sum_sigma, sum_sigma, sum_sigma, pairs hN hm fun x h => z x h ^ 2, seen] at cs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have all : (m * N.choose m * r) ^ 2 ≤ c * N.choose m * (m * N.choose m * s.longest) :=
    (pow_le_pow_left₀ (by positivity) low 2).trans (cs.trans (mul_le_mul_of_nonneg_left long (by positivity)))
  have key : m * r ^ 2 ≤ c * s.longest :=
    le_of_mul_le_mul_left (a := m * (N.choose m : ℝ) ^ 2) (by nlinarith) (by positivity)
  have hL : 0 < s.longest := by
    by_contra hn
    nlinarith [mul_nonneg c0 (neg_nonneg.2 (not_lt.1 hn)), mul_pos hm0 (pow_pos h0 2)]
  exact ⟨hL, c, by rwa [div_div_eq_mul_div, div_le_iff₀ hL], c0, c1, dim, rm⟩

end Sharing

theorem vectors_holds : ClaimVectors := by
  intro 𝕜 E _ _ _ _ N T m s hT hN hm h0
  obtain ⟨hL, c, h1, c0, c1, dim, rm⟩ := s.trim.exists_seen hT hN hm h0 (s.hidden_trim hN)
  change (m : ℝ) / s.factor ≤ c at h1
  have hF : 0 < s.factor := div_pos hL (by positivity)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have main : ((N + 1) / (m + 1) : ℝ) ^ (m / s.factor) ≤ finrank 𝕜 (⨆ h, s.trim.held h : Submodule 𝕜 E) := by
    refine (Real.rpow_le_rpow_of_exponent_le ?_ h1).trans ((ladder_ge (by omega) c0 c1).trans dim)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (by omega : m + 1 ≤ N + 1)
  refine ⟨?_, main.trans (Nat.cast_le.2 (Submodule.finrank_le _)), fun d hd => ?_⟩
  · have := h1.trans c1
    rwa [div_le_iff₀ hF, le_mul_iff_one_le_right hm0] at this
  have all := s.trim.finrank_all hT hN (h0.trans_le (s.hidden_trim hN)) hd
  have all' : (finrank 𝕜 (⨆ h, s.trim.held h : Submodule 𝕜 E) : ℝ) + m ≤ N * d + 1 := by exact_mod_cast hm ▸ all
  have one : (0 : ℝ) < N * d - m + 1 := lt_of_lt_of_le (by positivity) (main.trans (by linarith))
  have a4 : ∑ j, (finrank 𝕜 (s.trim.held j) : ℝ) ≤ N * d := by
    refine (sum_le_sum fun j _ => Nat.cast_le.2 (hd j)).trans_eq ?_
    simp
  exact ⟨by linarith, fun ε hε => (room_mono hε h1 c1).trans (rm ε hε _ (by positivity)
    (add_le_add a4 (mul_le_mul_of_nonneg_left (by linarith) hε.le)))⟩

end LowerBounds.FewVectors
