import LowerBounds.FewVectors.Proof.Room
/-! # The count by entropy for a sharing -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike Matrix
open scoped InnerProductSpace ComplexOrder

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {N T m q d : ℕ}

theorem sets_nonempty {k : ℕ} (h : k ≤ N) : Nonempty (Sets N k) := by
  obtain ⟨x, -, hx⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := k) (by simpa using h)
  exact ⟨⟨x, hx⟩⟩

theorem card_subsets (y : Finset (Fin N)) : #{x : Sets N m | x.1 ⊆ y} = (#y).choose m := by
  rw [← card_powersetCard]
  exact card_bij (fun x _ => x.1) (fun x hx => mem_powersetCard.2 ⟨(mem_filter.1 hx).2, x.2⟩)
    (fun x _ x' _ h => Subtype.ext h) fun x hx =>
      ⟨⟨x, (mem_powersetCard.1 hx).2⟩, mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hx).1⟩, rfl⟩

theorem card_sets (N m : ℕ) : Fintype.card (Sets N m) = N.choose m := by
  simp

namespace Sharing
variable (s : Sharing 𝕜 E N T)

theorem hidden_le {J : Finset (Fin N)} (hJ : #J = T - 1) {u : E} (hu : u ∈ ⨆ j ∈ J, s.held j) : s.hidden ≤ ‖s.key - u‖ :=
  (ciInf_le (Finite.bddBelow_range _) (⟨J, hJ⟩ : Sets N (T - 1))).trans
    ((Metric.infDist_le_dist_of_mem hu).trans_eq (dist_eq_norm _ _))

theorem le_hidden (hN : T ≤ N) {r : ℝ} (h : ∀ J : Finset (Fin N), #J = T - 1 → ∀ u ∈ ⨆ j ∈ J, s.held j, r ≤ ‖s.key - u‖) :
    r ≤ s.hidden := by
  have := sets_nonempty (N := N) (k := T - 1) (by omega)
  refine le_ciInf fun J => (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun u hu => ?_
  rw [dist_eq_norm]
  exact h J.1 J.2 u hu

theorem le_longest (S : Sets N T) : (∑ h ∈ S.1, ‖s.part S h‖ ^ 2) / T ≤ s.longest :=
  le_ciSup (f := fun S : Sets N T => (∑ h ∈ S.1, ‖s.part S h‖ ^ 2) / T) (Finite.bddAbove_range _) S

/-- A part is the key less a vector that the other members of its set hold. -/
theorem part_eq (S : Sets N T) {h : Fin N} (hh : h ∈ S.1) : ∃ u ∈ ⨆ j ∈ S.1.erase h, s.held j, s.part S h = s.key - u :=
  ⟨∑ j ∈ S.1.erase h, s.part S j, Submodule.sum_mem _ fun j hj =>
    (le_iSup₂_of_le (f := fun j (_ : j ∈ S.1.erase h) => s.held j) j hj le_rfl) (s.part_held S j (mem_of_mem_erase hj)),
    by rw [← s.sum_part S, ← add_sum_erase _ _ hh, add_sub_cancel_right]⟩

variable [FiniteDimensional 𝕜 E]

theorem finrank_view (hd : ∀ h, finrank 𝕜 (s.held h) ≤ d) (J : Finset (Fin N)) :
    finrank 𝕜 (⨆ j ∈ J, s.held j : Submodule 𝕜 E) ≤ #J * d := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.iSup_insert, card_insert_of_notMem hj]
    have := Submodule.finrank_add_le_finrank_add_finrank (s.held j) (⨆ j ∈ J, s.held j)
    have := hd j
    nlinarith

/-- All that is held spans at most `N d - m + 1` dimensions. -/
theorem finrank_all (hT : 1 ≤ T) (hN : T ≤ N) (h0 : 0 < s.hidden) (hd : ∀ h, finrank 𝕜 (s.held h) ≤ d) :
    finrank 𝕜 (⨆ h, s.held h : Submodule 𝕜 E) + (N - T + 1) ≤ N * d + 1 := by
  obtain ⟨J, hJ⟩ := sets_nonempty (N := N) (k := T - 1) (by omega)
  set A : Submodule 𝕜 E := (⨆ j ∈ J, s.held j) ⊔ 𝕜 ∙ s.key with hA
  have a0 : finrank 𝕜 A ≤ #J * d + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add (s.finrank_view hd J)
      ((finrank_span_le_card _).trans (by simp)))
  have grow (K : Finset (Fin N)) : Disjoint K J →
      finrank 𝕜 (A ⊔ ⨆ h ∈ K, s.held h : Submodule 𝕜 E) + #K ≤ finrank 𝕜 A + #K * d := by
    induction K using Finset.induction_on with
    | empty =>
      have : (⨆ h ∈ (∅ : Finset (Fin N)), s.held h) = ⊥ := by simp
      rw [this, sup_bot_eq]; simp
    | insert h K hh ih =>
      intro hK
      obtain ⟨hj, hK⟩ := disjoint_insert_left.1 hK
      let S : Sets N T := ⟨insert h J, by rw [card_insert_of_notMem hj]; omega⟩
      obtain ⟨u, hu, e⟩ := s.part_eq S (mem_insert_self h J)
      rw [show S.1.erase h = J from erase_insert hj] at hu
      have ne : s.part S h ≠ 0 := by
        rw [← norm_pos_iff, e]; exact h0.trans_le (s.hidden_le hJ hu)
      have mem : s.part S h ∈ (A ⊔ ⨆ h ∈ K, s.held h) ⊓ s.held h :=
        ⟨Submodule.mem_sup_left (e ▸ A.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left hu)), s.part_held S h (mem_insert_self h J)⟩
      have pos : 0 < finrank 𝕜 ((A ⊔ ⨆ h ∈ K, s.held h) ⊓ s.held h : Submodule 𝕜 E) :=
        Nat.pos_of_ne_zero fun z => ne (by simpa [Submodule.finrank_eq_zero.1 z] using mem)
      have := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ ⨆ h ∈ K, s.held h) (s.held h)
      have := ih hK
      have := hd h
      rw [Finset.iSup_insert, sup_comm (s.held h), ← sup_assoc, card_insert_of_notMem hh]
      nlinarith
  have g := grow Jᶜ disjoint_compl_left
  have le : (⨆ h, s.held h) ≤ A ⊔ ⨆ h ∈ Jᶜ, s.held h := iSup_le fun h => by
    by_cases hh : h ∈ J
    · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup₂_of_le h hh le_rfl))
    · exact le_sup_of_le_right (le_iSup₂_of_le h (mem_compl.2 hh) le_rfl)
  have := Submodule.finrank_mono le
  have c : #Jᶜ = N - T + 1 := by rw [card_compl, Fintype.card_fin]; omega
  have e : N * d = #J * d + #Jᶜ * d := by rw [← add_mul, card_add_card_compl, Fintype.card_fin]
  omega

end Sharing

theorem state_apply (ψ : Sets N m → E) (κ : Matrix (Sets N m) (Sets N m) 𝕜) (u : E) :
    state q ψ κ u = (q.choose m : 𝕜)⁻¹ • ∑ x, ∑ x', κ x x' • ⟪ψ x', u⟫_𝕜 • ψ x := by
  simp [state, LinearMap.sum_apply]

theorem state_mem {y : Sets N q} {ψ : Sets N m → E} {κ : Matrix (Sets N m) (Sets N m) 𝕜} (h : Projects y κ)
    {Q : Submodule 𝕜 E} (hQ : ∀ x, x.1 ⊆ y.1 → ψ x ∈ Q) (u : E) : state q ψ κ u ∈ Q := by
  rw [state_apply]
  refine Q.smul_mem _ (Q.sum_mem fun x _ => Q.sum_mem fun x' _ => ?_)
  by_cases h0 : κ x x' = 0
  · simp [h0]
  · exact Q.smul_mem _ (Q.smul_mem _ (hQ x (h.2.2 x x' h0)))

theorem state_pos (ψ : Sets N m → E) {κ : Matrix (Sets N m) (Sets N m) 𝕜} (h1 : κᴴ = κ) (h2 : κ * κ = κ) :
    (state q ψ κ).IsPositive := by
  have e : state q ψ κ = (q.choose m : 𝕜)⁻¹ • ∑ z,
      (InnerProductSpace.rankOne 𝕜 (∑ x, κ x z • ψ x) (∑ x, κ x z • ψ x) : E →ₗ[𝕜] E) := by
    ext u
    have hk (x x') : κ x x' = ∑ z, κ x z * (starRingEnd 𝕜) (κ x' z) := by
      conv_lhs => rw [← h2]
      nth_rw 2 [← h1]
      rfl
    rw [state_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, sum_inner, inner_smul_left, smul_sum,
      smul_smul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_smul, ← sum_smul]
    congr 1
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [hk, sum_mul]
    exact sum_congr rfl fun z _ => by ring
  rw [e]
  exact (LinearMap.isPositive_sum _ fun z _ => (ContinuousLinearMap.isPositive_toLinearMap_iff _).2
    (InnerProductSpace.isPositive_rankOne_self _)).smul_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))

variable [FiniteDimensional 𝕜 E]

theorem tr_state_le {y : Sets N q} {ψ : Sets N m → E} (hψ : ∀ x, ‖ψ x‖ ≤ 1) {κ : Matrix (Sets N m) (Sets N m) 𝕜}
    (h : Projects y κ) : tr (state q ψ κ) ≤ 1 := by
  let D : Matrix (Sets N m) (Sets N m) 𝕜 := diagonal fun x => if x.1 ⊆ y.1 then 1 else 0
  have l : D * κ = κ := by
    ext x x'
    by_cases hx : x.1 ⊆ y.1
    · simp [D, hx]
    · simp [D, hx, not_not.1 (mt (h.2.2 x x') hx)]
  have hD : Dᴴ = D := by
    ext x x'; simp only [D, diagonal_conjTranspose, diagonal_apply, Pi.star_apply]; split_ifs <;> simp
  have r : κ * D = κ := by rw [← h.1, ← hD, ← conjTranspose_mul, l]
  have dd : D * D = D := by
    simp only [D, diagonal_mul_diagonal]; congr 1; funext x; split_ifs <;> simp
  have rest := tr_nonneg (state_pos (q := q) ψ (κ := D - κ) (by rw [conjTranspose_sub, hD, h.1])
    (by rw [sub_mul, mul_sub, mul_sub, dd, l, r, h.2.1, sub_self, sub_zero]))
  have add : state q ψ (D - κ) = state q ψ D - state q ψ κ := by
    simp [state, sub_smul, sum_sub_distrib, smul_sub]
  have all : tr (state q ψ D) = (q.choose m : ℝ)⁻¹ * ∑ x with x.1 ⊆ y.1, ‖ψ x‖ ^ 2 := by
    have e : (state q ψ D).trace 𝕜 E = (((q.choose m : ℝ)⁻¹ * ∑ x with x.1 ⊆ y.1, ‖ψ x‖ ^ 2 : ℝ) : 𝕜) := by
      simp [state, D, diagonal_apply, InnerProductSpace.trace_rankOne, sum_filter, apply_ite]
    rw [tr, e, ofReal_re]
  have le : ∑ x : Sets N m with x.1 ⊆ y.1, ‖ψ x‖ ^ 2 ≤ q.choose m := by
    refine (sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hψ x)).trans_eq ?_
    rw [sum_const, card_subsets, y.2, nsmul_eq_mul, mul_one]
  have := inv_mul_le_one_of_le₀ le (Nat.cast_nonneg _)
  rw [add, tr, map_sub, map_sub, ← tr, ← tr] at rest
  linarith

theorem entropy_holds : ClaimEntropy := by
  intro 𝕜 E _ _ _ _ N T m q d s e ψ κ π c ε hT hN hm hmq hq h0 hd hψ hκ hπ hc hp hε
  have H : States s.held fun y => state q ψ (κ y) :=
    ⟨fun y => state_pos ψ (hκ y).1 (hκ y).2.1, fun y => tr_state_le (fun x => (hψ x).1) (hκ y),
      fun y j hj => state_mem (hκ y) fun x hx => (hψ x).2.1 j (mt (@hx j) hj)⟩
  have hC : (0 : ℝ) < N.choose q := by exact_mod_cast Nat.choose_pos hq
  have e1 : π = tr (∑ y, state q ψ (κ y)) / N.choose q := by rw [tr_sum]; exact hπ
  have hW : 0 < tr (∑ y, state q ψ (κ y)) := by rwa [e1, div_pos_iff_of_pos_right hC] at hp
  have hg : tr (tests s.held * ∑ y, state q ψ (κ y)) = c * tr (∑ y, state q ψ (κ y)) := by
    have e2 : π * c = tr (tests s.held * ∑ y, state q ψ (κ y)) / N.choose q := by rw [mul_sum, tr_sum]; exact hc
    rw [e1] at e2
    field_simp at e2
    linarith
  have all := s.finrank_all hT hN h0 hd
  have a1 : finrank 𝕜 ((⨆ h, s.held h) ⊔ 𝕜 ∙ e : Submodule 𝕜 E) ≤ finrank 𝕜 (⨆ h, s.held h : Submodule 𝕜 E) + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add le_rfl ((finrank_span_le_card _).trans (by simp)))
  have a2 : (finrank 𝕜 ((⨆ h, s.held h) ⊔ 𝕜 ∙ e : Submodule 𝕜 E) : ℝ) + m ≤ N * d + 2 := by
    exact_mod_cast (by omega : finrank 𝕜 ((⨆ h, s.held h) ⊔ 𝕜 ∙ e : Submodule 𝕜 E) + m ≤ N * d + 2)
  have a3 : (m : ℝ) ≤ N * d + 1 := by exact_mod_cast (by omega : m ≤ N * d + 1)
  have a4 : ∑ j, (finrank 𝕜 (s.held j) : ℝ) ≤ N * d := by
    refine (sum_le_sum fun j _ => Nat.cast_le.2 (hd j)).trans_eq ?_
    simp
  refine ⟨(H.mean_mem hW hg).2, ?_⟩
  rw [e1]
  refine H.room_le (by omega) hq hε hW hg _ (fun y => state_mem (hκ y) fun x _ => (hψ x).2.2) ?_ ?_
  · have : 0 < ε * (N * d - m + 2) := mul_pos hε (by linarith)
    positivity
  · exact add_le_add a4 (mul_le_mul_of_nonneg_left (by linarith) hε.le)

end LowerBounds.FewVectors
