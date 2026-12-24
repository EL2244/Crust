import LowerBounds.Reductions.Statement.Guess
import Common.Tools.Mean
/-! # Few points on a hyperplane, and few equal challenges -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function Module
open scoped ENNReal
variable {m Q : ℕ} {α β ι : Type}

theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = mean p fun a => ind (E a) := (mean_ind p E).symm

/-- Draws outside `I` all pass tests that the draws in `I` fix with chance at most `η` to the number of tests. -/
theorem pass_all (p : Fin Q → PMF α) (I : Finset (Fin Q)) (G : (Fin Q → α) → Fin Q → α → Prop)
    (hG : ∀ x j a, j ∉ I → G (update x j a) = G x) {η : ℝ≥0∞} (hη : ∀ x j, mean (p j) (fun a => ind (G x j a)) ≤ η)
    (J : Finset (Fin Q)) (hd : Disjoint I J) : mean (each Q p) (fun x => ind (∀ j ∈ J, G x j (x j))) ≤ η ^ #J := by
  induction J using Finset.induction_on with
  | empty => simp [ind]
  | insert j0 J hj0 ih =>
    have hI : j0 ∉ I := fun h => disjoint_left.1 hd h (mem_insert_self _ _)
    have e : ∀ (v : Fin Q → α) (a : α), ind (∀ j ∈ insert j0 J, G (update v j0 a) j (update v j0 a j)) =
        ind (∀ j ∈ J, G v j (v j)) * ind (G v j0 a) := fun v a => by
      rw [← ind_and, hG v j0 a hI]
      refine ind_congr ?_
      rw [forall_mem_insert, update_self, and_comm]
      exact and_congr_left fun _ => forall₂_congr fun j hj => by rw [update_of_ne (by rintro rfl; exact hj0 hj)]
    rw [mean_each_update p j0, mean_comm, card_insert_of_notMem hj0, pow_succ]
    simp only [e, mean_mul]
    calc _ ≤ mean (each Q p) fun v => ind (∀ j ∈ J, G v j (v j)) * η := mean_mono _ fun v _ => by gcongr; exact hη v j0
      _ ≤ _ := by rw [mean_mul_const]; gcongr; exact ih (hd.mono_right (subset_insert _ _))

section Plane
variable {F : Type} [Field F]

/-- A few of finitely many subspaces have the same intersection as all of them. -/
theorem few_fix {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T] (W : ι → Submodule F T) (K : Finset ι) :
    ∃ I ⊆ K, I.inf W = K.inf W ∧ #I + finrank F (K.inf W : Submodule F T) ≤ finrank F T := by
  induction K using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, rfl, by simpa using Submodule.finrank_le _⟩
  | insert i K hi ih =>
    obtain ⟨I, hI, e, hc⟩ := ih
    by_cases h : (insert i K).inf W = K.inf W
    · exact ⟨I, hI.trans (subset_insert _ _), e.trans h.symm, by rwa [h]⟩
    · refine ⟨insert i I, insert_subset_insert _ hI, by rw [inf_insert, inf_insert, e], ?_⟩
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_mono (subset_insert i K)) h)
      have := card_insert_le i I
      omega

/-- The hyperplanes that hold a point form a subspace. -/
def through (u : Fin m → F) (c : F) : Submodule F (F × (Fin m → F) × F) where
  carrier := {a | OnPlane a u c}
  zero_mem' := by simp [OnPlane]
  add_mem' {a b} ha hb := by
    simp only [OnPlane, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib] at *
    linear_combination ha + hb
  smul_mem' x a ha := by
    simp only [OnPlane, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at *
    simp only [mul_left_comm _ x, ← mul_sum]
    linear_combination x * ha

/-- If a hyperplane holds the points of `K`, at most `m + 1` of them fix all hyperplanes that hold them. -/
theorem few_points (u : ι → Fin m → F) (c : ι → F) (K : Finset ι) {a : F × (Fin m → F) × F} (ha : a ≠ 0)
    (h : ∀ i ∈ K, OnPlane a (u i) (c i)) :
    ∃ I ⊆ K, #I ≤ m + 1 ∧ ∀ b, (∀ i ∈ I, OnPlane b (u i) (c i)) → ∀ i ∈ K, OnPlane b (u i) (c i) := by
  obtain ⟨I, hI, e, hc⟩ := few_fix (fun i => through (u i) (c i)) K
  have mem : ∀ (J : Finset ι) b, b ∈ J.inf (fun i => through (u i) (c i)) ↔ ∀ i ∈ J, OnPlane b (u i) (c i) := fun J b =>
    Submodule.mem_finsetInf
  refine ⟨I, hI, ?_, fun b hb => (mem K b).1 (e ▸ (mem I b).2 hb)⟩
  have : 0 < finrank F (K.inf (fun i => through (u i) (c i)) : Submodule F _) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨a, (mem K a).2 h⟩, fun h0 => ha (congrArg Subtype.val h0)⟩
  simp only [finrank_prod, finrank_self, finrank_fin_fun] at hc
  omega

/-- A hyperplane that reads `u` holds a fresh point with chance at most `η`: the other entries fix one entry. -/
theorem one_entry (entry : PMF F) {η : ℝ≥0∞} (hη : ∀ x, entry x ≤ η) {a : F × (Fin m → F) × F} (ha : a.2.1 ≠ 0) (c : F) :
    mean (each m fun _ => entry) (fun u => ind (OnPlane a u c)) ≤ η := by
  obtain ⟨k, hk⟩ := ne_iff.1 ha
  rw [mean_each_update _ k, mean_comm]
  refine mean_le _ fun v _ => (mean_ind_mem_le entry hη {x | OnPlane a (update v k x) c} 1 ?_).trans (by simp)
  refine Set.encard_le_one_iff.2 fun x y hx hy => mul_right_cancel₀ hk ?_
  have e : ∀ z, ∑ j, update v k z j * a.2.1 j = z * a.2.1 k + ∑ j ∈ univ.erase k, v j * a.2.1 j := fun z => by
    rw [← add_sum_erase _ _ (mem_univ k), update_self]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  simp only [OnPlane, Set.mem_ofPred_eq, e] at hx hy
  linear_combination hx - hy

theorem few_on_plane (ν : ℕ) (entry : PMF F) {η : ℝ≥0∞} (c : Fin Q → F) (hη : ∀ x, entry x ≤ η) (hc : ¬ Share (ν + 1) c)
    (h1 : η ≤ 1) : chance (each Q fun _ => each m fun _ => entry) (fun u => ∃ a ≠ 0, ν < #{i | OnPlane a (u i) (c i)}) ≤
      Q.choose (ν + 1) * 2 ^ (ν + 1) * η ^ (ν - m) := by
  let P : Finset (Fin Q) → (Fin Q → Fin m → F) → F × (Fin m → F) × F → Prop :=
    fun I x b => b.2.1 ≠ 0 ∧ ∀ i ∈ I, OnPlane b (x i) (c i)
  let G : Finset (Fin Q) → (Fin Q → Fin m → F) → Fin Q → (Fin m → F) → Prop :=
    fun I x j v => (∃ b, P I x b) ∧ ∀ b, P I x b → OnPlane b v (c j)
  have cover : ∀ x : Fin Q → Fin m → F, (∃ a ≠ 0, ν < #{i | OnPlane a (x i) (c i)}) →
      ∃ K ∈ powersetCard (ν + 1) (univ : Finset (Fin Q)), ∃ I ∈ K.powerset.filter (#· ≤ m + 1),
        ∀ j ∈ K \ I, G I x j (x j) := by
    rintro x ⟨a, ha, hn⟩
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (n := ν + 1) hn
    have hon : ∀ i ∈ K, OnPlane a (x i) (c i) := fun i hi => (mem_filter.1 (hK hi)).2
    obtain ⟨I, hI, hIc, fix⟩ := few_points x c K ha hon
    have reads : a.2.1 ≠ 0 := fun h0 => by
      obtain ⟨i0, hi0⟩ : K.Nonempty := card_pos.1 (by omega)
      have hc1 : ∀ i ∈ K, a.1 + c i * a.2.2 = 0 := fun i hi => by simpa [OnPlane, h0] using hon i hi
      have h2 : a.2.2 ≠ 0 := fun h2 => ha (Prod.ext (by simpa [h2] using hc1 i0 hi0) (Prod.ext h0 h2))
      refine hc ⟨c i0, hKc ▸ card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, mul_right_cancel₀ h2 ?_⟩⟩
      linear_combination hc1 i hi - hc1 i0 hi0
    exact ⟨K, mem_powersetCard.2 ⟨subset_univ _, hKc⟩, I, mem_filter.2 ⟨mem_powerset.2 hI, hIc⟩, fun j hj =>
      ⟨⟨a, reads, fun i hi => hon i (hI hi)⟩, fun b hb => fix b hb.2 j (mem_sdiff.1 hj).1⟩⟩
  have one : ∀ K ∈ powersetCard (ν + 1) (univ : Finset (Fin Q)), ∀ I ∈ K.powerset.filter (#· ≤ m + 1),
      mean (each Q fun _ => each m fun _ => entry) (fun x => ind (∀ j ∈ K \ I, G I x j (x j))) ≤ η ^ (ν - m) := by
    intro K hK I hI
    refine (pass_all _ I (G I) (fun x j a hj => ?_) (η := η) (fun x j => ?_) (K \ I) disjoint_sdiff).trans ?_
    · have : P I (update x j a) = P I x := funext fun b => propext (and_congr_right fun _ =>
        forall₂_congr fun i hi => by rw [update_of_ne (by rintro rfl; exact hj hi)])
      simp only [G, this]
    · by_cases h : ∃ b, P I x b
      · obtain ⟨b, hb⟩ := h
        exact (mean_mono _ fun v _ => ind_mono fun g => g.2 b hb).trans (one_entry entry hη hb.1 (c j))
      · exact mean_le _ fun v _ => by rw [ind_neg fun g => h g.1]; exact zero_le
    · refine pow_le_pow_of_le_one zero_le h1 ?_
      rw [card_sdiff_of_subset (mem_powerset.1 (mem_filter.1 hI).1), (mem_powersetCard.1 hK).2]
      have := (mem_filter.1 hI).2
      omega
  rw [chance_eq]
  refine (mean_mono _ fun x _ => ind_mono (cover x)).trans ((mean_ind_exists_le _ _ _).trans ?_)
  calc _ ≤ ∑ _K ∈ powersetCard (ν + 1) (univ : Finset (Fin Q)), 2 ^ (ν + 1) * η ^ (ν - m) := sum_le_sum fun K hK => by
        refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ (one K hK)).trans ?_)
        rw [nsmul_eq_mul]
        gcongr
        have := card_filter_le K.powerset (#· ≤ m + 1)
        rw [card_powerset, (mem_powersetCard.1 hK).2] at this
        exact_mod_cast this
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem fewOnPlane : FewOnPlane := fun F _ m Q ν entry η c hη hc => by
  rcases le_total η 1 with h | h
  · exact few_on_plane ν entry c hη hc h
  · exact (few_on_plane ν entry c entry.coe_le_one hc le_rfl).trans (by gcongr)
end Plane

/-! ## Values that pass through seeds -/

theorem mean_indep_update [Fintype ι] (p : ι → PMF β) (i : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (indep p) g = mean (p i) fun b => mean (indep p) fun v => g (update v i b) := by
  simp only [indep, mean_map]
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  simp only [update_comp_eq_of_injective _ (Fintype.equivFin ι).injective]

theorem same_value {S : Type} [Fintype S] (seed : PMF S) (value : PMF α) {ρ κ : ℝ≥0∞} (hρ : ∀ s, seed s ≤ ρ)
    (hκ : ∀ x, value x ≤ κ) (k : ℕ) (i0 : Fin Q) (J : Finset (Fin Q)) (hi : i0 ∉ J) (hk : #J ≤ k) :
    mean (each Q fun _ => seed) (fun s => mean (indep fun _ : S => value) fun g => ind (∀ j ∈ J, g (s j) = g (s i0))) ≤
      (κ + k * ρ) ^ #J := by
  induction J using Finset.induction_on with
  | empty => simp [ind]
  | insert j0 J hj0 ih =>
    rw [card_insert_of_notMem hj0] at hk ⊢
    have hi' : i0 ∉ J := fun h => hi (mem_insert_of_mem h)
    have hne : i0 ≠ j0 := fun h => hi (h ▸ mem_insert_self _ _)
    let A : (Fin Q → S) → ℝ≥0∞ := fun s => mean (indep fun _ : S => value) fun g => ind (∀ j ∈ J, g (s j) = g (s i0))
    have step : ∀ (s : Fin Q → S) (a : S), (mean (indep fun _ : S => value) fun g =>
        ind (∀ j ∈ insert j0 J, g (update s j0 a j) = g (update s j0 a i0))) ≤
        A s * κ + A s * ind (a ∈ ((insert i0 J).image s : Set S)) := fun s a => by
      have e : ∀ g : S → α, ind (∀ j ∈ insert j0 J, g (update s j0 a j) = g (update s j0 a i0)) =
          ind (∀ j ∈ J, g (s j) = g (s i0)) * ind (g a = g (s i0)) := fun g => by
        rw [← ind_and, update_of_ne hne]
        refine ind_congr ?_
        rw [forall_mem_insert, update_self, and_comm]
        exact and_congr_left fun _ => forall₂_congr fun j hj => by rw [update_of_ne (by rintro rfl; exact hj0 hj)]
      simp only [e]
      by_cases ha : a ∈ ((insert i0 J).image s : Set S)
      · rw [ind_pos ha, mul_one]
        exact (mean_mono _ fun g _ => mul_le_of_le_one_right' (ind_le_one _)).trans le_add_self
      · have new : ∀ j ∈ insert i0 J, s j ≠ a := fun j hj h => ha (h ▸ mem_coe.2 (mem_image_of_mem s hj))
        refine le_trans ?_ le_self_add
        rw [mean_indep_update _ a, mean_comm, ← mean_mul_const]
        refine mean_mono _ fun g _ => ?_
        have : ∀ b, ind (∀ j ∈ J, update g a b (s j) = update g a b (s i0)) = ind (∀ j ∈ J, g (s j) = g (s i0)) := fun b =>
          ind_congr (forall₂_congr fun j hj => by
            rw [update_of_ne (new j (mem_insert_of_mem hj)), update_of_ne (new i0 (mem_insert_self _ _))])
        simp only [this]
        simp only [update_self, update_of_ne (new i0 (mem_insert_self _ _)), mean_mul, mean_ind_eq]
        gcongr
        exact hκ _
    rw [mean_each_update _ j0, mean_comm, pow_succ]
    calc _ ≤ mean (each Q fun _ => seed) fun s => A s * (κ + k * ρ) := mean_mono _ fun s _ => by
          refine (mean_mono _ fun a _ => step s a).trans ?_
          rw [mean_add, mean_const, mean_mul, mul_add]
          gcongr
          refine mean_ind_mem_le seed hρ _ k ?_
          rw [Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast card_image_le.trans (by rw [card_insert_of_notMem hi']; omega)
      _ ≤ _ := by rw [mean_mul_const]; gcongr; exact ih hi' (by omega)

theorem fewShare : FewShare := fun S α _ Q k seed value ρ κ hρ hκ => by
  have cover : ∀ c : Fin Q → α, Share (k + 1) c →
      ∃ K ∈ powersetCard (k + 1) (univ : Finset (Fin Q)), ∀ i ∈ K, ∀ j ∈ K, c j = c i := by
    rintro c ⟨x, hx⟩
    obtain ⟨K, hK, hc⟩ := exists_subset_card_eq hx
    exact ⟨K, mem_powersetCard.2 ⟨subset_univ _, hc⟩, fun i hi j hj =>
      (mem_filter.1 (hK hj)).2.trans (mem_filter.1 (hK hi)).2.symm⟩
  rw [chance_eq]
  refine (mean_mono _ fun c _ => ind_mono (cover c)).trans ((mean_ind_exists_le _ _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ ((κ + k * ρ) ^ k) fun K hK => ?_).trans
    (by rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hc := (mem_powersetCard.1 hK).2
  obtain ⟨i0, hi0⟩ : K.Nonempty := card_pos.1 (by omega)
  have h := same_value seed value hρ hκ k i0 (K.erase i0) (notMem_erase _ _) (by rw [card_erase_of_mem hi0]; omega)
  rw [card_erase_of_mem hi0, hc, Nat.add_sub_cancel] at h
  refine le_trans ?_ h
  simp only [hashed, mean_bind', mean_pure']
  exact mean_mono _ fun s _ => mean_mono _ fun g _ => ind_mono fun e j hj => e i0 hi0 j (mem_of_mem_erase hj)
end LowerBounds.Reductions.Guess
