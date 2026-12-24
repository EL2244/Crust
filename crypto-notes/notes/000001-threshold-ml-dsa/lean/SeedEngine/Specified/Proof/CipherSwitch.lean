import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Keyed.Proof.PartsBase
/-! The switch from a permutation to a function, for the entries that a rule asks for. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open scoped ENNReal
namespace Switching
variable {I J Blk : Type} [Fintype I] [Fintype J] [Fintype Blk] [Nonempty Blk]

/-- Distinct values at distinct points are at least as likely under a permutation as under a function. -/
theorem low (c : J ↪ Blk) {y : J → Blk} (h : Injective y) :
    unif (J → Blk) y ≤ mean (unif (Equiv.Perm Blk)) fun π => ind ((fun i => π (c i)) = y) := by
  set p := (unif (Equiv.Perm Blk)).map fun π i => π (c i) with hp
  have mass (y : J → Blk) : p y = mean (unif (Equiv.Perm Blk)) fun π => ind ((fun i => π (c i)) = y) := by
    rw [← mean_ind_eq, hp, mean_map]
  have same {y y' : J → Blk} (h : Injective y) (h' : Injective y') : p y = p y' := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ h h'
    rw [mass, mass, ← mean_unif_equiv (Equiv.mulLeft σ) fun π => ind ((fun i => π (c i)) = y')]
    refine mean_congr _ fun π _ => ind_congr ⟨fun e => funext fun i => ?_, fun e => funext fun i => σ.injective ?_⟩
    · exact (congrArg σ (congrFun e i)).trans (hσ i)
    · exact (congrFun e i).trans (hσ i).symm
  have zero {y : J → Blk} (h : ¬ Injective y) : p y = 0 := by
    rw [mass, mean_ind_eq_zero]
    rintro π - rfl
    exact h (π.injective.comp c.injective)
  rw [← mass, unif_apply, ENNReal.inv_le_iff_le_mul (fun _ => by simp) fun e => absurd e (ENNReal.natCast_ne_top _), ← p.tsum_coe,
    tsum_fintype, ← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun y' _ => ?_
  by_cases h' : Injective y'
  exacts [(same h' h).le, (zero h').le.trans zero_le]

/-- The same for the values on a set of points. -/
theorem low_on (c : I ↪ Blk) (S : Finset I) {y : I → Blk} (h : Set.InjOn y S) :
    mean (unif (I → Blk)) (fun t => ind (∀ j ∈ S, t j = y j)) ≤ mean (unif (Equiv.Perm Blk)) fun π => ind (∀ j ∈ S, π (c j) = y j) := by
  have a := low ((Embedding.subtype (· ∈ S)).trans c) (y := fun j : {j // j ∈ S} => y j) fun i j e => Subtype.ext (h i.2 j.2 e)
  have b := mean_unif_congr (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ : I => Blk) fun x => ind (x.1 = fun j : {j // j ∈ S} => y j)
  simp only [mean_unif_prod, mean_const, mean_ind_eq] at b
  have d : mean (unif (Equiv.Perm Blk)) (fun π => ind ((fun i => π (((Embedding.subtype (· ∈ S)).trans c) i)) = fun j : {j // j ∈ S} => y j)) ≤
      mean (unif (Equiv.Perm Blk)) fun π => ind (∀ j ∈ S, π (c j) = y j) := mean_ind_mono _ fun π _ e j hj => congrFun e ⟨j, hj⟩
  refine le_trans (le_of_eq ((mean_congr _ fun t _ => ind_congr ?_).trans b)) (le_trans (le_of_eq ?_) (a.trans d))
  · exact ⟨fun e => funext fun j => e j j.2, fun e j hj => congrFun e ⟨j, hj⟩⟩
  · congr!

omit [Fintype I] [Fintype Blk] in
theorem trim_eq_iff (p : Probe I Blk) {y : I → Blk} (hy : p.trim y = y) (t : I → Blk) : p.trim t = y ↔ ∀ j ∈ p.asked y, t j = y j := by
  refine ⟨fun e j hj => ?_, fun e => hy ▸ funext fun j => ?_⟩
  · subst e
    rw [Probe.asked_congr (p.trim_agrees t)] at hj
    exact (p.trim_agrees t j hj).symm
  · simp only [Probe.trim, Probe.asked_congr e]
    split_ifs with hj
    exacts [e j hj, rfl]

omit [Fintype I] [Fintype Blk] in
theorem trim_trim (p : Probe I Blk) (t : I → Blk) : p.trim (p.trim t) = p.trim t := by
  funext j
  simp only [Probe.trim, Probe.asked_congr (p.trim_agrees t)]
  split_ifs <;> rfl

/-- The distance is at most the chance that two entries that the rule asks for are equal. -/
theorem excess_le (c : I ↪ Blk) (p : Probe I Blk) :
    excess ((unif (I → Blk)).map p.trim) ((unif (Equiv.Perm Blk)).map fun π => p.trim fun i => π (c i)) ≤
      mean (unif (I → Blk)) fun t => ind (¬ Set.InjOn t (p.asked t)) := by
  have e : mean (unif (I → Blk)) (fun t => ind (¬ Set.InjOn t (p.asked t))) =
      mean ((unif (I → Blk)).map p.trim) fun y => ind (¬ Set.InjOn y (p.asked y)) := by
    rw [mean_map]
    refine mean_congr _ fun t _ => ind_congr (not_congr ?_)
    rw [Probe.asked_congr (p.trim_agrees t)]
    exact ⟨fun h => h.congr fun j hj => (p.trim_agrees t j hj).symm, fun h => h.congr fun j hj => p.trim_agrees t j hj⟩
  rw [e]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h : Set.InjOn y (p.asked y)
  · refine (tsub_eq_zero_of_le ?_).le.trans zero_le
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
    by_cases hy : p.trim y = y
    · simp only [trim_eq_iff p hy]
      exact low_on c _ h
    · refine ((mean_ind_eq_zero _ _).2 fun t _ e => hy ?_).le.trans zero_le
      rw [← e, trim_trim]
  · exact tsub_le_self.trans (le_of_eq (by simp only [ind_pos h, mul_one]))

/-- The birthday bound for a rule, where the entries in D are fixed already. -/
theorem birthday (cap : ℕ) (p : Probe I Blk) (D : Finset I) (g : I → Blk) (hg : Set.InjOn g D) :
    mean (unif (I → Blk)) (fun t => ind (¬ Set.InjOn (D.piecewise g t) (D ∪ p.asked (D.piecewise g t) : Finset I) ∧
      #(D ∪ p.asked (D.piecewise g t)) ≤ cap)) ≤ (∑ j ∈ Ico #D cap, j : ℕ) / Fintype.card Blk := by
  induction p generalizing D g with
  | stop =>
    refine ((mean_ind_eq_zero _ _).2 fun t _ h => h.1 ?_).le.trans zero_le
    rw [Probe.asked, union_empty]
    exact hg.congr fun j hj => (piecewise_eq_of_mem _ _ _ hj).symm
  | ask i k ih =>
    by_cases hi : i ∈ D
    · refine le_trans (le_of_eq (mean_congr _ fun t _ => ?_)) (ih (g i) D g hg)
      rw [Probe.asked, piecewise_eq_of_mem _ _ _ hi, union_insert, insert_eq_of_mem (mem_union_left _ hi)]
    · have e (v : Blk) (u : I → Blk) : D.piecewise g (update u i v) = (insert i D).piecewise (update g i v) u := by
        funext j
        by_cases a : j = i
        · subst a; simp [piecewise, hi]
        · simp [piecewise, a]
      have at' (v : Blk) (u : I → Blk) : (insert i D).piecewise (update g i v) u i = v := by simp [piecewise]
      rw [Keyed.Proof.mean_fill (Y := fun _ => Blk) i]
      simp only [e, Probe.asked, at', union_insert, ← insert_union]
      by_cases lt : #D < cap
      · refine (mean_mono (g' := fun v => ind (v ∈ (D.image g : Set Blk)) + (∑ j ∈ Ico (#D + 1) cap, j : ℕ) / Fintype.card Blk) _
          fun v _ => ?_).trans ?_
        · by_cases hv : v ∈ (D.image g : Set Blk)
          · rw [ind_pos hv]
            exact (mean_ind_le_one _ _).trans le_self_add
          · refine le_trans ?_ le_add_self
            rw [← card_insert_of_notMem hi]
            refine ih v _ _ fun a ha b hb ab => ?_
            have no (x) (hx : x ∈ D) : update g i v x = g x ∧ g x ≠ v :=
              ⟨update_of_ne (fun s : x = i => hi (s ▸ hx)) .., fun s => hv (s ▸ mem_image_of_mem g hx)⟩
            replace ha := mem_insert.1 ha
            replace hb := mem_insert.1 hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · rfl
            · exact absurd ((no b hb).1.symm.trans (ab.symm.trans (update_self ..))) (no b hb).2
            · exact absurd ((no a ha).1.symm.trans (ab.trans (update_self ..))) (no a ha).2
            · exact hg ha hb ((no a ha).1.symm.trans (ab.trans (no b hb).1))
        · rw [mean_add_const, sum_eq_sum_Ico_succ_bot lt, Nat.cast_add, ENNReal.add_div]
          gcongr
          exact mean_unif_set _ _ (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_image_le)
      · refine mean_le _ fun v _ => ((mean_ind_eq_zero _ _).2 fun t _ h => lt ?_).le.trans zero_le
        exact (card_insert_of_notMem hi ▸ card_le_card subset_union_left : #D + 1 ≤ _).trans h.2

theorem switch_any (c : I ↪ Blk) (p : Probe I Blk) (cap : ℕ) (beyond : ℝ) (h : p.Capped cap beyond) :
    statDist ((unif (Equiv.Perm Blk)).map fun π => p.trim fun i => π (c i)) ((unif (I → Blk)).map p.trim) ≤
      cap * (cap - 1) / 2 / Fintype.card Blk + beyond := by
  have pos : (0 : ℝ) < Fintype.card (I → Blk) := by exact_mod_cast Fintype.card_pos
  have b₀ : 0 ≤ beyond := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) pos
  have more : mean (unif (I → Blk)) (fun t => ind (cap < #(p.asked t))) ≤ .ofReal beyond := by
    have a := mean_unif_set (↑(univ.filter fun t : I → Blk => cap < #(p.asked t)) : Set (I → Blk)) _ (Set.encard_coe_eq_coe_finsetCard _).le
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at a
    refine a.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 h)
  have few := birthday cap p ∅ (Classical.arbitrary _) (by simp)
  simp only [piecewise_empty, empty_union, card_empty, ← range_eq_Ico, sum_range_id, ← Nat.choose_two_right] at few
  rw [← Nat.cast_choose_two, statDist_comm, statDist_le_iff (by positivity), ENNReal.ofReal_add (by positivity) b₀,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine (excess_le c p).trans (((mean_ind_mono _ fun t _ e => ?_).trans (mean_ind_or_le _ _ _)).trans (add_le_add few more))
  exact (le_or_gt _ _).imp_left fun l => ⟨e, l⟩
end Switching

theorem switch : Switch := fun Blk _ _ n c p cap beyond h => by
  convert Switching.switch_any c p cap beyond h

theorem unif_event {A : Type} [Fintype A] [Nonempty A] (s : A → Prop) :
    ((unif A).toOuterMeasure {a | s a}).toReal = #{a | s a} / Fintype.card A := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_subtype]
  congr!

theorem capKept : CapKept := by
  intro Blk _ _ n c p cap beyond h
  have k := event_le_add_statDist ((unif (Equiv.Perm Blk)).map fun π => p.trim fun i => π (c i)) ((unif (Fin n → Blk)).map p.trim)
    {t | cap < #(p.asked t)}
  have s := switch Blk n c p cap beyond h
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_setOf_eq, fun t => Probe.asked_congr (p.trim_agrees t)] at k
  have a : ((unif (Fin n → Blk)).toOuterMeasure {t | cap < #(p.asked t)}).toReal ≤ beyond := by
    rw [unif_event, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    refine le_of_eq_of_le ?_ (le_of_le_of_eq h ?_) <;> congr!
  have b := k.trans (add_le_add a s)
  rw [unif_event, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at b
  refine le_of_eq_of_le ?_ (b.trans (le_of_eq (by ring)))
  congr!

end SeedEngine.Specified.Proof
