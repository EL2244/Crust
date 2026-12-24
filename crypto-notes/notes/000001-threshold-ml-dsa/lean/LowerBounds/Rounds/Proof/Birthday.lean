import LowerBounds.Rounds.Proof.Forger
/-! The birthday forger's chance: targets are independent of all lists, and lists seldom overlap. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section Tools
variable {X Y Cl W C Z : Type} [Fintype Y] [Nonempty Y]

/-- One value of a uniform function is uniform. -/
theorem avg_eval [Fintype X] [DecidableEq X] (x : X) (f : Y → ℝ) : avg (fun H : X → Y => f (H x)) = avg f := by
  rw [avg_update x]; simp only [update_self, avg_const]

theorem avg_single [Fintype Cl] (a : Cl) (g : Cl → ℝ) : avg (fun c => ind (a = c) * g c) = g a / Fintype.card Cl := by
  unfold avg; congr 1
  rw [sum_eq_single a (fun c _ hc => by rw [ind_neg (Ne.symm hc), zero_mul]) (by simp), ind_pos rfl, one_mul]

variable [Fintype W] [DecidableEq W] [Fintype Cl] {F : Format W Y C Z} {lo hi : ℝ}

/-- A uniform class with a uniform row falls in a given cell with the chance of its challenge over the number of
classes. -/
theorem cell_eq (F : Format W Y C Z) (a : Cl) (c : C) (g : Cl → W) :
    (avg fun π₀ : Cl => avg fun R : W → Y => ind (a = π₀ ∧ c = F.chal (R (g π₀)))) =
      pr (fun y => F.chal y = c) / Fintype.card Cl := by
  simp only [ind_and, avg_mul_left]
  rw [avg_single a fun π₀ => avg fun R : W → Y => ind (c = F.chal (R (g π₀))),
    avg_eval (g a) fun y => ind (c = F.chal y), pr_eq]
  simp only [eq_comm]

omit [Fintype W] [DecidableEq W] in
theorem Format.Balanced.hi_nonneg (hB : F.Balanced lo hi) : 0 ≤ hi :=
  (pr_nonneg _).trans (hB (F.chal (Classical.arbitrary Y))).2

theorem ind_list_le {α : Type} [DecidableEq α] (l : List α) (E : α → Prop) : ind (∃ e ∈ l, E e) ≤ ∑ e ∈ l.toFinset, ind (E e) := by
  simpa only [List.mem_toFinset] using ind_exists_le l.toFinset E

theorem sum_list_le {α : Type} [DecidableEq α] (l : List α) {K : ℕ} (hl : l.length ≤ K) {f : α → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ e, f e ≤ β) : ∑ e ∈ l.toFinset, f e ≤ K * β := by
  calc _ ≤ ∑ _e ∈ l.toFinset, β := sum_le_sum fun e _ => hf e
    _ = l.toFinset.card * β := by simp
    _ ≤ K * β := mul_le_mul_of_nonneg_right (by exact_mod_cast (List.toFinset_card_le l).trans hl) hβ

theorem sum_range_cast : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2
  | 0 => by simp
  | k + 1 => by rw [sum_range_succ, sum_range_cast k]; push_cast; ring

theorem prod_steps {n : ℕ} (u : Fin n) (a r : ℝ) :
    ∏ u' : Fin n, (if u' = u then a else if u' < u then r else 1) = a * r ^ (u : ℕ) := by
  have : ∀ u' : Fin n, (if u' = u then a else if u' < u then r else 1) =
      (if u' = u then a else 1) * (if u' < u then r else 1) := fun u' => by
    by_cases h : u' = u <;> simp [h]
  simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  rw [← prod_filter, prod_const]
  congr 2
  rw [← Fin.card_Iio]; congr 1; ext; simp
end Tools

variable {Ω V M W Y C Z Cl : Type} [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl]
  {S : Scheme Ω V M W Y C Z} {K L m m' : ℕ} (Λ : Lister S K L) (T : Convert V W C Z Cl) (μ : Fin m → M)
  (μ' : Fin m' → M) {lo hi : ℝ}

/-- The session of request `i` ends on its list, and no earlier list holds the cell that a target needs. -/
def Alone (ω : Ω) (H : M → W → Y) (i : Fin m) : Prop :=
  ∃ w π₀, Good Λ T μ ω H i w π₀ ∧ ∀ i' < i, ∀ e ∈ listOf Λ μ ω H i',
    T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2) ≠ need S T μ ω H i w

omit [Fintype M] in
/-- A target meets one of the `m` lists with chance at most `m K hi / P`. -/
theorem hit_le (hB : ∀ v, (S.fmt v).Balanced lo hi) (ω : Ω) (H : M → W → Y) :
    (avg fun π₀ : Cl => avg fun R : W → Y => ind (∃ i, Hit S T ω (listOf Λ μ ω H i) π₀ R)) ≤
      m * K * hi / Fintype.card Cl := by
  have h0 : 0 ≤ hi / Fintype.card Cl := div_nonneg (hB (S.view ω)).hi_nonneg (Nat.cast_nonneg _)
  calc _ ≤ avg fun π₀ : Cl => avg fun R : W → Y => ∑ i, ∑ e ∈ (listOf Λ μ ω H i).toFinset,
          ind (T.cls (S.view ω) e.1 = some π₀ ∧ T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2) =
            (S.fmt (S.view ω)).chal (R (T.target (S.view ω) π₀))) := by
        refine avg_mono fun π₀ => avg_mono fun R => ?_
        refine le_trans (ind_mono fun ⟨i, h⟩ => ⟨i, mem_univ i, h⟩) ((ind_exists_le univ _).trans ?_)
        exact sum_le_sum fun i _ => ind_list_le _ _
    _ ≤ ∑ _i : Fin m, K * (hi / Fintype.card Cl) := by
        simp only [avg_sum]
        refine sum_le_sum fun i _ => sum_list_le _ (Λ.size ω _ _) h0 fun e => ?_
        cases hc : T.cls (S.view ω) e.1 with
        | none => simpa [avg_const] using h0
        | some a =>
          simp only [Option.some.injEq]
          rw [cell_eq]
          exact div_le_div_of_nonneg_right (hB _ _).2 (Nat.cast_nonneg _)
    _ = _ := by simp; ring

omit [Fintype M] in
/-- With the lists fixed, the targets are drawn independently. -/
theorem through_ge (hinj : Injective (Sum.elim μ μ')) (hlo : 0 ≤ lo) (hB : ∀ v, (S.fmt v).Balanced lo hi)
    (hξ : m * K * hi ≤ Fintype.card Cl) (ω : Ω) (H : M → W → Y) (u : Fin m') (i : Fin m) :
    lo / Fintype.card Cl * (1 - m * K * hi / Fintype.card Cl) ^ (u : ℕ) * ind (Alone Λ T μ ω H i) ≤
      avg fun π : Fin m' → Cl => avg fun Rs : Fin m' → W → Y => ind (Through Λ T μ μ' π ω (extend μ' Rs H) u i) := by
  by_cases hA : Alone Λ T μ ω H i
  swap
  · rw [ind_neg hA, mul_zero]; exact avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg
  obtain ⟨w, π₀, hg, hal⟩ := id hA
  have hP : (0 : ℝ) < Fintype.card Cl := by exact_mod_cast Fintype.card_pos
  have hμ' : Injective μ' := fun a b h => by simpa using hinj (a₁ := .inr a) (a₂ := .inr b) h
  have row : ∀ Rs i', extend μ' Rs H (μ i') = H (μ i') := fun Rs i' => extend_apply' _ _ _ fun ⟨a, h⟩ => by
    simpa using hinj (a₁ := .inr a) (a₂ := .inl i') h
  let E : Fin m' → Cl → (W → Y) → Prop := fun u' a R =>
    if u' = u then π₀ = a ∧ need S T μ ω H i w = (S.fmt (S.view ω)).chal (R (T.target (S.view ω) a))
    else if u' < u then ¬∃ i', Hit S T ω (listOf Λ μ ω H i') a R else True
  have imp : ∀ (π : Fin m' → Cl) (Rs : Fin m' → W → Y), (∀ u', E u' (π u') (Rs u')) →
      Through Λ T μ μ' π ω (extend μ' Rs H) u i := by
    intro π Rs h
    have hu := h u
    simp only [E, if_true] at hu
    have hl : ∀ i', listOf Λ μ ω (extend μ' Rs H) i' = listOf Λ μ ω H i' := fun i' => by simp only [listOf, row]
    refine ⟨⟨w, ?_, ?_⟩, fun u' hu' i' hh => ?_, fun i' hi' hh => ?_⟩
    · simpa only [Good, row, hl, ← hu.1] using hg
    · simpa only [need, row, hμ'.extend_apply] using hu.2
    · have := h u'
      simp only [E, if_neg hu'.ne, if_pos hu'] at this
      rw [hl, hμ'.extend_apply] at hh
      exact this ⟨i', hh⟩
    · rw [hl, hμ'.extend_apply] at hh
      obtain ⟨e, he, -, h2⟩ := hh
      exact hal i' hi' e he (h2.trans hu.2.symm)
  have hr : 0 ≤ 1 - m * K * hi / Fintype.card Cl := by rw [sub_nonneg, div_le_one hP]; exact hξ
  calc _ = ∏ u' : Fin m', (if u' = u then lo / Fintype.card Cl
        else if u' < u then 1 - m * K * hi / Fintype.card Cl else 1) := by rw [prod_steps, ind_pos hA, mul_one]
    _ ≤ ∏ u' : Fin m', avg fun a : Cl => avg fun R : W → Y => ind (E u' a R) := by
        refine prod_le_prod₀ (fun u' _ => ?_) fun u' _ => ?_
        · split_ifs
          · exact div_nonneg hlo hP.le
          · exact hr
          · exact zero_le_one
        · simp only [E]
          split_ifs
          · rw [cell_eq]; exact div_le_div_of_nonneg_right (hB _ _).1 hP.le
          · simp only [ind_not, avg_sub, avg_const]
            exact sub_le_sub_left (hit_le Λ T μ hB ω H) 1
          · simp [avg_const]
    _ = avg fun π : Fin m' → Cl => avg fun Rs : Fin m' → W → Y => ∏ u', ind (E u' (π u') (Rs u')) := by
        rw [← avg_pi_prod fun u' a => avg fun R : W → Y => ind (E u' a R)]
        congr 1; funext π
        exact (avg_pi_prod fun u' R => ind (E u' (π u') R)).symm
    _ ≤ _ := avg_mono fun π => avg_mono fun Rs => by rw [← ind_forall]; exact ind_mono (imp π Rs)

omit [Fintype Cl] [Nonempty Cl] in
/-- The lister of request `i` meets the cells of another list with chance at most `L K hi`. -/
theorem overlap_le (hinj : Injective (Sum.elim μ μ')) (hB : ∀ v, (S.fmt v).Balanced lo hi) (ω : Ω)
    {i i' : Fin m} (hne : i' ≠ i) :
    (avg fun H : M → W → Y => ind (∃ x ∈ (Λ.prog (S.view ω) (μ i)).tr (H (μ i)), ∃ e ∈ listOf Λ μ ω H i',
      T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2) = need S T μ ω H i x.1)) ≤ L * (K * hi) := by
  have hhi := (hB (S.view ω)).hi_nonneg
  have hm : μ i' ≠ μ i := fun h => hne (by simpa using hinj (a₁ := .inl i') (a₂ := .inl i) h)
  rw [avg_update (μ i)]
  refine avg_le fun H => ?_
  simp only [listOf, need, update_self, update_of_ne hm]
  rw [← pr_eq]
  refine fresh_union _ L (Λ.calls ω _) (fun w y => ∃ e ∈ (Λ.prog (S.view ω) (μ i')).run (H (μ i')),
    T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2) = T.φ (S.view ω) w ((S.fmt (S.view ω)).chal y))
    _ (by positivity) fun w => ?_
  rw [pr_eq]
  refine (avg_mono fun y => ind_list_le _ _).trans ?_
  rw [avg_sum]
  refine sum_list_le _ (Λ.size ω _ _) hhi fun e => ?_
  refine le_trans (le_of_eq ?_) (hB (S.view ω) ((T.φ (S.view ω) w).symm
    (T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2)))).2
  rw [pr_eq]
  congr 1; funext y
  exact ind_congr (by rw [Equiv.eq_symm_apply, eq_comm])

omit [Fintype Cl] [Nonempty Cl] in
theorem alone_ge [Fintype Ω] [Nonempty Ω] (hinj : Injective (Sum.elim μ μ')) (hB : ∀ v, (S.fmt v).Balanced lo hi)
    (i : Fin m) :
    ends Λ T (μ i) - i * (L * (K * hi)) ≤ avg fun ω => avg fun H : M → W → Y => ind (Alone Λ T μ ω H i) := by
  let O : Ω → (M → W → Y) → Fin m → Prop := fun ω H i' =>
    ∃ x ∈ (Λ.prog (S.view ω) (μ i)).tr (H (μ i)), ∃ e ∈ listOf Λ μ ω H i',
      T.φ (S.view ω) e.1 ((S.fmt (S.view ω)).chal e.2) = need S T μ ω H i x.1
  let G : Ω → (W → Y) → Prop := fun ω R => ∃ w, (S.fmt (S.view ω)).Lands R (S.session ω (μ i) R) w ∧
    T.Moves (S.fmt (S.view ω)) (S.view ω) (S.session ω (μ i) R) w ∧ (w, R w) ∈ (Λ.prog (S.view ω) (μ i)).run R
  have pt : ∀ ω H, ind (G ω (H (μ i))) - ∑ i' ∈ Iio i, ind (O ω H i') ≤ ind (Alone Λ T μ ω H i) := by
    intro ω H
    have h0 : 0 ≤ ∑ i' ∈ Iio i, ind (O ω H i') := sum_nonneg fun _ _ => ind_nonneg
    by_cases hG : G ω (H (μ i))
    swap
    · rw [ind_neg hG]; linarith [ind_nonneg (p := Alone Λ T μ ω H i)]
    by_cases hO : ∃ i' ∈ Iio i, O ω H i'
    · have := ind_exists_le (Iio i) (O ω H)
      rw [ind_pos hO] at this
      linarith [ind_nonneg (p := Alone Λ T μ ω H i), ind_le_one (p := G ω (H (μ i)))]
    · obtain ⟨w, h1, h2, h3⟩ := id hG
      obtain ⟨a, -, -, -, ha, -⟩ := id h2
      have : Alone Λ T μ ω H i := ⟨w, a, ⟨h1, ha, h3, h2⟩, fun i' hi' e he h =>
        hO ⟨i', mem_Iio.2 hi', (w, ()), (Λ.queried ω _ _ _ h3).1, e, he, h⟩⟩
      rw [ind_pos this, ind_pos hG]; linarith
  refine le_trans ?_ (avg_mono fun ω => avg_mono fun H => pt ω H)
  simp only [avg_sub, avg_sum]
  refine sub_le_sub (le_of_eq ?_) ?_
  · rw [ends, pr_eq, avg_prod]
    congr 1; funext ω
    exact (avg_eval (μ i) fun R => ind (G ω R)).symm
  · calc _ ≤ ∑ _i' ∈ Iio i, (L : ℝ) * (K * hi) :=
          sum_le_sum fun i' hi' => avg_le fun ω => overlap_le Λ T μ μ' hinj hB ω (mem_Iio.1 hi').ne
      _ = _ := by simp

theorem birthday_proof : Birthday := by
  intro Ω V M W Y C Z Cl _ _ _ _ _ _ _ _ S K L m m' Λ T μ μ' lo hi p hinj hlo hB hK hm hξ hp
  refine ⟨pick_calls Λ T μ μ', ?_⟩
  have hP : (0 : ℝ) < Fintype.card Cl := by exact_mod_cast Fintype.card_pos
  have hμ' : Injective μ' := fun a b h => by simpa using hinj (a₁ := .inr a) (a₂ := .inr b) h
  rcases (hB (S.view (Classical.arbitrary Ω))).hi_nonneg.eq_or_lt with h0 | hhi
  · rw [← h0, div_zero, zero_mul, zero_mul, zero_div]; exact pr_nonneg _
  set P : ℝ := (Fintype.card Cl : ℝ)
  set r : ℝ := 1 - m * K * hi / P with hr
  have hr0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hP]; exact hξ
  have one : ∀ (u : Fin m') (i : Fin m), lo / P * r ^ (u : ℕ) * (ends Λ T (μ i) - (i : ℕ) * (L * (K * hi))) ≤
      avg fun x : (Fin m' → Cl) × Ω × (M → W → Y) => ind (Through Λ T μ μ' x.1 x.2.1 x.2.2 u i) := by
    intro u i
    refine (mul_le_mul_of_nonneg_left (alone_ge Λ T μ μ' hinj hB i) (by positivity)).trans ?_
    rw [avg_prod]
    simp only [avg_prod (α := Ω)]
    rw [avg_comm (α := Fin m' → Cl), ← avg_mul_left]
    refine avg_mono fun ω => ?_
    have : ∀ π : Fin m' → Cl, (avg fun H : M → W → Y => ind (Through Λ T μ μ' π ω H u i)) =
        avg fun H : M → W → Y => avg fun Rs : Fin m' → W → Y => ind (Through Λ T μ μ' π ω (extend μ' Rs H) u i) :=
      fun π => avg_extend hμ' _
    simp only [this]
    rw [avg_comm (α := Fin m' → Cl), ← avg_mul_left]
    exact avg_mono fun H => through_ge Λ T μ μ' hinj hlo hB hξ ω H u i
  have geo : (1 - r) * ∑ u : Fin m', r ^ (u : ℕ) = 1 - r ^ m' := by
    rw [Fin.sum_univ_eq_sum_range (fun u => r ^ u), mul_neg_geom_sum]
  have tri : ∑ i : Fin m, ((i : ℕ) : ℝ) = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    exact sum_range_cast m
  have hG : 0 ≤ ∑ u : Fin m', r ^ (u : ℕ) := sum_nonneg fun _ _ => by positivity
  calc lo / hi * (1 - r ^ m') * (p - (m - 1) * K * L * hi / 2) / K
      = lo / P * (∑ u : Fin m', r ^ (u : ℕ)) * (m * p - m * (m - 1) / 2 * (L * (K * hi))) := by
        rw [← geo, hr]
        have : (K : ℝ) ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ lo / P * (∑ u : Fin m', r ^ (u : ℕ)) * (∑ i, ends Λ T (μ i) - m * (m - 1) / 2 * (L * (K * hi))) := by
        gcongr
    _ = ∑ x : Fin m' × Fin m, lo / P * r ^ (x.1 : ℕ) * (ends Λ T (μ x.2) - (x.2 : ℕ) * (L * (K * hi))) := by
        rw [← tri, sum_mul, ← sum_sub_distrib, Fintype.sum_prod_type, mul_sum (univ : Finset (Fin m')), sum_mul]
        simp only [mul_sum]
    _ ≤ ∑ x : Fin m' × Fin m, avg fun y : (Fin m' → Cl) × Ω × (M → W → Y) =>
          ind (Through Λ T μ μ' y.1 y.2.1 y.2.2 x.1 x.2) := sum_le_sum fun x _ => one x.1 x.2
    _ ≤ success Λ T μ μ' := by
        rw [← avg_sum, success, pr_eq]
        exact avg_mono fun y => sum_ind_le _ _ (fun x _ h => h.wins Λ T μ μ' hinj) fun x _ x' _ h h' =>
          h.unique Λ T μ μ' h'

end LowerBounds.Rounds
