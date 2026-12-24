import Glaze.Vole.Proof.Columns
/-! # A run of the chain -/
set_option exponentiation.threshold 400
noncomputable section
namespace Glaze.Vole.Columns
open Common Finset Function
open scoped Classical ENNReal
variable {K M : Type} [Field K] [Algebra (ZMod 2) K] [Fintype M] (β : Module.Basis (Fin 160) (ZMod 2) (Fin 20 → K))

theorem sums_sub (ω : M → Fin 20 → K) (v w : M ⊕ Fin 160 → ZMod 2) : sums β ω (v - w) = sums β ω v - sums β ω w := by simp only [sums, Pi.sub_apply, sub_smul, sum_sub_distrib]
theorem sums_eq (ω : M → Fin 20 → K) (v : M ⊕ Fin 160 → ZMod 2) : sums β ω v = ∑ ν, v (.inl ν) • ω ν + β.equivFun.symm fun b => v (.inr b) := by
  simp [sums, weight, Fintype.sum_sum_type]
theorem holds_iff (ω : M → Fin 20 → K) (r : Fin 32 → M ⊕ Fin 160 → K) (y : Fin 32 → M ⊕ Fin 160 → ZMod 2) (x z δ) :
    Holds β ω r y x z δ ↔ ∀ i, δ i • (sums β ω (y i) - x) = z i - sums' β ω (r i) := by
  refine forall_congr' fun i => ?_
  have : sums' β ω (fun ν => r i ν + y i ν • δ i) = sums' β ω (r i) + δ i • sums β ω (y i) := by
    simp only [sums, sums', add_smul, sum_add_distrib, smul_sum, smul_assoc, smul_comm (δ i)]
  rw [this, smul_sub]; constructor <;> intro h <;> linear_combination (exp := 1) h
theorem one_byte {a b : K} {v : Fin 20 → K} (h : v ≠ 0) (e : a • v = b • v) : a = b := smul_left_injective K h e
theorem used_ne {ω : M → Fin 20 → K} {d : M ⊕ Fin 160 → ZMod 2} (h : d ≠ 0) (z : sums β ω d = 0) : ∃ ν, d (.inl ν) = 1 := by
  by_contra n
  have n (ν) : d (.inl ν) = 0 := (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ fun e => n ⟨ν, e⟩
  simp only [sums_eq, n, zero_smul, sum_const_zero, zero_add, map_eq_zero_iff _ β.equivFun.symm.injective] at z
  exact h (funext (Sum.rec n (congrFun z)))
variable [Fintype K]
/-- The sums over the rows in use. -/
def lane (d : M ⊕ Fin 160 → ZMod 2) : (M → Fin 20 → K) →+ (Fin 20 → K) := .mk' (fun ω => ∑ ν, d (.inl ν) • ω ν) fun _ _ => by simp [sum_add_distrib]
omit [Fintype K] in
theorem lane_single (d : M ⊕ Fin 160 → ZMod 2) (a : M) (t : Fin 20 → K) : lane d (Pi.single a t) = d (.inl a) • t := by
  show ∑ ν, d (.inl ν) • (Pi.single a t : M → Fin 20 → K) ν = _
  rw [sum_eq_single a (fun _ _ e => by simp [Pi.single_eq_of_ne e]) (by simp), Pi.single_eq_same]
theorem two_le {v w : M ⊕ Fin 160 → ZMod 2} (h : v ≠ w) : mean (unif (M → Fin 20 → K)) (fun ω => ind (sums β ω v = sums β ω w)) ≤ (Fintype.card (Fin 20 → K) : ℝ≥0∞)⁻¹ := by
  by_cases some : ∃ ω : M → Fin 20 → K, sums β ω (v - w) = 0
  · obtain ⟨ω, z⟩ := some
    obtain ⟨a, ha⟩ := used_ne β (sub_ne_zero.2 h) z
    refine le_of_eq_of_le (mean_congr _ fun ω _ => ind_congr ?_) (mean_hom_eq (lane (v - w)) (fun t => ⟨Pi.single a t, by rw [lane_single, ha, one_smul]⟩)
      (-β.equivFun.symm fun b => (v - w) (.inr b))).le
    rw [← sub_eq_zero, ← sums_sub, sums_eq, add_eq_zero_iff_eq_neg]; rfl
  · exact (mean_le _ fun ω _ => (ind_neg fun e => some ⟨ω, by rw [sums_sub, e, sub_self]⟩).le).trans zero_le
theorem three_le {u v w : M ⊕ Fin 160 → ZMod 2} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    mean (unif (M → Fin 20 → K)) (fun ω => ind (sums β ω u = sums β ω v ∧ sums β ω u = sums β ω w)) ≤ (Fintype.card ((Fin 20 → K) × (Fin 20 → K)) : ℝ≥0∞)⁻¹ := by
  by_cases some : ∃ ω : M → Fin 20 → K, sums β ω u = sums β ω v ∧ sums β ω u = sums β ω w
  swap; · exact (mean_le _ fun ω _ => (ind_neg fun e => some ⟨ω, e⟩).le).trans zero_le
  obtain ⟨ω, z1, z2⟩ := some
  obtain ⟨a, ha⟩ := used_ne β (ω := ω) (sub_ne_zero.2 h3) (by rw [sums_sub, ← z1, ← z2, sub_self])
  obtain ⟨b, hb⟩ := used_ne β (ω := ω) (sub_ne_zero.2 h1) (by rw [sums_sub, z1, sub_self])
  obtain ⟨c, hc⟩ := used_ne β (ω := ω) (sub_ne_zero.2 h2) (by rw [sums_sub, z2, sub_self])
  have onto : Surjective ((lane (K := K) (u - v)).prod (lane (u - w))) := fun t => by
    have bits : ∀ p q r : ZMod 2, q - r = 1 → p - q = 1 ∧ p - r = 0 ∨ p - q = 0 ∧ p - r = 1 := by decide
    rcases bits (u (.inl a)) _ _ ha with ⟨p, q⟩ | ⟨p, q⟩
    · refine ⟨Pi.single a (t.1 - (u - v) (.inl c) • t.2) + Pi.single c t.2, ?_⟩
      simp only [Prod.mk.eta, AddMonoidHom.prod_apply, map_add, Prod.mk_add_mk, lane_single, hc, show (u - v) (.inl a) = 1 from p, show (u - w) (.inl a) = 0 from q, one_smul, zero_smul, sub_add_cancel, zero_add]
    · refine ⟨Pi.single a (t.2 - (u - w) (.inl b) • t.1) + Pi.single b t.1, ?_⟩
      simp only [Prod.mk.eta, AddMonoidHom.prod_apply, map_add, Prod.mk_add_mk, lane_single, hb, show (u - v) (.inl a) = 0 from p, show (u - w) (.inl a) = 1 from q, one_smul, zero_smul, sub_add_cancel, zero_add]
  refine le_of_eq_of_le (mean_congr _ fun ω _ => ind_congr ?_) (mean_hom_eq _ onto
    (-β.equivFun.symm fun b => (u - v) (.inr b), -β.equivFun.symm fun b => (u - w) (.inr b))).le
  rw [← sub_eq_zero, ← sums_sub, sums_eq, add_eq_zero_iff_eq_neg, ← sub_eq_zero (b := sums β ω w), ← sums_sub, sums_eq, add_eq_zero_iff_eq_neg, Prod.ext_iff]; rfl
/-- Each column in `J` needs a right guess. -/
theorem guesses (J : Finset (Fin 32)) (E : (Fin 32 → K) → Prop) (h : ∀ δ δ', E δ → E δ' → ∀ i ∈ J, δ i = δ' i) :
    mean (unif (Fin 32 → K)) (fun δ => ind (E δ)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ ^ #J := by
  by_cases some : ∃ δ, E δ
  swap; · exact (mean_le _ fun δ _ => (ind_neg fun e => some ⟨δ, e⟩).le).trans zero_le
  obtain ⟨δ', e'⟩ := some
  let φ : (Fin 32 → K) →+ (J → K) := .mk' (fun δ i => δ i) fun _ _ => rfl
  refine (mean_mono _ fun δ _ => ind_mono fun e => funext fun i : J => h δ δ' e e' i i.2).trans ((mean_hom_eq φ (fun t => ⟨fun i => if h : i ∈ J then t ⟨i, h⟩ else 0,
    funext fun i => dif_pos i.2⟩) (φ δ')).trans_le (le_of_eq ?_))
  simp [ENNReal.inv_pow]

theorem bad_le (card : Fintype.card K = 256) (r : Fin 32 → M ⊕ Fin 160 → K) (y : Fin 32 → M ⊕ Fin 160 → ZMod 2) (x : (M → Fin 20 → K) → Fin 20 → K) (z : (M → Fin 20 → K) → Fin 32 → Fin 20 → K) :
    mean (unif ((M → Fin 20 → K) × (Fin 32 → K))) (fun c => ind (Holds β c.1 r y (x c.1) (z c.1) c.2 ∧ ¬ OneFits β c.1 y (x c.1))) ≤ 2⁻¹ ^ 160 + 2⁻¹ ^ 256 + 2⁻¹ ^ 307 := by
  set Y := univ.image y
  have g32 : #Y ≤ 32 := card_image_le.trans (by simp)
  choose col hcol using fun v : Y => (mem_image.1 v.2).imp fun _ h => h.2
  have inj : Injective col := fun a b e => Subtype.ext (by rw [← hcol, ← hcol, e])
  let Pair (ω : M → Fin 20 → K) := ∃ a b : Y, a ≠ b ∧ sums β ω a = sums β ω b
  let Triple (ω : M → Fin 20 → K) := ∃ s ∈ powersetCard 3 Y, ∀ a ∈ s, ∀ b ∈ s, sums β ω a = sums β ω b
  have same (ω) {δ δ'} (h : Holds β ω r y (x ω) (z ω) δ) (h' : Holds β ω r y (x ω) (z ω) δ') (i) (n : sums β ω (y i) ≠ x ω) : δ i = δ' i :=
    one_byte (sub_ne_zero.2 n) (((holds_iff ..).1 h i).trans ((holds_iff ..).1 h' i).symm)
  have one (ω) : mean (unif (Fin 32 → K)) (fun δ => ind (Holds β ω r y (x ω) (z ω) δ ∧ ¬ OneFits β ω y (x ω))) ≤
      ind (Pair ω) * (256⁻¹ : ℝ≥0∞) ^ (#Y - 2) + 256⁻¹ ^ 32 + ind (Triple ω) := by
    by_cases t : Triple ω
    · exact (mean_ind_le_one ..).trans ((ind_pos t).ge.trans le_add_self)
    by_cases o : OneFits β ω y (x ω)
    · simp [o]
    refine le_add_right ((mean_mono _ fun _ _ => ind_mono And.left).trans ?_)
    by_cases fits : ∃ i, sums β ω (y i) = x ω
    · obtain ⟨i, hi⟩ := fits
      obtain ⟨_, ⟨⟨j, rfl⟩, hj⟩, ne⟩ : ∃ v, (v ∈ Set.range y ∧ sums β ω v = x ω) ∧ v ≠ y i := by
        by_contra n; push Not at n; exact o ⟨y i, ⟨⟨i, rfl⟩, hi⟩, n⟩
      have mi : y i ∈ Y := mem_image_of_mem _ (mem_univ _)
      have mj : y j ∈ Y := mem_image_of_mem _ (mem_univ _)
      rw [ind_pos (show Pair ω from ⟨⟨_, mj⟩, ⟨_, mi⟩, fun e => ne (congrArg Subtype.val e), hj.trans hi.symm⟩), one_mul]
      refine le_add_right ((guesses (((univ.erase ⟨_, mi⟩).erase ⟨_, mj⟩).image col) _ fun δ δ' h h' k hk => same ω h h' k ?_).trans_eq ?_)
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
        simp only [mem_erase, ne_eq, Subtype.ext_iff] at hv
        refine fun e => t ⟨{v.1, y j, y i}, mem_powersetCard.2 ⟨by simp [insert_subset_iff, mi, mj], card_eq_three.2 ⟨_, _, _, hv.1, hv.2.1, ne, rfl⟩⟩, ?_⟩
        rw [hcol] at e
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, e, hi, hj, and_self]
      · rw [card_image_of_injective _ inj, card_erase_of_mem (by simpa [Subtype.ext_iff] using ne), card_erase_of_mem (mem_univ _), card, card_univ, Fintype.card_coe]
        norm_num [Nat.sub_sub]
    · refine le_add_left ((guesses univ _ fun δ δ' h h' k _ => same ω h h' k fun e => fits ⟨k, e⟩).trans_eq (by simp [card]))
  have c20 : (Fintype.card (Fin 20 → K) : ℝ≥0∞)⁻¹ = 2⁻¹ ^ 160 := by rw [Fintype.card_fun, card, ← ENNReal.inv_pow]; norm_num
  have pair : mean (unif (M → Fin 20 → K)) (fun ω => ind (Pair ω)) ≤ (#Y).choose 2 * 2⁻¹ ^ 160 := by
    rw [← Fintype.card_coe Y, ← c20]
    refine pairs_le _ (fun (a b : Y) (ω : M → Fin 20 → K) => a ≠ b ∧ sums β ω a.1 = sums β ω b.1) (fun a b ω h => ⟨h.1.symm, h.2.symm⟩) (fun _ _ h => h.1 rfl) fun a b => ?_
    by_cases h : a = b
    · simp [h]
    · exact (mean_mono _ fun _ _ => ind_mono And.right).trans (two_le β fun e => h (Subtype.ext e))
  have triple : mean (unif (M → Fin 20 → K)) (fun ω => ind (Triple ω)) ≤ 2⁻¹ ^ 307 := by
    refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (2⁻¹ ^ 160 * 2⁻¹ ^ 160) fun s hs => ?_).trans ?_)
    · obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hs).2
      refine (mean_mono _ fun ω _ => ind_mono fun h => ⟨h a (by simp) b (by simp), h a (by simp) c (by simp)⟩).trans ((three_le β h1 h2 h3).trans_eq ?_)
      rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), c20]
    · rw [card_powersetCard, nsmul_eq_mul, ← pow_add, show 160 + 160 = 13 + 307 from rfl, pow_add, ← mul_assoc]
      refine mul_le_of_le_one_left' ?_
      rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_mul]
      exact_mod_cast (Nat.choose_le_choose 3 g32).trans (by decide)
  have few : ((#Y).choose 2 : ℝ≥0∞) * 256⁻¹ ^ (#Y - 2) ≤ 1 := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_mul]
    exact_mod_cast (show ∀ g ≤ 32, g.choose 2 ≤ 256 ^ (g - 2) by decide +kernel) _ g32
  rw [mean_unif_prod]
  refine (mean_mono _ fun ω _ => one ω).trans ?_
  rw [mean_add, mean_add_const, mean_mul_const]
  refine add_le_add (add_le_add ((mul_le_mul_left pair _).trans ?_) (le_of_eq ?_)) triple
  · rw [mul_right_comm]; exact mul_le_of_le_one_left' few
  · rw [← ENNReal.inv_pow, ← ENNReal.inv_pow]; norm_num

theorem run : Run := by
  intro K M _ _ _ _ β card
  refine ⟨fun r y => ⟨fun ω x z a ha b hb c hc => ?_, fun x z => (chance_le (by finiteness) (bad_le β card r y x z)).trans_eq ?_, fun ω x z o δ h i ν => ?_⟩, fun ω y => ?_⟩
  · simp only [Set.mem_setOf_eq, holds_iff] at *
    intro i; simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, ha i, hb i, hc i]; abel
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]; simp
  · by_cases n : sums β ω (y i) = x
    · rw [← o.choose_spec.2 (y i) ⟨⟨i, rfl⟩, n⟩]; simp
    · have e := (holds_iff ..).1 h i
      rw [one_byte (sub_ne_zero.2 n) ((Classical.epsilon_spec (p := fun b => b • (sums β ω (y i) - x) = z i - sums' β ω (r i)) ⟨_, e⟩).trans e.symm) |>.symm.trans (show _ = byte β ω r y x z i from rfl), sub_smul]
      ring
  · refine map_bijective ?_
    simp only [sums_eq, Sum.elim_inl, Sum.elim_inr]
    exact (AddGroup.addLeft_bijective _).comp β.equivFun.symm.bijective

end Glaze.Vole.Columns
