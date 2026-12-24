import Mathlib
/-! Ties. F finite field (N=|F|), V = word vectors (F^R1), W = F^T;
chi uniform in Hom(V,W) (= T x R1 matrices), chi' uniform in Hom(V,F). -/
namespace TieCounts
open Classical Finset
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem ker_count {ι : Type*} [Fintype ι] (v : ι → V) (hv : LinearIndependent F v) :
    Nat.card {χ : V →ₗ[F] W // ∀ i, χ (v i) = 0} * Nat.card W ^ Fintype.card ι = Nat.card (V →ₗ[F] W) := by
  let ev : (V →ₗ[F] W) →+ (ι → W) := { toFun := fun χ i => χ (v i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective ev := by
    intro w
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination F v)
      (LinearMap.ker_eq_bot.2 hv)
    refine ⟨(Finsupp.linearCombination F w).comp g, funext fun i => ?_⟩
    have := LinearMap.congr_fun hg (Finsupp.single i 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
    simp [ev, this]
  have h1 := AddSubgroup.card_mul_index ev.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)] at h1
  rw [← h1]; congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun χ => by simp [ev, AddMonoidHom.mem_ker, funext_iff])

variable [Fintype (V →ₗ[F] W)] [Fintype W]
lemma ker_count' {ι : Type*} [Fintype ι] (v : ι → V) (hv : LinearIndependent F v) :
    #{χ : V →ₗ[F] W | ∀ i, χ (v i) = 0} * Fintype.card W ^ Fintype.card ι = Fintype.card (V →ₗ[F] W) := by
  have := ker_count (W := W) v hv
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using this

/-- three affinely independent members of L in one fibre of chi -/
def Bad3 (L : Finset V) (χ : V →ₗ[F] W) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, LinearIndependent F ![b - a, c - a] ∧ χ a = χ b ∧ χ a = χ c

theorem bad3_count (L : Finset V) :
    #{χ : V →ₗ[F] W | Bad3 L χ} * Fintype.card W ^ 2 ≤ (#L).choose 3 * Fintype.card (V →ₗ[F] W) := by
  have hsub : ({χ : V →ₗ[F] W | Bad3 L χ} : Finset _) ⊆ (L.powersetCard 3).biUnion fun s =>
      {χ : V →ₗ[F] W | (∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, LinearIndependent F ![b - a, c - a]) ∧ ∀ x ∈ s, ∀ y ∈ s, χ x = χ y} := by
    intro χ hχ
    obtain ⟨a, ha, b, hb, c, hc, hl, h1, h2⟩ := (mem_filter.1 hχ).2
    have n1 : b - a ≠ 0 := hl.ne_zero 0
    have n2 : c - a ≠ 0 := hl.ne_zero 1
    have n3 : b - a ≠ c - a := fun h => by have := hl.injective (a₁ := 0) (a₂ := 1) h; simp at this
    refine mem_biUnion.2 ⟨{a, b, c}, mem_powersetCard.2 ⟨?_, ?_⟩, mem_filter.2 ⟨mem_univ _, ⟨a, by simp, b, by simp, c, by simp, hl⟩, ?_⟩⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · exact card_eq_three.2 ⟨a, b, c, fun h => n1 (by simp [h]), fun h => n2 (by simp [h]), fun h => n3 (by simp [h]), rfl⟩
    · have : ∀ x ∈ ({a, b, c} : Finset V), χ x = χ a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exacts [rfl, h1.symm, h2.symm]
      intro x hx y hy; rw [this x hx, this y hy]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, ← card_powersetCard, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun s _ => ?_
  by_cases h : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, LinearIndependent F ![b - a, c - a]
  · obtain ⟨a, ha, b, hb, c, hc, hl⟩ := h
    rw [← ker_count' _ hl, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (card_le_card fun χ hχ => ?_)
    refine (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, fun i => ?_⟩
    have := (mem_filter.1 hχ).2.2
    fin_cases i
    · simp [this b hb a ha]
    · simp [this c hc a ha]
  · simp only [h, false_and]; simp

variable [Fintype F] [Fintype (V →ₗ[F] F)]
/-- two distinct members of L satisfy all T+1 tie relations (values t for chi, any one value for chi') -/
def Two (L : Finset V) (χ : V →ₗ[F] W) (t : W) (χ' : V →ₗ[F] F) : Prop :=
  ∃ t' : F, ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ χ a = t ∧ χ b = t ∧ χ' a = t' ∧ χ' b = t'

omit [Fintype (V →ₗ[F] W)] [Fintype W] in
theorem line_count (L : Finset V) (χ : V →ₗ[F] W) (t : W) (h : ¬ Bad3 L χ) :
    #{χ' : V →ₗ[F] F | Two L χ t χ'} * Fintype.card F ≤ Fintype.card (V →ₗ[F] F) := by
  rcases eq_empty_or_nonempty ({χ' : V →ₗ[F] F | Two L χ t χ'} : Finset _) with h0 | ⟨χ0, h0⟩
  · simp [h0]
  obtain ⟨-, a, ha, b, hb, hab, h1, h2, -, -⟩ := (mem_filter.1 h0).2
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have line : ∀ x ∈ L, χ x = t → ∃ s : F, x = a + s • (b - a) := fun x hx hxt => by
    by_contra hn
    refine h ⟨a, ha, b, hb, x, hx, (LinearIndependent.pair_iff' hd).2 fun s hs => hn ⟨s, by rw [hs]; abel⟩, by rw [h1, h2], by rw [h1, hxt]⟩
  have hl : LinearIndependent F (fun _ : Unit => b - a) := linearIndependent_unique_iff.2 hd
  have := ker_count' (W := F) _ hl
  rw [Fintype.card_unit, pow_one] at this
  rw [← this]
  refine Nat.mul_le_mul_right _ (card_le_card fun χ' hχ => mem_filter.2 ⟨mem_univ _, fun _ => ?_⟩)
  obtain ⟨t', x, hx, y, hy, hxy, x1, y1, x2, y2⟩ := (mem_filter.1 hχ).2
  obtain ⟨s, rfl⟩ := line x hx x1
  obtain ⟨r, rfl⟩ := line y hy y1
  have hsr : s ≠ r := fun e => hxy (by rw [e])
  rw [map_add, map_smul, smul_eq_mul] at x2 y2
  have : (s - r) * χ' (b - a) = 0 := by linear_combination x2 - y2
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hsr)

end TieCounts
#print axioms TieCounts.bad3_count
#print axioms TieCounts.line_count
