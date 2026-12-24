import Mathlib
open Finset
namespace DefectProjection
variable {K X V τ : Type*} [Field K] [DecidableEq K] [Fintype τ] [AddCommGroup V]

/-- the programmed oracle: u x / ⟨π, δ x⟩, or u' x when the denominator is 0 -/
def prog (δ : X → τ → K) (π : τ → K) (u u' : X → K) (x : X) : K :=
  if π ⬝ᵥ δ x = 0 then u' x else u x / (π ⬝ᵥ δ x)

/-- projecting the winning equation gives a kernel vector of A (A additive: ℤ^m → F_p^D ≅ K) -/
theorem projection (A : V →+ K) (v : X → V) (δ : X → τ → K) (π : τ → K) (u' : X → K)
    (s : Finset X) (h : ∑ x ∈ s, prog δ π (fun x => A (v x)) u' x • δ x = 0) :
    A (∑ x ∈ s with π ⬝ᵥ δ x ≠ 0, v x) = 0 := by
  have h2 := congrArg (fun y => π ⬝ᵥ y) h
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h2
  rw [map_sum, sum_filter]
  refine Eq.trans (sum_congr rfl ?_) h2
  intro x _
  unfold prog
  by_cases e : π ⬝ᵥ δ x = 0
  · simp [e]
  · simp [e]

/-- a nonzero defect has zero projection on exactly a 1/|K| fraction of π -/
theorem proj_zero_card [Fintype K] [DecidableEq τ] (d : τ → K) (hd : d ≠ 0) :
    #{π : τ → K | π ⬝ᵥ d = 0} * Fintype.card K = Fintype.card (τ → K) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  have hi' : d i ≠ 0 := hi
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  apply Fintype.card_congr
  exact
    { toFun := fun p => p.1.1 + Pi.single i (p.2 / d i)
      invFun := fun π => (⟨π - Pi.single i (π ⬝ᵥ d / d i), by
        rw [sub_dotProduct, single_dotProduct]; field_simp; ring⟩, π ⬝ᵥ d)
      left_inv := by
        rintro ⟨⟨π, hπ⟩, a⟩
        have : (π + Pi.single i (a / d i)) ⬝ᵥ d = a := by
          rw [add_dotProduct, single_dotProduct, hπ]; field_simp; ring
        simp only [this, add_sub_cancel_right]
      right_inv := by intro π; simp }

/-- for every π the table of answers is a bijective image of the table u -/
theorem prog_bij (δ : X → τ → K) (π : τ → K) : Function.Bijective (fun u : X → K => prog δ π u u) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun G x => if π ⬝ᵥ δ x = 0 then G x else G x * (π ⬝ᵥ δ x), ?_, ?_⟩
  · intro u; funext x; unfold prog; by_cases e : π ⬝ᵥ δ x = 0 <;> simp [e]
  · intro u; funext x; unfold prog; by_cases e : π ⬝ᵥ δ x = 0 <;> simp [e]

/-- division by a nonzero d keeps the l1 distance of a law to uniform -/
theorem dist_unif [Fintype K] (μ : K → ℝ) (c : ℝ) (d : K) (hd : d ≠ 0) :
    ∑ y, |μ (y * d) - c| = ∑ y, |μ y - c| :=
  Equiv.sum_comp (Equiv.mulRight₀ d hd) (fun y => |μ y - c|)

/-- unbounded adaptive choice (the whole table of G is seen): with u uniform, the chosen nonzero
defect projects to 0 with probability at most 1/|K| -/
theorem adaptive [Fintype K] [DecidableEq τ] [Fintype X] [DecidableEq X] (δ : X → τ → K)
    (pick : (X → K) → X) :
    #{p : (τ → K) × (X → K) | δ (pick (prog δ p.1 p.2 p.2)) ≠ 0 ∧
        p.1 ⬝ᵥ δ (pick (prog δ p.1 p.2 p.2)) = 0} * Fintype.card K
      ≤ Fintype.card ((τ → K) × (X → K)) := by
  have e : #{p : (τ → K) × (X → K) | δ (pick (prog δ p.1 p.2 p.2)) ≠ 0 ∧
        p.1 ⬝ᵥ δ (pick (prog δ p.1 p.2 p.2)) = 0}
      = ∑ G : X → K, #{π : τ → K | δ (pick G) ≠ 0 ∧ π ⬝ᵥ δ (pick G) = 0} := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (X → K)))]
    apply sum_congr rfl
    intro π _
    exact (prog_bij δ π).sum_comp
      (fun G => if δ (pick G) ≠ 0 ∧ π ⬝ᵥ δ (pick G) = 0 then 1 else 0)
  rw [e, sum_mul, Fintype.card_prod, mul_comm, ← smul_eq_mul, ← card_univ (α := X → K), ← sum_const]
  apply sum_le_sum
  intro G _
  by_cases h : δ (pick G) = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_and]
    exact (proj_zero_card _ h).le

/-- Defects that call the oracle: the table u from which the answers G are programmed. -/
def unprog (δ : (X → K) → X → τ → K) (π : τ → K) (G : X → K) (x : X) : K :=
  if π ⬝ᵥ δ G x = 0 then G x else G x * (π ⬝ᵥ δ G x)

/-- If δ reads G only below x in a well-founded order, then for every π each table u programs exactly
one G. So a uniform u gives a uniform G, independent of π. -/
theorem unprog_bij [Fintype K] [Fintype X] (r : X → X → Prop) (wf : WellFounded r)
    (δ : (X → K) → X → τ → K) (below : ∀ G G' x, (∀ y, r y x → G y = G' y) → δ G x = δ G' x)
    (π : τ → K) : Function.Bijective (unprog δ π) := by
  refine Finite.injective_iff_bijective.1 fun G G' h => funext fun x => ?_
  induction x using wf.induction with
  | _ x ih =>
    have e := congrFun h x
    unfold unprog at e
    rw [below G G' x ih] at e
    split_ifs at e with h0
    · exact e
    · exact mul_right_cancel₀ h0 e

/-- Without the order this fails: a defect that reads its own answer programs two tables alike. -/
theorem order_needed : ¬ Function.Injective
    (unprog (K := ℚ) (X := Unit) (τ := Unit) (fun G x _ => G x) (fun _ => 1)) := fun h => by
  have := congrFun (@h (fun _ => 1) (fun _ => -1) (by funext x; simp [unprog, dotProduct])) ()
  norm_num at this

theorem projection_rec (A : V →+ K) (v : X → V) (δ : (X → K) → X → τ → K) (π : τ → K) (G : X → K)
    (hG : ∀ x, unprog δ π G x = A (v x)) (s : Finset X) (h : ∑ x ∈ s, G x • δ G x = 0) :
    A (∑ x ∈ s with π ⬝ᵥ δ G x ≠ 0, v x) = 0 := by
  have h2 := congrArg (fun y => π ⬝ᵥ y) h
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h2
  rw [map_sum, sum_filter]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h2
  rw [← hG]; unfold unprog
  by_cases e : π ⬝ᵥ δ G x = 0 <;> simp [e]

/-- With π and G uniform and independent, a nonzero defect chosen from G projects to 0 with
probability at most 1/|K|. -/
theorem adaptive_rec [Fintype K] [DecidableEq τ] [Fintype X] [DecidableEq X]
    (δ : (X → K) → X → τ → K) (pick : (X → K) → X) :
    #{p : (τ → K) × (X → K) | δ p.2 (pick p.2) ≠ 0 ∧ p.1 ⬝ᵥ δ p.2 (pick p.2) = 0} * Fintype.card K
      ≤ Fintype.card ((τ → K) × (X → K)) := by
  have e : #{p : (τ → K) × (X → K) | δ p.2 (pick p.2) ≠ 0 ∧ p.1 ⬝ᵥ δ p.2 (pick p.2) = 0}
      = ∑ G : X → K, #{π : τ → K | δ G (pick G) ≠ 0 ∧ π ⬝ᵥ δ G (pick G) = 0} := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (X → K)))]
  rw [e, sum_mul, Fintype.card_prod, mul_comm, ← smul_eq_mul, ← card_univ (α := X → K), ← sum_const]
  refine sum_le_sum fun G _ => ?_
  by_cases h : δ G (pick G) = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_and]
    exact (proj_zero_card _ h).le

/-- late subsets in characteristic 2: more than lg|K| weights have a nonempty zero-sum subset -/
theorem late_subset {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (h2 : ∀ x : G, x + x = 0) (w : ι → G) (hc : Fintype.card G < 2 ^ Fintype.card ι) :
    ∃ s : Finset ι, s.Nonempty ∧ ∑ i ∈ s, w i = 0 := by
  obtain ⟨s, t, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun s : Finset ι => ∑ i ∈ s, w i)
    (by rwa [Fintype.card_finset])
  refine ⟨(s \ t) ∪ (t \ s), ?_, ?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hn
    exact hne (Subset.antisymm hn.1 hn.2)
  · rw [sum_union disjoint_sdiff_sdiff]
    have : ∑ i ∈ s \ t, w i = ∑ i ∈ t \ s, w i := sum_sdiff_eq_sum_sdiff_iff.mpr he
    rw [this, h2]

theorem late_subset_256 [Fintype K] [CharP K 2] (hK : Fintype.card K = 2 ^ 256) (w : Fin 257 → K)
    (d : τ → K) : ∃ s : Finset (Fin 257), s.Nonempty ∧ ∑ i ∈ s, w i • d = 0 := by
  obtain ⟨s, hs, h⟩ := late_subset (fun x => CharTwo.add_self_eq_zero x) w
    (by rw [hK, Fintype.card_fin]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  exact ⟨s, hs, by rw [← sum_smul, h, zero_smul]⟩
end DefectProjection
#print axioms DefectProjection.projection
#print axioms DefectProjection.adaptive
#print axioms DefectProjection.unprog_bij
#print axioms DefectProjection.order_needed
#print axioms DefectProjection.projection_rec
#print axioms DefectProjection.adaptive_rec
#print axioms DefectProjection.dist_unif
#print axioms DefectProjection.late_subset_256
