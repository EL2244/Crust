import Common.Tools.Mean
open Common

noncomputable section
namespace Gyre.Async.Count
open Function
open scoped ENNReal Classical

section Maps
variable {α β γ ι X : Type}

theorem mean_le_mean_of_injOn (p : PMF α) (q : PMF β) (S : Set α) (Φ : α → β) (g : α → ℝ≥0∞) (g' : β → ℝ≥0∞)
    (hinj : Set.InjOn Φ S) (hmass : ∀ x ∈ S, p x ≤ q (Φ x)) (hout : ∀ x, x ∉ S → g x = 0)
    (hg : ∀ x ∈ S, g x ≤ g' (Φ x)) : mean p g ≤ mean q g' := by
  unfold mean
  have e : ∑' x, p x * g x = ∑' x : S, p x * g x := by
    rw [tsum_subtype S fun x => p x * g x]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hout x hx, mul_zero]
  rw [e]
  calc ∑' x : S, p x * g x ≤ ∑' x : S, q (Φ x) * g' (Φ x) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul' (hmass x x.2) (hg x x.2)
    _ ≤ ∑' y, q y * g' y :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : S => Φ x) (Set.injOn_iff_injective.1 hinj)
          fun y => q y * g' y

theorem mean_le_of_injOn (p : PMF α) (q : PMF β) (S : α → Prop) (E : β → Prop) (Φ : α → β)
    (hinj : ∀ x y, S x → S y → Φ x = Φ y → x = y) (hmass : ∀ x, S x → p x ≤ q (Φ x)) (hmap : ∀ x, S x → E (Φ x)) :
    mean p (fun x => ind (S x)) ≤ mean q (fun y => ind (E y)) := by
  refine mean_le_mean_of_injOn p q {x | S x} Φ _ _ (fun x hx y hy h => hinj x y hx hy h) hmass
    (fun x hx => ?_) fun x hx => ind_mono fun _ => hmap x hx
  unfold ind
  exact if_neg hx

end Maps

section Product
variable {ι : Type} [Fintype ι] {X : ι → Type}

theorem tsum_prod_pi (f : ∀ i, X i → ℝ≥0∞) : ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a := by
  revert X
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {X : ι → Type} (f : ∀ i, X i → ℝ≥0∞),
    ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a) ?_ ?_ ?_ ι
  · intro α β _ e ih X f
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← (Equiv.piCongrLeft X e).tsum_eq, ← e.prod_comp fun i => ∑' a, f i a, ← ih fun a => f (e a)]
    refine tsum_congr fun ω => ?_
    rw [← e.prod_comp]
    simp
  · intro X f
    simp
  · intro α _ ih X f
    rw [← (Equiv.piOptionEquivProd (β := X)).symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option,
      ← ih fun a => f (some a), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [Fintype.prod_option]
    rfl

def prodDist (p : ∀ i, PMF (X i)) : PMF (∀ i, X i) :=
  ⟨fun ω => ∏ i, p i (ω i), ENNReal.summable.hasSum_iff.2 (by rw [tsum_prod_pi]; simp [PMF.tsum_coe])⟩

theorem prodDist_apply (p : ∀ i, PMF (X i)) (ω : ∀ i, X i) : prodDist p ω = ∏ i, p i (ω i) := rfl

theorem unif_eq_prodDist [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    unif (∀ i, X i) = prodDist fun i => unif (X i) := by
  ext v
  rw [prodDist_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inl (by simp)

theorem mean_prodDist_update [DecidableEq ι] (p : ∀ i, PMF (X i)) (i : ι) (g : (∀ i, X i) → ℝ≥0∞) :
    mean (prodDist p) g = mean (p i) fun a => mean (prodDist p) fun ω => g (update ω i a) := by
  have split : ∀ G : (∀ i, X i) → ℝ≥0∞, mean (prodDist p) G =
      ∑' a : X i, ∑' w : ∀ j : {j // j ≠ i}, X j, p i a * (∏ j : {j // j ≠ i}, p j (w j)) *
        G ((Equiv.piSplitAt i X).symm (a, w)) := by
    intro G
    unfold mean
    rw [← (Equiv.piSplitAt i X).symm.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun a => tsum_congr fun w => ?_
    rw [prodDist_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 2
    · simp
    · exact Finset.prod_congr rfl fun j _ => by simp [Equiv.piSplitAt, j.2]
  have hup : ∀ (a b : X i) (w : ∀ j : {j // j ≠ i}, X j),
      update ((Equiv.piSplitAt i X).symm (b, w)) i a = (Equiv.piSplitAt i X).symm (a, w) := by
    intro a b w
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Equiv.piSplitAt, hj]
  have inner : ∀ a, mean (prodDist p) (fun ω => g (update ω i a)) =
      ∑' w : ∀ j : {j // j ≠ i}, X j, (∏ j : {j // j ≠ i}, p j (w j)) * g ((Equiv.piSplitAt i X).symm (a, w)) := by
    intro a
    rw [split fun ω => g (update ω i a)]
    simp only [hup]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun w => ?_
    simp only [mul_assoc]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [split g]
  simp_rw [inner]
  unfold mean
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [mul_assoc]

end Product

end Gyre.Async.Count
