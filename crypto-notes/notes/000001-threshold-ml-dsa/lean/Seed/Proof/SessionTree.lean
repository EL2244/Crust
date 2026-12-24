import Seed.Proof.TimelockTools
/-! # Two general steps: potentials that read the draws, and maps that are one to one on good draws alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α G : Type} {R : Q → Type}

theorem sum_hits_pot (rep : Rep Ω Q R) (hit : Ω → List Q → Q → Prop) (φ : Ω → List Q → ℝ≥0∞) (cost : Q → Bool)
    (ε : ℝ≥0∞) (hstep : ∀ xs x A, Whole rep xs A → (#{ω ∈ A | hit ω xs x} : ℝ≥0∞) + ∑ ω ∈ A, φ ω (x :: xs) ≤
      ∑ ω ∈ A, φ ω xs + (cost x).toNat * ε * #A)
    (p : Prog Q R α) (n : ℕ) (hn : p.Calls cost n) (xs : List Q) (A : Finset Ω) (hA : Whole rep xs A) :
    ∑ ω ∈ A, val (rep ω) (fun _ zs => if ∃ x ys, x :: ys <:+ zs ∧ hit ω ys x then 1 else 0) p xs ≤
      (#{ω ∈ A | ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x} : ℝ≥0∞) + (∑ ω ∈ A, φ ω xs + n * ε * #A) := by
  induction p generalizing n xs A with
  | ret a =>
    simp only [val, Finset.sum_boole]
    exact (le_of_eq (by congr)).trans le_self_add
  | draw q k ih =>
    simp only [val]
    rw [sum_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b n (hn b) xs A hA) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    simp only [val]
    let t := A.image fun ω => rep ω xs x
    have ht : ∀ ω ∈ A, rep ω xs x ∈ t := fun ω hω => Finset.mem_image_of_mem _ hω
    rw [sum_by_reply A (fun ω => rep ω xs x) t ht fun ω y => val (rep ω)
      (fun _ zs => if ∃ x ys, x :: ys <:+ zs ∧ hit ω ys x then 1 else 0) (k y) (x :: xs)]
    have hW : ∀ y, Whole rep (x :: xs) {ω ∈ A | rep ω xs x = y} := fun y ω hω ω' he => by
      have hω := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨hA ω hω.1 ω' fun z ys hz => he z ys (hz.trans (List.suffix_cons x xs)),
        (he x xs List.suffix_rfl).trans hω.2⟩
    refine (Finset.sum_le_sum fun y _ => ih y _ (hn.2 y) (x :: xs) _ (hW y)).trans ?_
    have c1 : ∑ y ∈ t, (#{ω ∈ A | rep ω xs x = y} : ℝ≥0∞) = #A := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise ht).symm
    have c2 : ∑ y ∈ t, (#{ω ∈ {ω ∈ A | rep ω xs x = y} | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} : ℝ≥0∞) =
        #{ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} := by
      have := Finset.card_eq_sum_card_fiberwise (s := {ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z}) (t := t)
        (f := fun ω => rep ω xs x) fun ω hω => ht ω (Finset.mem_filter.1 hω).1
      rw [this, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.filter_comm]
    have c3 : (#{ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} : ℝ≥0∞) ≤
        #{ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} + #{ω ∈ A | hit ω xs x} := by
      have : {ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} ⊆
          {ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} ∪ {ω ∈ A | hit ω xs x} := fun ω hω => by
        obtain ⟨hω, z, ys, hz, hh⟩ := Finset.mem_filter.1 hω
        rcases List.suffix_cons_iff.1 hz with he | hz
        · cases he
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hω, hh⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hω, z, ys, hz, hh⟩)
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have c4 : ∑ y ∈ t, ∑ ω ∈ A with rep ω xs x = y, φ ω (x :: xs) = ∑ ω ∈ A, φ ω (x :: xs) :=
      Finset.sum_fiberwise_of_maps_to ht _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, c1, c2, c4]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn.1
    have e : n - (cost x).toNat = m := by omega
    rw [e, hm, Nat.cast_add]
    calc _ ≤ (#{ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} : ℝ≥0∞) +
          ((#{ω ∈ A | hit ω xs x} + ∑ ω ∈ A, φ ω (x :: xs)) + m * ε * #A) := by
          rw [← add_assoc, ← add_assoc, ← add_assoc]
          gcongr
      _ ≤ _ := by
          refine add_le_add le_rfl ((add_le_add (hstep xs x A hA) le_rfl).trans (le_of_eq ?_))
          ring

theorem sum_good_le {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Set.InjOn (Φ xs) {ω | good ω xs})
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, good ω xs → E₂ a ω xs → E₁ a (Φ xs ω) xs)
    (p : Prog Q R α) (xs : List Q) (A B : Finset Ω) (hAB : ∀ zs, xs <:+ zs → ∀ ω ∈ A, good ω zs → Φ zs ω ∈ B) :
    ∑ ω ∈ A, val (ideal ω) (fun a ys => if E₂ a ω ys ∧ good ω ys then 1 else 0) p xs ≤
      ∑ ω ∈ B, val (rep ω) (fun a ys => if E₁ a ω ys then 1 else 0) p xs := by
  induction p generalizing xs A B with
  | ret a =>
    simp only [val, Finset.sum_boole, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (Φ xs) (fun ω hω => ?_) ((hΦ xs).mono fun ω hω => ?_)
    · have hω := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hAB xs List.suffix_rfl ω hω.1 hω.2.2, hE a xs ω hω.2.2 hω.2.1⟩)
    · exact (Finset.mem_filter.1 (Finset.mem_coe.1 hω)).2.2
  | draw q k ih =>
    simp only [val]
    rw [sum_draw, sum_draw]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs A B hAB
  | ask x k ih =>
    simp only [val]
    let t := A.image (fun ω => ideal ω xs x) ∪ B.image fun ω => rep ω xs x
    rw [sum_by_reply A (fun ω => ideal ω xs x) t (fun ω hω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (ideal ω) (fun a ys => if E₂ a ω ys ∧ good ω ys then 1 else 0) (k y) (x :: xs),
      sum_by_reply B (fun ω => rep ω xs x) t (fun ω hω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep ω) (fun a ys => if E₁ a ω ys then 1 else 0) (k y) (x :: xs)]
    refine Finset.sum_le_sum fun y _ => ih y (x :: xs) _ _ fun zs hzs ω hω hg => ?_
    have hω := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨hAB zs ((List.suffix_cons x xs).trans hzs) ω hω.1 hg, (h zs ω hg x xs hzs).trans hω.2⟩

/-- card_meets_le with the laws of the place asked on A alone. -/
theorem card_meets_on [Fintype G] (get : Ω → G) (set : Ω → G → Ω) (A : Finset Ω)
    (get_set : ∀ ω ∈ A, ∀ g, get (set ω g) = g) (back : ∀ ω ∈ A, ∀ g, set (set ω g) (get ω) = ω)
    (hA : ∀ ω ∈ A, ∀ g, set ω g ∈ A) (B : Ω → Finset G) (hB : ∀ ω ∈ A, ∀ g, B (set ω g) = B ω) (m : Ω → ℕ)
    (hm : ∀ ω ∈ A, #(B ω) ≤ m ω) : #{ω ∈ A | get ω ∈ B ω} * Fintype.card G ≤ ∑ ω ∈ A, m ω := by
  have h1 : #({ω ∈ A | get ω ∈ B ω} ×ˢ (univ : Finset G)) ≤ #(A.sigma fun ω => B ω) := by
    refine Finset.card_le_card_of_injOn (fun y => ⟨set y.1 y.2, get y.1⟩) (fun y hy => ?_) fun y hy y' hy' he => ?_
    · have hy := Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hA _ hy.1 _, by rw [hB _ hy.1]; exact hy.2⟩)
    · have hy := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1).1
      have hy' := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hy')).1).1
      obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
      have e2 := eq_of_heq e2
      refine Prod.ext ?_ (by rw [← get_set y.1 hy y.2, e1, get_set _ hy'])
      rw [← back y.1 hy y.2, e1, e2, back _ hy']
  rw [Finset.card_product, Finset.card_univ, Finset.card_sigma] at h1
  exact h1.trans (Finset.sum_le_sum hm)

variable [Fintype Ω] [Nonempty Ω]
/-- hit is a bad event at a call, and φ the chance that earlier calls have set aside for later hits. -/
theorem hits_pot (rep : Rep Ω Q R) (hit : Ω → List Q → Q → Prop) (φ : Ω → List Q → ℝ≥0∞) (cost : Q → Bool)
    (ε c : ℝ≥0∞) (hc : ∀ ω, φ ω [] ≤ c)
    (hstep : ∀ xs x A, Whole rep xs A → (#{ω ∈ A | hit ω xs x} : ℝ≥0∞) + ∑ ω ∈ A, φ ω (x :: xs) ≤
      ∑ ω ∈ A, φ ω xs + (cost x).toNat * ε * #A)
    (𝒜 : Prog Q R α) (n : ℕ) (hn : 𝒜.Calls cost n) :
    prob rep 𝒜 (fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x) ≤ c + n * ε := by
  have := sum_hits_pot rep hit φ cost ε hstep 𝒜 n hn [] univ fun _ _ _ _ => Finset.mem_univ _
  simp only [List.suffix_nil, reduceCtorEq, false_and, exists_false, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, zero_add, Finset.card_univ] at this
  refine ENNReal.div_le_of_le_mul (le_of_eq_of_le ?_ (this.trans ?_))
  · exact Finset.sum_congr rfl fun ω _ => val_congr _ (fun a ys => by congr) _ _
  · rw [add_mul]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ c fun ω _ => hc ω).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- On each path a map, one to one on the good draws, sends them to draws on which rep answers as ideal does. -/
theorem good_le {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Set.InjOn (Φ xs) {ω | good ω xs})
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, good ω xs → E₂ a ω xs → E₁ a (Φ xs ω) xs) (𝒜 : Prog Q R α) :
    prob ideal 𝒜 (fun a ω xs => E₂ a ω xs ∧ good ω xs) ≤ prob rep 𝒜 E₁ := by
  have := sum_good_le Φ hΦ h hE 𝒜 [] univ univ fun _ _ _ _ _ => Finset.mem_univ _
  refine ENNReal.div_le_div_right (le_of_eq_of_le ?_ this) _
  exact Finset.sum_congr rfl fun ω _ => val_congr _ (fun a ys => by congr) _ _

/-- Two games that follow one ideal game in this way differ by the chance of a bad run of the ideal game at most. -/
theorem close_good {rep rep' ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ Φ' : List Q → Ω → Ω)
    (hΦ : ∀ xs, Set.InjOn (Φ xs) {ω | good ω xs}) (hΦ' : ∀ xs, Set.InjOn (Φ' xs) {ω | good ω xs})
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    (h' : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep' (Φ' xs ω) ys x = ideal ω ys x)
    (𝒜 : Prog Q R α) (D : α → Prop) :
    |(prob rep 𝒜 fun a _ _ => D a).toReal - (prob rep' 𝒜 fun a _ _ => D a).toReal| ≤
      (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have r := fun {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b) => ENNReal.toReal_mono hb h
  have h1 := r (prob_ne_top _ _ _) (good_le Φ hΦ h (E₁ := fun a _ _ => D a) (E₂ := fun a _ _ => D a)
    (fun _ _ _ _ e => e) 𝒜)
  have h2 := r (prob_ne_top _ _ _) (good_le Φ' hΦ' h' (E₁ := fun a _ _ => D a) (E₂ := fun a _ _ => D a)
    (fun _ _ _ _ e => e) 𝒜)
  have h3 := r (prob_ne_top _ _ _) (good_le Φ hΦ h (E₁ := fun a _ _ => ¬ D a) (E₂ := fun a _ _ => ¬ D a)
    (fun _ _ _ _ e => e) 𝒜)
  have h4 := r (prob_ne_top _ _ _) (good_le Φ' hΦ' h' (E₁ := fun a _ _ => ¬ D a) (E₂ := fun a _ _ => ¬ D a)
    (fun _ _ _ _ e => e) 𝒜)
  rw [toReal_not rep 𝒜 fun a _ _ => D a] at h3
  rw [toReal_not rep' 𝒜 fun a _ _ => D a] at h4
  have h6 := r (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, prob_ne_top _ _ _⟩)
    ((prob_mono ideal 𝒜 (E := fun _ ω xs => good ω xs)
      (E' := fun a ω xs => (D a ∧ good ω xs) ∨ (¬ D a ∧ good ω xs)) fun a ω xs hg => by
        by_cases hD : D a
        · exact .inl ⟨hD, hg⟩
        · exact .inr ⟨hD, hg⟩).trans (prob_or_le ideal 𝒜 _ _))
  rw [ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _)] at h6
  rw [toReal_not ideal 𝒜 fun _ ω xs => good ω xs, abs_le]
  constructor <;> linarith
end Seed.Tree
