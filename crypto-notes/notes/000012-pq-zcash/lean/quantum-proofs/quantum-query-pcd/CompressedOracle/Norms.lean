import CompressedOracle.Picture
/-! Norms, families of vectors and diagonal projections. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {I I' T : Type} [Fintype I] [Fintype I'] [Fintype T]
/-- the norm of a direct sum -/
def nf (a : T → I → ℂ) : ℝ := √(∑ t, nn (a t))
lemma nn0 (v : I → ℂ) : 0 ≤ nn v := sum_nonneg fun _ _ => by positivity
lemma nr0 (v : I → ℂ) : 0 ≤ nr v := Real.sqrt_nonneg _
lemma nf0 (a : T → I → ℂ) : 0 ≤ nf a := Real.sqrt_nonneg _
lemma nr_sq (v : I → ℂ) : nr v ^ 2 = nn v := Real.sq_sqrt (nn0 v)
lemma nf_sq (a : T → I → ℂ) : nf a ^ 2 = ∑ t, nn (a t) := Real.sq_sqrt (sum_nonneg fun _ _ => nn0 _)
lemma nr_norm (v : I → ℂ) : nr v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖ := by rw [EuclideanSpace.norm_eq]; rfl
lemma nr_add (u v : I → ℂ) : nr (u + v) ≤ nr u + nr v := by
  rw [nr_norm, nr_norm, nr_norm]; exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ I) (WithLp.toLp 2 v)
lemma nn_neg (v : I → ℂ) : nn (-v) = nn v := by simp [nn]
lemma nn_sub_comm (u v : I → ℂ) : nn (u - v) = nn (v - u) := by rw [← nn_neg, neg_sub]
lemma nr_sub (u v : I → ℂ) : nr (u - v) ≤ nr u + nr v := by
  have := nr_add u (-v); rwa [← sub_eq_add_neg, nr, nr, nr, nn_neg] at this
lemma nf_nr (a : T → I → ℂ) : nf a = nr fun x : T × I => a x.1 x.2 := by simp [nf, nr, nn, Fintype.sum_prod_type]
lemma nf_add (a b : T → I → ℂ) : nf (fun t => a t + b t) ≤ nf a + nf b := by
  rw [nf_nr, nf_nr, nf_nr]; exact nr_add _ _
lemma nf_sub (a b : T → I → ℂ) : nf (fun t => a t - b t) ≤ nf a + nf b := by
  rw [nf_nr, nf_nr, nf_nr]; exact nr_sub _ _
lemma nf_le {a : T → I → ℂ} {b : T → I' → ℂ} (h : ∀ t, nn (a t) ≤ nn (b t)) : nf a ≤ nf b :=
  Real.sqrt_le_sqrt (sum_le_sum fun t _ => h t)
lemma nf_le_of_sq {a : T → I → ℂ} {x : ℝ} (x0 : 0 ≤ x) (h : ∑ t, nn (a t) ≤ x ^ 2) : nf a ≤ x := Real.sqrt_le_iff.2 ⟨x0, h⟩
lemma sq_le_of_nf {a : T → I → ℂ} {x : ℝ} (h : nf a ≤ x) : ∑ t, nn (a t) ≤ x ^ 2 := by
  rw [← nf_sq]; exact pow_le_pow_left₀ (nf0 a) h 2
lemma nr_le {u : I → ℂ} {v : I' → ℂ} (h : nn u ≤ nn v) : nr u ≤ nr v := Real.sqrt_le_sqrt h
lemma nn_dot (v : I → ℂ) : (nn v : ℂ) = star v ⬝ᵥ v := by
  simp only [nn, dotProduct]; push_cast
  exact sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
lemma nn_iso [DecidableEq I] {A : Matrix I' I ℂ} (h : Aᴴ * A = 1) (v : I → ℂ) : nn (A *ᵥ v) = nn v := by
  apply Complex.ofReal_injective
  rw [nn_dot, nn_dot, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
lemma nn_cut (E : I → Prop) (v : I → ℂ) : nn (cut E v) = ∑ i, if E i then ‖v i‖ ^ 2 else 0 :=
  sum_congr rfl fun i _ => by unfold cut; split_ifs <;> simp
lemma cut_mono {E E' : I → Prop} {v : I → ℂ} (h : ∀ i, v i ≠ 0 → E i → E' i) : nn (cut E v) ≤ nn (cut E' v) := by
  rw [nn_cut, nn_cut]
  refine sum_le_sum fun i _ => ?_
  by_cases z : v i = 0
  · simp [z]
  · split_ifs with a b
    exacts [le_rfl, absurd (h i z a) b, by positivity, le_rfl]
lemma cut_true (v : I → ℂ) : cut (fun _ => True) v = v := by funext i; simp [cut]
lemma cut_le (E : I → Prop) (v : I → ℂ) : nn (cut E v) ≤ nn v := by
  simpa [cut_true] using cut_mono (E := E) (E' := fun _ => True) (v := v) fun _ _ _ => trivial
lemma cut_congr {E E' : I → Prop} {v : I → ℂ} (h : ∀ i, v i ≠ 0 → (E i ↔ E' i)) : cut E v = cut E' v := by
  funext i; unfold cut
  by_cases z : v i = 0
  · simp [z]
  · simp [h i z]
lemma cut_ne {E : I → Prop} {v : I → ℂ} {i} (h : cut E v i ≠ 0) : E i ∧ v i ≠ 0 := by
  unfold cut at h; split_ifs at h with a
  exacts [⟨a, h⟩, absurd rfl h]
lemma cut_cut (E E' : I → Prop) (v : I → ℂ) : cut E (cut E' v) = cut (fun i => E i ∧ E' i) v := by
  funext i; unfold cut; by_cases E i <;> by_cases E' i <;> simp [*]
lemma cut_sub (E : I → Prop) (u v : I → ℂ) : cut E (u - v) = cut E u - cut E v := by
  funext i; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
lemma cut_add_not (E : I → Prop) (v : I → ℂ) : cut E v + cut (fun i => ¬ E i) v = v := by
  funext i; simp only [cut, Pi.add_apply]; split_ifs <;> simp
lemma cut_or (E E' : I → Prop) (v : I → ℂ) : nn (cut (fun i => E i ∨ E' i) v) ≤ nn (cut E v) + nn (cut E' v) := by
  rw [nn_cut, nn_cut, nn_cut, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases E i <;> by_cases E' i <;> simp [*]
/-- each basis state lies in at most b of the events -/
lemma cut_sum {E : T → I → Prop} {v : I → ℂ} {b : ℝ} (h : ∀ i, v i ≠ 0 → (#(univ.filter (E · i)) : ℝ) ≤ b) :
    ∑ t, nn (cut (E t) v) ≤ b * nn v := by
  simp only [nn_cut]
  rw [sum_comm, nn, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases z : v i = 0
  · simp [z]
  · rw [← sum_filter, sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (h i z) (by positivity)
lemma cut_sum' {α : Type} {E : T → I → Prop} {v : I → ℂ} {b : ℕ} (g : T → α) (s : I → Finset α)
    (h : ∀ i, v i ≠ 0 → #(s i) ≤ b ∧ (∀ t, E t i → g t ∈ s i) ∧ ∀ t t', E t i → E t' i → g t = g t' → t = t') :
    ∑ t, nn (cut (E t) v) ≤ b * nn v := cut_sum fun i z => Nat.cast_le.2 (le_trans (card_le_card_of_injOn g
  (fun t a => (h i z).2.1 t (mem_filter.1 a).2) fun t a t' a' => (h i z).2.2 t t' (mem_filter.1 a).2 (mem_filter.1 a').2) (h i z).1)
lemma nr_tri (u v : I → ℂ) : nr u ≤ nr v + nr (u - v) := by simpa using nr_add v (u - v)
lemma cut_exists {E : T → I → Prop} (v : I → ℂ) : nn (cut (fun i => ∃ t, E t i) v) ≤ ∑ t, nn (cut (E t) v) := by
  simp only [nn_cut]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split_ifs with a
  · obtain ⟨t, a⟩ := a
    exact le_trans (by rw [if_pos a]) (single_le_sum (f := fun t => if E t i then ‖v i‖ ^ 2 else 0)
      (fun _ _ => by positivity) (mem_univ t))
  · exact sum_nonneg fun _ _ => by positivity
lemma cut_fibres (g : I → T) (v : I → ℂ) : ∑ t, nn (cut (g · = t) v) = nn v := by
  simp only [nn_cut]; rw [sum_comm]; simp [nn]
lemma cut_mulVec {A : Matrix I' I ℂ} {E' : I' → Prop} {E : I → Prop} {v : I → ℂ}
    (h : ∀ x y, A x y ≠ 0 → v y ≠ 0 → (E' x ↔ E y)) : cut E' (A *ᵥ v) = A *ᵥ cut E v := by
  funext x
  simp only [cut, mulVec, dotProduct]
  have : ∀ y, A x y * (if E y then v y else 0) = if E' x then A x y * v y else 0 := fun y => by
    by_cases a : A x y = 0
    · simp [a]
    by_cases b : v y = 0
    · simp [b]
    simp [h x y a b]
  simp only [this]; split_ifs <;> simp
lemma mulVec_ne {A : Matrix I' I ℂ} {v : I → ℂ} {x} (h : (A *ᵥ v) x ≠ 0) : ∃ y, A x y ≠ 0 ∧ v y ≠ 0 := by
  obtain ⟨y, -, n⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, mul_ne_zero_iff.1 n⟩
end QueryPcd
