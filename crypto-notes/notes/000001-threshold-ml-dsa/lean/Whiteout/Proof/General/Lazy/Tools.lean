import Whiteout.Proof.General.Games
/-! # Lazy commitments: means and resampling -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Lazy
variable {α β : Type}
noncomputable def Ex (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a
noncomputable def ind (b : Prop) : ℝ≥0∞ := if b then 1 else 0
lemma ind_le_one (b : Prop) : ind b ≤ 1 := by unfold ind; split_ifs <;> simp
lemma ind_true {b : Prop} (h : b) : ind b = 1 := if_pos h

lemma Pr_eq (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => ind (E a) := by
  unfold Pr Ex ind
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [Set.indicator, h]

lemma Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma Ex_bind (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind g) f = Ex p fun a => Ex (g a) f := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

lemma Ex_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) : Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, Ex_bind]; simp only [Function.comp, Ex_pure]

lemma Ex_const (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  unfold Ex; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma Ex_mono_supp {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    Ex p f ≤ Ex p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

lemma Ex_mono {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  Ex_mono_supp fun a _ => h a

lemma Ex_add (p : PMF α) (f g : α → ℝ≥0∞) : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  unfold Ex; simp only [mul_add]; exact ENNReal.tsum_add

lemma Ex_le_one (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : Ex p f ≤ 1 :=
  (Ex_mono h).trans (Ex_const p 1).le

lemma Ex_comm (p : PMF α) (q : PMF β) (h : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q fun b => h a b) = Ex q fun b => Ex p fun a => h a b := by
  unfold Ex
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

lemma Ex_sum {ι : Type} (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    Ex p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, Ex p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Ex_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, Ex_add, ih]

lemma Ex_exists_le {ι : Type} (p : PMF α) (s : Finset ι) (E : ι → α → Prop) (c : ℝ≥0∞)
    (h : ∀ i ∈ s, (Ex p fun a => ind (E i a)) ≤ c) :
    (Ex p fun a => ind (∃ i ∈ s, E i a)) ≤ s.card * c := by
  calc _ ≤ Ex p (fun a => ∑ i ∈ s, ind (E i a)) := Ex_mono fun a => by
          by_cases hx : ∃ i ∈ s, E i a
          · obtain ⟨i, hi, he⟩ := hx
            refine (ind_le_one _).trans ?_
            rw [← ind_true he]
            exact Finset.single_le_sum (f := fun i => ind (E i a)) (fun _ _ => zero_le) hi
          · simp [ind, hx]
    _ = ∑ i ∈ s, Ex p fun a => ind (E i a) := Ex_sum p s _
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = _ := by simp

lemma Ex_unif (X : Type) [Fintype X] [Nonempty X] (f : X → ℝ≥0∞) :
    Ex (unif X) f = (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x, f x := by
  unfold Ex unif
  rw [tsum_fintype, Finset.mul_sum]
  simp [PMF.uniformOfFintype_apply]

lemma Ex_unif_eq (X : Type) [Fintype X] [Nonempty X] (c : X) :
    (Ex (unif X) fun x => ind (x = c)) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [Ex_unif]; simp [ind]

lemma Ex_unif_mem (X : Type) [Fintype X] [Nonempty X] (s : Finset X) :
    (Ex (unif X) fun x => ind (x ∈ s)) ≤ s.card * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have := Ex_exists_le (unif X) s (fun c x => x = c) _ fun c _ => (Ex_unif_eq X c).le
  simpa using this

lemma Ex_unif_update {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq X] (x : X)
    (f : (X → Y) → ℝ≥0∞) :
    Ex (unif (X → Y)) f = Ex (unif (X → Y)) fun g => Ex (unif Y) fun y => f (Function.update g x y) := by
  simp only [Ex_unif]
  congr 1
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : (X → Y) × Y ≃ (X → Y) × Y :=
    ⟨fun p => (Function.update p.1 x p.2, p.1 x), fun p => (Function.update p.1 x p.2, p.1 x),
      fun p => by simp, fun p => by simp⟩
  have h := Equiv.sum_comp e fun p => f p.1
  simp only [e, Equiv.coe_fn_mk] at h
  rw [h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

noncomputable def iid {ι Z : Type} (D : ι → PMF Z) (z : Z) : List ι → PMF (ι → Z)
  | [] => PMF.pure fun _ => z
  | a :: l => (iid D z l).bind fun R => (D a).map (Function.update R a)

lemma Ex_iid_update {ι Z : Type} (D : ι → PMF Z) (z : Z) (l : List ι) (k : ι) (hk : k ∈ l)
    (f : (ι → Z) → ℝ≥0∞) :
    Ex (iid D z l) f = Ex (iid D z l) fun R => Ex (D k) fun r => f (Function.update R k r) := by
  induction l generalizing f with
  | nil => simp at hk
  | cons a l ih =>
    simp only [iid, Ex_bind, Ex_map]
    by_cases h : k = a
    · subst h
      simp only [Function.update_idem, Ex_const]
    · have hk' : k ∈ l := by simpa [h] using hk
      rw [ih hk']
      congr 1
      funext R
      rw [Ex_comm]
      simp only [Function.update_comm h]

lemma intertwine {S0 S1 : Type} (st0 : S0 → PMF S0) (st1 : S1 → PMF S1) (i0 : PMF S0) (i1 : PMF S1)
    (φ : S1 → PMF S0) (Inv : ℕ → S1 → Prop) (N : ℕ) (e : ℝ≥0∞)
    (hi : ∀ f, Ex i0 f = Ex i1 fun s => Ex (φ s) f)
    (h0 : ∀ s ∈ i1.support, Inv 0 s)
    (hs : ∀ k s, Inv k s → ∀ s' ∈ (st1 s).support, Inv (k + 1) s')
    (hstep : ∀ k < N, ∀ s, Inv k s → ∀ f : S0 → ℝ≥0∞, (∀ a, f a ≤ 1) →
      (Ex (φ s) fun a => Ex (st0 a) f) ≤ (Ex (st1 s) fun s' => Ex (φ s') f) + e) :
    ∀ n ≤ N, ∀ f : S0 → ℝ≥0∞, (∀ a, f a ≤ 1) →
      Ex (run st0 i0 n) f ≤ (Ex (run st1 i1 n) fun s => Ex (φ s) f) + n * e := by
  have inv : ∀ n, ∀ s ∈ (run st1 i1 n).support, Inv n s := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro s' h
      rw [run, PMF.mem_support_bind_iff] at h
      obtain ⟨s, h1, h2⟩ := h
      exact hs n s (ih s h1) s' h2
  intro n
  induction n with
  | zero => intro _ f _; simp [run, hi]
  | succ n ih =>
    intro hn f hf
    rw [run, run, Ex_bind, Ex_bind]
    refine (ih (by omega) _ fun a => Ex_le_one _ hf).trans ?_
    refine (add_le_add_left (Ex_mono_supp fun s h => hstep n (by omega) s (inv n s h) f hf) _).trans ?_
    rw [Ex_add, Ex_const, add_assoc]
    push_cast
    rw [add_mul, one_mul, add_comm e]

end Whiteout.General.Lazy
