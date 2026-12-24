import Refine.GlazeProof.Proof.SoundEqs
/-! # The relations on the columns, and the count of challenges -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Classical

/-- Column c of w, as the verifier reads it at the point c + 1. -/
def column (w : Place → F) (c : ℕ) : Reading := ⟨(lagrange 16 · (c + 1 : ℕ)), fun p => w (p.1, c)⟩
theorem small_ne {i j : ℕ} (hi : i < 16) (hj : j < 16) (h : i ≠ j) : ((i + 1 : ℕ) : F) - (j + 1 : ℕ) ≠ 0 := fun e => by
  have := cast_inj (a := (i + 1 : ℕ)) (b := (j + 1 : ℕ)) (by simpa using sub_eq_zero.1 e) (by rw [abs_lt]; constructor <;> omega)
  omega
theorem lagrange_at {i c : ℕ} (hi : i < 16) (hc : c < 16) : lagrange 16 i (c + 1 : ℕ) = if c = i then 1 else 0 := by
  unfold lagrange
  split_ifs with h
  · subst h
    exact prod_eq_one fun j hj => div_self (small_ne hc (mem_range.1 (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm)
  · exact prod_eq_zero (mem_erase.2 ⟨h, mem_range.2 hc⟩) (by rw [sub_self, zero_div])

/-- The form is the sum of its values on the columns. -/
def Splits (φ : Reading → F) : Prop := ∀ w, ∑ c ∈ range 16, φ (column w c) = φ ⟨1, w⟩
theorem Splits.one {p : Place} (h : p.2 < 16) : Splits fun r => r.one p := fun w => by
  simp only [Reading.one, column, Pi.one_apply, one_mul]
  rw [sum_congr rfl fun c hc => by rw [lagrange_at h (mem_range.1 hc), ite_mul, one_mul, zero_mul]]
  simp [h]
theorem Splits.two {p q : Place} (h : p.2 < 16) (e : p.2 = q.2) : Splits fun r => r.two p q := fun w => by
  simp only [Reading.two, column, Pi.one_apply, one_mul]
  rw [sum_congr rfl fun c hc => by rw [lagrange_at h (mem_range.1 hc), ite_mul, ite_mul, one_mul, zero_mul, zero_mul]]
  obtain ⟨q1, q2⟩ := q
  cases e
  simp [h]
theorem Splits.zero : Splits fun _ => 0 := fun _ => by simp
theorem Splits.add {f g} (hf : Splits f) (hg : Splits g) : Splits fun r => f r + g r := fun w => by
  rw [sum_add_distrib, hf, hg]
theorem Splits.sub {f g} (hf : Splits f) (hg : Splits g) : Splits fun r => f r - g r := fun w => by
  rw [sum_sub_distrib, hf, hg]
theorem Splits.neg {f} (hf : Splits f) : Splits fun r => -f r := fun w => by rw [sum_neg_distrib, hf]
theorem Splits.mul {f} (a : F) (hf : Splits f) : Splits fun r => a * f r := fun w => by rw [← mul_sum, hf]
theorem Splits.sum {f : ℕ → Reading → F} (n : ℕ) (hf : ∀ i, Splits (f i)) : Splits fun r => ∑ i ∈ range n, f i r := fun w => by
  rw [sum_comm]; exact sum_congr rfl fun i _ => hf i w
theorem Splits.ite {f g} (p : Prop) [Decidable p] (hf : Splits f) (hg : Splits g) : Splits fun r => if p then f r else g r := by
  by_cases h : p
  · simpa only [if_pos h] using hf
  · simpa only [if_neg h] using hg
theorem Splits.entry (f i : ℕ) : Splits fun r => r.one (entry f i) := .one (Nat.mod_lt _ (by decide))
theorem Splits.pair (f g i : ℕ) : Splits fun r => r.two (Argument.entry f i) (Argument.entry g i) :=
  .two (Nat.mod_lt _ (by decide)) rfl
theorem Splits.digits (f i m : ℕ) : Splits fun r => r.digits (Argument.entry f) i m := .sum _ fun _ => .mul _ (.entry _ _)
theorem Splits.a (t : ℕ) : Splits fun r => r.a t := .sum _ fun _ => .mul _ (.entry _ _)
theorem Splits.kappa (m : ℕ) : Splits fun r => r.kappa m := .ite _ (.entry _ _) (.ite _ .zero (.neg (.entry _ _)))
theorem Splits.shellEnd (l : List ℕ) : Splits fun r => r.shellEnd l :=
  .add (.sum _ fun _ => .mul _ (.entry _ _)) (.sum _ fun _ => .mul _ (.entry _ _))
theorem Splits.kk : Splits fun r => r.kk := .sum _ fun _ => .pair _ _ _

theorem splits (s : Input) : ∀ g ∈ globals s, Splits g.form := by
  simp only [globals, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨fun t _ => .sub (.entry _ _) (.ite _ (.digits _ _ _) (.digits _ _ _)),
    .add (.sum _ fun t => .sum _ fun k => .sum _ fun k' => .mul _ (.two (Nat.mod_lt _ (by decide)) ?_)) (.digits _ _ _),
    .sum _ fun _ => .entry _ _, .sub (.sum _ fun _ => .mul _ (.entry _ _)) (.entry _ _),
    .sum _ fun _ => .entry _ _, .sub (.sum _ fun _ => .mul _ (.entry _ _)) (.entry _ _),
    .sub (.sum _ fun _ => .entry _ _) (.entry _ _), .sub (.sub (.entry _ _) (.shellEnd _)) (.digits _ _ _),
    .sub (.sub (.shellEnd _) (.entry _ _)) (.digits _ _ _)⟩,
    fun t _ => .sub (.entry _ _) (.sum _ fun _ => .mul _ (.kappa _))⟩,
    .sub (.entry _ _) (.digits _ _ _), .sub (.neg .kk) (.digits _ _ _),
    .sub (.add .kk (.mul _ (.entry _ _))) (.digits _ _ _)⟩,
    fun t _ => .sub (.entry _ _) (.sum _ fun _ => .mul _ (.a _))⟩,
    .sub (.sub (.sum _ fun _ => .pair _ _ _) (.mul _ (.entry _ _))) (.digits _ _ _), .sub (.entry _ _) (.digits _ _ _),
    .sub (.sub (.sub (.mul _ (.pair _ _ _)) (.entry _ _)) (.digits _ _ _)) (.mul _ (.entry _ _))⟩,
    fun j _ => .add (.entry _ _) (.mul _ (.entry _ _))⟩
  show (272 * k + t) % 16 = (272 * k' + t) % 16
  omega

theorem combine_sum {α : Type} (l : List α) (γ : List F) (f : ℕ → α → F) (n : ℕ) :
    ∑ c ∈ range n, combine γ (l.map (f c)) = combine γ (l.map fun g => ∑ c ∈ range n, f c g) := by
  induction l generalizing γ with
  | nil => simp [combine]
  | cons a l ih => cases γ with
    | nil => simp [combine]
    | cons x γ =>
      have := ih γ
      simp only [combine, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [sum_add_distrib, this, mul_sum]
theorem combine_sub {α : Type} (l : List α) (γ : List F) (f g : α → F) :
    combine γ (l.map fun x => f x - g x) = combine γ (l.map f) - combine γ (l.map g) := by
  induction l generalizing γ with
  | nil => simp [combine]
  | cons a l ih => cases γ with
    | nil => simp [combine]
    | cons x γ =>
      have := ih γ
      simp only [combine, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this]; ring

theorem onColumns' : OnColumns := by
  intro s w γ q1 q2 m1 m2 h
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [← (h c hc).1, prod_eq_zero (mem_range.2 hc) (sub_self _), zero_mul]
  · have e : ∑ c ∈ range 16, (_ : F) = ∑ c ∈ range 16, (m2 c + combine (γ.drop 103) ((globals s).map (·.form (column w c)))) :=
      sum_congr rfl fun c hc => (h c (mem_range.1 hc)).2
    have h16 : (16 : F) ≠ 0 := by decide
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ h16,
      combine_sum (globals s) _ fun c g => g.form (column w c),
      List.map_congr_left fun g hg => splits s g hg w] at e
    rw [combine_sub]
    linear_combination e

theorem combine_eq (γ x : List F) (n : ℕ) (h : γ.length ≤ n) : combine γ x = ∑ i ∈ range n, γ.getD i 0 * x.getD i 0 := by
  induction γ generalizing x n with
  | nil => simp [combine]
  | cons a γ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    cases x with
    | nil => simp [combine]
    | cons b x =>
      rw [sum_range_succ']
      have := ih x n (by simpa using h)
      simp only [combine, List.zipWith_cons_cons, List.sum_cons, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      rw [this, add_comm]
theorem combine_ofFn {n : ℕ} (γ : Fin n → F) (x : List F) : combine (List.ofFn γ) x = ∑ i, γ i * x.getD i 0 := by
  rw [combine_eq _ _ n (by simp), sum_range]
  exact sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]
theorem combine_drop (γ x : List F) (k : ℕ) : combine (γ.drop k) x = combine γ (List.replicate k 0 ++ x) := by
  induction k generalizing γ with
  | zero => rfl
  | succ k ih => cases γ with
    | nil => simp [combine]
    | cons a γ =>
      have := ih γ
      simp only [combine, List.drop_succ_cons, List.replicate_succ, List.cons_append, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this, mul_zero, zero_add]

/-- A linear equation with a coefficient that is not zero has at most one solution in P. -/
theorem card_line {n : ℕ} (Q : (Fin (n + 1) → F) → Prop) (v : Fin (n + 1) → F) (μ : F) (j : Fin (n + 1)) (hj : v j ≠ 0)
    (h : ∀ γ, Q γ → ∑ i, γ i * v i = μ) : Nat.card {γ // Q γ} ≤ Moulin.P ^ n := by
  have : Nat.card (Fin n → F) = Moulin.P ^ n := by simp
  rw [← this]
  refine Nat.card_le_card_of_injective (fun γ i => γ.1 (j.succAbove i)) fun a b e => Subtype.ext ?_
  have e' : ∀ i, a.1 (j.succAbove i) = b.1 (j.succAbove i) := congrFun e
  have ha := h a.1 a.2
  have hb := h b.1 b.2
  rw [Fin.sum_univ_succAbove _ j] at ha hb
  simp only [e'] at ha
  have : a.1 j = b.1 j := mul_right_cancel₀ hj (add_right_cancel (ha.trans hb.symm))
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · exact this
  · exact e' k

theorem fewChallenges' : FewChallenges := by
  intro s w μ h
  have lp : parallels.length = 103 := by simp [parallels]
  have lg : (globals s).length = 659 := by simp [globals]
  rw [Meets, not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨f, hf, c, hc, ne⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    refine card_line (n := 761) _ (fun i => (parallels.map (· fun r => w (r, c))).getD i 0) 0 ⟨j, by omega⟩ ?_
      fun γ hγ => by rw [← combine_ofFn]; exact hγ.1 c hc
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]; exact ne
  · push Not at h
    obtain ⟨g, hg, ne⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    refine card_line (n := 761) _
      (fun i => (List.replicate 103 0 ++ (globals s).map fun g : Global => g.target - g.form ⟨1, w⟩).getD i 0) μ ⟨103 + j, by omega⟩ ?_
      fun γ hγ => by rw [← combine_ofFn, ← combine_drop]; exact hγ.2
    show (List.replicate 103 0 ++ _).getD (103 + j) 0 ≠ 0
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    exact sub_ne_zero.2 ne.symm

end Refine.Glaze.Argument
