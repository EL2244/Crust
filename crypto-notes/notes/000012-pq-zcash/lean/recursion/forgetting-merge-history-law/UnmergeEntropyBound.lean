import Mathlib
/-! The bound on the state needed for strong unmerge (Theorem 11), with Shannon entropy on a finite
probability space, in nats. -/
set_option linter.deprecated false
namespace Undo
open Finset Real Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ)

/-- a random variable is used through the partition it induces; joint variable = ⊓ -/
def mass (S : Setoid Ω) (w : Ω) : ℝ := ∑ a, if S a w then p a else 0
def H (S : Setoid Ω) : ℝ := ∑ w, p w * (- log (mass p S w))
/-- conditional mutual information I(A;B|Z) -/
def I (A B Z : Setoid Ω) : ℝ := H p (A ⊓ Z) + H p (B ⊓ Z) - H p (A ⊓ B ⊓ Z) - H p Z
structure Prob : Prop where
  pos : ∀ w, 0 < p w
  one : ∑ w, p w = 1
variable {p}

lemma mass_pos (h : Prob p) (S : Setoid Ω) (w : Ω) : 0 < mass p S w := by
  have := single_le_sum (f := fun a => if S a w then p a else 0) (s := univ)
    (fun a _ => by split_ifs; exacts [(h.pos a).le, le_rfl]) (mem_univ w)
  simp only [S.refl' w, if_true] at this
  exact lt_of_lt_of_le (h.pos w) this
lemma mass_congr (S : Setoid Ω) {a b : Ω} (hab : S a b) : mass p S a = mass p S b :=
  sum_congr rfl (fun c _ => if_congr ⟨fun h => S.trans' h hab, fun h => S.trans' h (S.symm' hab)⟩ rfl rfl)
lemma cls (h : Prob p) (S : Setoid Ω) (P : Ω → Prop) (hP : ∀ a b, P a → P b → S a b) :
    ∑ w, (if P w then p w / mass p S w else 0) ≤ 1 := by
  by_cases hex : ∃ a, P a
  · obtain ⟨a, ha⟩ := hex
    have hm := mass_pos h S a
    calc _ ≤ ∑ w, (if S w a then p w else 0) / mass p S a := by
          refine sum_le_sum (fun w _ => ?_)
          by_cases hw : P w
          · simp [hw, hP w a hw ha, mass_congr (p := p) S (hP w a hw ha)]
          · simp only [hw, if_false]
            refine div_nonneg ?_ hm.le
            split_ifs; exacts [(h.pos w).le, le_rfl]
      _ = 1 := by rw [← sum_div]; exact div_self hm.ne'
  · push Not at hex; simp [hex]

/-- H is the usual entropy of the law of X -/
theorem H_ker {α : Type} [Fintype α] (X : Ω → α) :
    H p (Setoid.ker X) = ∑ x, negMulLog (∑ a, if X a = x then p a else 0) := by
  unfold H
  rw [← sum_fiberwise univ X]
  refine sum_congr rfl (fun x _ => ?_)
  rw [negMulLog, neg_mul, ← mul_neg, sum_mul, sum_filter]
  refine sum_congr rfl (fun w _ => ?_)
  split_ifs with hw
  · subst hw; simp only [mass, Setoid.ker_def]
  · simp

/-- conditional Gibbs inequality: q a w is a sub-probability on a depending on w through C -/
lemma gibbs (h : Prob p) {α : Type} [Fintype α] (X : Ω → α) (C : Setoid Ω) (q : α → Ω → ℝ)
    (q0 : ∀ a w, 0 ≤ q a w) (qp : ∀ w, 0 < q (X w) w) (q1 : ∀ w, ∑ a, q a w ≤ 1)
    (qC : ∀ a w w', C w w' → q a w = q a w') :
    H p (Setoid.ker X ⊓ C) - H p C ≤ ∑ w, p w * (- log (q (X w) w)) := by
  set U := Setoid.ker X ⊓ C with hU
  have key : ∑ w, p w * (q (X w) w * mass p C w / mass p U w) ≤ 1 := by
    calc _ = ∑ w, ∑ b, ∑ a, p b * q a b * (if X w = a ∧ C b w then p w / mass p U w else 0) := by
          refine sum_congr rfl (fun w _ => ?_)
          conv_lhs => rw [mass, mul_sum, sum_div, mul_sum]
          refine sum_congr rfl (fun b _ => ?_)
          rw [sum_eq_single (X w) (fun a _ ha => by simp [ha.symm]) (by simp)]
          by_cases hb : C b w
          · simp only [hb, if_true, true_and, qC _ _ _ hb]; ring
          · simp [hb]
      _ = ∑ b, ∑ a, p b * q a b * ∑ w, (if X w = a ∧ C b w then p w / mass p U w else 0) := by
          rw [sum_comm]
          refine sum_congr rfl (fun b _ => ?_)
          rw [sum_comm]
          exact sum_congr rfl (fun a _ => (mul_sum _ _ _).symm)
      _ ≤ ∑ b, ∑ a, p b * q a b := by
          refine sum_le_sum (fun b _ => sum_le_sum (fun a _ => ?_))
          refine mul_le_of_le_one_right (mul_nonneg (h.pos b).le (q0 a b)) ?_
          have := cls h U (fun w => X w = a ∧ C b w) (fun u v hu hv =>
            ⟨hu.1.trans hv.1.symm, C.trans' (C.symm' hu.2) hv.2⟩)
          convert this
      _ ≤ ∑ b, p b := sum_le_sum (fun b _ => by
          rw [← mul_sum]; exact mul_le_of_le_one_right (h.pos b).le (q1 b))
      _ = 1 := h.one
  have h2 : ∑ w, (p w * (- log (mass p U w)) - p w * (- log (mass p C w)) - p w * (- log (q (X w) w)))
      ≤ ∑ w, (p w * (q (X w) w * mass p C w / mass p U w) - p w) := by
    refine sum_le_sum (fun w _ => ?_)
    have a1 := mass_pos h U w
    have a2 := mass_pos h C w
    have a3 := qp w
    have := log_le_sub_one_of_pos (show 0 < q (X w) w * mass p C w / mass p U w by positivity)
    rw [log_div (by positivity) a1.ne', log_mul a3.ne' a2.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left this (h.pos w).le]
  simp only [sum_sub_distrib, h.one] at h2
  unfold H; linarith

lemma H_anti (h : Prob p) {A B : Setoid Ω} (hAB : A ≤ B) : H p B ≤ H p A := by
  refine sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (mass_pos h A w) ?_)) (h.pos w).le)
  refine sum_le_sum (fun a _ => ?_)
  by_cases ha : A a w
  · simp [ha, hAB ha]
  · simp only [ha, if_false]; split_ifs; exacts [(h.pos a).le, le_rfl]

/-- conditioning reduces entropy -/
theorem submod (h : Prob p) (A : Setoid Ω) {C Z : Setoid Ω} (hC : C ≤ Z) :
    H p (A ⊓ C) - H p C ≤ H p (A ⊓ Z) - H p Z := by
  have hk : Setoid.ker (Quotient.mk A) = A := Setoid.ker_mk_eq A
  have e : ∀ w, (∑ u, if Quotient.mk A u = Quotient.mk A w ∧ Z u w then p u else 0) = mass p (A ⊓ Z) w :=
    fun w => sum_congr rfl (fun u _ => if_congr (and_congr Quotient.eq Iff.rfl) rfl rfl)
  have := gibbs h (Quotient.mk A) C
    (fun a w => (∑ u, if Quotient.mk A u = a ∧ Z u w then p u else 0) / mass p Z w)
    (fun a w => div_nonneg (sum_nonneg (fun u _ => by split_ifs; exacts [(h.pos u).le, le_rfl])) (mass_pos h Z w).le)
    (fun w => by rw [e]; exact div_pos (mass_pos h _ w) (mass_pos h _ w))
    (fun w => by
      rw [← sum_div, sum_comm, div_le_one (mass_pos h Z w)]
      refine sum_le_sum (fun u _ => ?_)
      by_cases hz : Z u w <;> simp [hz])
    (fun a w w' hw => by
      have hz : Z w w' := hC hw
      rw [mass_congr Z hz]
      congr 1
      exact sum_congr rfl (fun u _ => if_congr (and_congr Iff.rfl
        ⟨fun g => Z.trans' g hz, fun g => Z.trans' g (Z.symm' hz)⟩) rfl rfl))
  rw [hk] at this
  refine this.trans (le_of_eq ?_)
  unfold H
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  rw [e, log_div (mass_pos h _ w).ne' (mass_pos h _ w).ne']; ring

theorem card_bound (h : Prob p) {α : Type} [Fintype α] (M : Ω → α) (C : Setoid Ω) :
    H p (Setoid.ker M ⊓ C) - H p C ≤ log (Fintype.card α) := by
  have hc : ∀ w : Ω, (0:ℝ) < Fintype.card α := fun w => by
    haveI : Nonempty α := ⟨M w⟩
    exact_mod_cast Fintype.card_pos
  have := gibbs h M C (fun _ _ => (Fintype.card α : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun w => inv_pos.2 (hc w)) (fun w => by simp [(hc w).ne']) (fun _ _ _ _ => rfl)
  simpa [← sum_mul, h.one] using this

/-- Fano: B' a function of C, wrong with probability <= e -/
theorem fano (h : Prob p) {α : Type} [Fintype α] (B B' : Ω → α) (C : Setoid Ω) (hC : C ≤ Setoid.ker B')
    (e : ℝ) (he : ∑ w, (if B w = B' w then 0 else p w) ≤ e) :
    H p (Setoid.ker B ⊓ C) - H p C ≤ log 2 + e * log (Fintype.card α) := by
  have hc : ∀ w : Ω, (0:ℝ) < Fintype.card α := fun w => by
    haveI : Nonempty α := ⟨B w⟩
    exact_mod_cast Fintype.card_pos
  have := gibbs h B C (fun a w => if a = B' w then 2⁻¹ else (2 * Fintype.card α : ℝ)⁻¹)
    (fun _ _ => by split_ifs <;> positivity)
    (fun w => by have := hc w; split_ifs <;> positivity)
    (fun w => by
      have := hc w
      calc _ ≤ ∑ a : α, ((if a = B' w then 2⁻¹ else 0) + (2 * Fintype.card α : ℝ)⁻¹) :=
            sum_le_sum (fun a _ => by split_ifs <;> simp)
        _ = 1 := by rw [sum_add_distrib]; simp; field_simp; norm_num)
    (fun a w w' hw => by have : B' w = B' w' := hC hw; rw [this])
  refine this.trans ?_
  have hl : 0 ≤ log (Fintype.card α : ℝ) := log_natCast_nonneg _
  calc _ = ∑ w, (p w * log 2 + (if B w = B' w then 0 else p w) * log (Fintype.card α)) := by
        refine sum_congr rfl (fun w _ => ?_)
        split_ifs
        · simp
        · rw [log_inv, log_mul (by norm_num) (hc w).ne']; ring
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, h.one, one_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right he hl) _

/-- A and T independent given Z, where T already determines Z -/
def Indep (p : Ω → ℝ) (A T Z : Setoid Ω) : Prop :=
  ∀ w, mass p (A ⊓ T) w * mass p Z w = mass p (A ⊓ Z) w * mass p T w
lemma Indep.H (h : Prob p) {A T Z : Setoid Ω} (hi : Indep p A T Z) :
    H p (A ⊓ T) + H p Z = H p (A ⊓ Z) + H p T := by
  unfold Undo.H
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  have := congrArg log (hi w)
  rw [log_mul (mass_pos h _ w).ne' (mass_pos h _ w).ne', log_mul (mass_pos h _ w).ne' (mass_pos h _ w).ne'] at this
  linear_combination (- p w) * this

/-- one level: I(M;V|T) >= I(B;V|Z) - H(B|M,T) -/
lemma level (h : Prob p) (M V T Z B : Setoid Ω) (hT : T ≤ Z) (hi : Indep p V T Z) :
    I p B V Z - (H p (B ⊓ (M ⊓ T)) - H p (M ⊓ T)) ≤
      (H p (M ⊓ T) - H p T) - (H p (M ⊓ (V ⊓ T)) - H p (V ⊓ T)) := by
  have h1 := hi.H h
  have h2 := submod h V (C := B ⊓ (M ⊓ T)) (Z := B ⊓ Z) (inf_le_inf_left _ (inf_le_right.trans hT))
  have h3 : H p (M ⊓ (V ⊓ T)) ≤ H p (V ⊓ (B ⊓ (M ⊓ T))) := H_anti h (by
    refine le_inf ?_ (le_inf inf_le_left ?_)
    · exact inf_le_right.trans (inf_le_right.trans inf_le_left)
    · exact inf_le_right.trans (inf_le_right.trans inf_le_right))
  have e : B ⊓ V ⊓ Z = V ⊓ (B ⊓ Z) := by rw [inf_comm B V, inf_assoc]
  unfold I; rw [e]; linarith

/-- The bound of Theorem 11. Levels numbered from the top: T 0 refines Z, T (j+1) = (V j, T j); each V j is
independent of T j given Z, and B' j, a function of (M, T j), guesses B j with error at most e. -/
theorem undo (h : Prob p) {μ : Type} [Fintype μ] (M : Ω → μ) (Z : Setoid Ω) (n : ℕ)
    (V T : ℕ → Setoid Ω) (T0 : T 0 ≤ Z) (Ts : ∀ j, T (j+1) = V j ⊓ T j)
    (ind : ∀ j < n, Indep p (V j) (T j) Z)
    (β : ℕ → Type) [∀ j, Fintype (β j)] (B B' : ∀ j, Ω → β j)
    (comp : ∀ j < n, Setoid.ker M ⊓ T j ≤ Setoid.ker (B' j))
    (e : ℝ) (err : ∀ j < n, ∑ w, (if B j w = B' j w then 0 else p w) ≤ e) :
    ∑ j ∈ range n, (I p (Setoid.ker (B j)) (V j) Z - log 2 - e * log (Fintype.card (β j)))
      ≤ log (Fintype.card μ) := by
  have hT : ∀ j, T j ≤ Z := fun j => by
    induction j with
    | zero => exact T0
    | succ j ih => rw [Ts]; exact inf_le_right.trans ih
  set g : ℕ → ℝ := fun j => H p (Setoid.ker M ⊓ T j) - H p (T j) with hg
  have h1 : ∑ j ∈ range n, (I p (Setoid.ker (B j)) (V j) Z - log 2 - e * log (Fintype.card (β j)))
      ≤ ∑ j ∈ range n, (g j - g (j+1)) := by
    refine sum_le_sum (fun j hj => ?_)
    have hj := mem_range.1 hj
    have a := level h (Setoid.ker M) (V j) (T j) Z (Setoid.ker (B j)) (hT j) (ind j hj)
    have b := fano h (B j) (B' j) _ (comp j hj) e (err j hj)
    simp only [hg, Ts]; linarith
  rw [sum_range_sub'] at h1
  have h2 := card_bound h M (T 0)
  have h3 : H p (T n) ≤ H p (Setoid.ker M ⊓ T n) := H_anti h inf_le_right
  simp only [hg] at h1; linarith

/-- The same with advice: B' j is a function of (M, A j, T j), and each level pays for its advice. -/
theorem undo_advice (h : Prob p) {μ α : Type} [Fintype μ] [Fintype α] (M : Ω → μ) (A : ℕ → Ω → α)
    (Z : Setoid Ω) (n : ℕ) (V T : ℕ → Setoid Ω) (T0 : T 0 ≤ Z) (Ts : ∀ j, T (j+1) = V j ⊓ T j)
    (ind : ∀ j < n, Indep p (V j) (T j) Z)
    (β : ℕ → Type) [∀ j, Fintype (β j)] (B B' : ∀ j, Ω → β j)
    (comp : ∀ j < n, Setoid.ker M ⊓ Setoid.ker (A j) ⊓ T j ≤ Setoid.ker (B' j))
    (e : ℝ) (err : ∀ j < n, ∑ w, (if B j w = B' j w then 0 else p w) ≤ e) :
    ∑ j ∈ range n, (I p (Setoid.ker (B j)) (V j) Z - log 2 - log (Fintype.card α)
      - e * log (Fintype.card (β j))) ≤ log (Fintype.card μ) := by
  have hne : Nonempty Ω := by
    by_contra hh; rw [not_nonempty_iff] at hh; simpa using h.one
  have : Nonempty μ := hne.map M
  have : Nonempty α := hne.map (A 0)
  have := undo h (fun w => (M w, fun j : Fin n => A j w)) Z n V T T0 Ts ind β B B'
    (fun j hj _ _ g => comp j hj ⟨⟨congrArg Prod.fst g.1, congrFun (congrArg Prod.snd g.1) ⟨j, hj⟩⟩, g.2⟩) e err
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow] at this
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this ⊢
  linarith

/-- One level whose body is its uniform input: the hypotheses hold with M the body and e = 0, and the information
is log |Ω|, so the bound is met within log 2. Two levels with the same input would give twice that: independence
is needed. -/
theorem one_level [Nonempty Ω] :
    let u : Ω → ℝ := fun _ => (Fintype.card Ω : ℝ)⁻¹
    Prob u ∧ Indep u ⊥ ⊤ ⊤ ∧ I u (Setoid.ker id) ⊥ ⊤ = log (Fintype.card Ω) := by
  intro u
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have k : Setoid.ker (id : Ω → Ω) = ⊥ := Setoid.ker_eq_bot_iff.2 Function.injective_id
  refine ⟨⟨fun _ => by positivity, by simp [u]⟩, fun w => by simp, ?_⟩
  unfold I
  rw [k, inf_top_eq, inf_idem, inf_top_eq]
  simp [H, mass, u, hc.ne']

/-- Tightness identity: B = F(A, W), A independent of W given Z:
H(A|B,W,Z) = H(A|Z) - H(B|Z) + I(B;W|Z). -/
theorem log_eq (h : Prob p) (A W B Z : Setoid Ω) (hF : A ⊓ (W ⊓ Z) ≤ B) (hi : Indep p A (W ⊓ Z) Z) :
    H p (A ⊓ (B ⊓ W ⊓ Z)) - H p (B ⊓ W ⊓ Z) =
      (H p (A ⊓ Z) - H p Z) - (H p (B ⊓ Z) - H p Z) + I p B W Z := by
  have e : A ⊓ (B ⊓ W ⊓ Z) = A ⊓ (W ⊓ Z) := by
    refine le_antisymm (inf_le_inf_left _ (inf_le_inf_right _ inf_le_right)) (le_inf inf_le_left ?_)
    rw [inf_assoc]; exact le_inf hF inf_le_right
  have := hi.H h
  unfold I; rw [e]; linarith
end
end Undo
#print axioms Undo.H_ker
#print axioms Undo.submod
#print axioms Undo.fano
#print axioms Undo.undo
#print axioms Undo.undo_advice
#print axioms Undo.one_level
#print axioms Undo.log_eq
