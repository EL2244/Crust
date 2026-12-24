import Extraction.FiniteLawsTime
import Extraction.CostBounds
/-! The reader on one line: m trials, the vote cast at two places, if there is exactly one. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
namespace FiniteLaws
open _root_.FiniteLaws.Comp
variable {Ω β γ K V : Type} [Finite Ω] [Finite β] [Finite γ]
/-- m independent runs of c, newest first, then k -/
noncomputable def rep (c : Comp Ω) : ℕ → (List Ω → Comp β) → Comp β
  | 0, k => k []
  | m + 1, k => rep c m fun l => c.bind fun ω => k (ω :: l)
noncomputable def Em (c : Comp Ω) : ℕ → (List Ω → ℝ) → ℝ
  | 0, F => F []
  | m + 1, F => Em c m fun l => c.E fun ω => F (ω :: l)
variable (c : Comp Ω)
lemma rep_E (m) : ∀ (k : List Ω → Comp β) f, (rep c m k).E f = Em c m fun l => (k l).E f := by
  induction m with
  | zero => intros; rfl
  | succ m ih => intro k f; simp [rep, Em, ih]
lemma Em_add (m) : ∀ F G : List Ω → ℝ, (Em c m fun l => F l + G l) = Em c m F + Em c m G := by
  induction m with
  | zero => intros; rfl
  | succ m ih => intro F G; simp only [Em, E_add, ih]
lemma Em_mul (m) (a : ℝ) : ∀ F : List Ω → ℝ, (Em c m fun l => a * F l) = a * Em c m F := by
  induction m with
  | zero => intros; rfl
  | succ m ih => intro F; simp only [Em, E_mul, ih]
lemma Em_const (m) (a : ℝ) : (Em c m fun _ => a) = a := by induction m <;> simp_all [Em]
lemma rep_cost (m) : ∀ k : List Ω → Comp β, (rep c m k).cost = m * c.cost + Em c m fun l => (k l).cost := by
  induction m with
  | zero => intros; simp [rep, Em]
  | succ m ih => intro k; simp only [rep, Em, ih, cost_bind, Em_add, Em_const]; push_cast; ring
lemma Em_mono (m) : ∀ {F G : List Ω → ℝ}, (∀ l, l.length = m → (∀ ω ∈ l, c.w ω ≠ 0) → F l ≤ G l) →
    Em c m F ≤ Em c m G := by
  induction m with
  | zero => exact fun h => h [] rfl (by simp)
  | succ m ih => exact fun h => ih fun l a b => c.E_mono' fun ω hω => h _ (by simp [a]) (by simpa [hω] using b)
lemma Em_congr (m) {F G : List Ω → ℝ} (h : ∀ l, l.length = m → F l = G l) : Em c m F = Em c m G :=
  le_antisymm (Em_mono c m fun l a _ => (h l a).le) (Em_mono c m fun l a _ => (h l a).ge)
lemma Em_comm (d : Comp γ) (m) : ∀ F : γ → List Ω → ℝ,
    (d.E fun a => Em c m (F a)) = Em c m fun l => d.E fun a => F a l := by
  induction m with
  | zero => intros; rfl
  | succ m ih => intro F; simp only [Em, ih, d.E_comm c]
lemma E_ite (P : Ω → Prop) (a b : ℝ) : (c.E fun ω => if P ω then a else b) = c.Pr P * a + (1 - c.Pr P) * b := by
  rw [Pr, ← c.E_const 1, ← E_sub, ← E_mul', ← E_mul', ← E_add]
  exact c.E_congr fun ω => by by_cases h : P ω <;> simp [h]

section Det
variable (T : Ω → Prop) (ξ : Ω → K) (rt : Ω → Ω → Finset K)
/-- v is cast at two distinct places other than the main run's x0; the line's value is the only such vote, if any -/
def Twice (x0 : K) (vt : Ω → V) (l : List Ω) (v : V) : Prop :=
  ∃ ω ∈ l, ∃ ω' ∈ l, ξ ω ≠ x0 ∧ ξ ω' ≠ x0 ∧ ξ ω' ≠ ξ ω ∧ vt ω = v ∧ vt ω' = v
noncomputable def lval (x0 : K) (vt : Ω → V) (l : List Ω) : Option V :=
  if h : ∃! v, Twice ξ x0 vt l v then some h.choose else none
noncomputable def nT : List Ω → ℕ | [] => 0 | ω :: l => if T ω then nT l + 1 else nT l
noncomputable def Rf (ω : Ω) : List Ω → Finset K | [] => ∅ | ω' :: l => if T ω' then Rf ω l else rt ω ω' ∪ Rf ω l
noncomputable def Za : List Ω → Finset K | [] => ∅ | ω :: l => Za l ∪ Rf T rt ω l
noncomputable def Zt : List Ω → Finset K
  | [] => ∅ | ω :: l => if nT T l ≤ 1 ∧ T ω then insert (ξ ω) (Zt l) else Zt l
def co : List Ω → Prop | [] => False | ω :: l => co l ∨ (nT T l = 1 ∧ T ω ∧ ξ ω ∈ Zt T ξ l)
variable {T ξ rt} {δ : ℝ}
lemma Rf_card (hδ : ∀ a b, (#(rt a b) : ℝ) ≤ δ) (ω l) : (#(Rf T rt ω l) : ℝ) ≤ δ * (l.length - nT T l) := by
  induction l with
  | nil => simp [Rf, nT]
  | cons a l ih =>
    simp only [Rf, nT, List.length_cons]; split_ifs
    · push_cast; linarith
    · have : (#(rt ω a ∪ Rf T rt ω l) : ℝ) ≤ #(rt ω a) + #(Rf T rt ω l) := by exact_mod_cast card_union_le _ _
      push_cast; linarith [hδ ω a]
lemma Rf_mem {ω ω' l x} (h : ω' ∈ l) (f : ¬ T ω') (hx : x ∈ rt ω ω') : x ∈ Rf T rt ω l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [Rf, f, hx]
    · simp only [Rf]; split_ifs <;> simp [ih h]
lemma Zt_card (l) : #(Zt T ξ l) ≤ min (nT T l) 2 := by
  induction l with
  | nil => simp [Zt]
  | cons a l ih =>
    have := card_insert_le (ξ a) (Zt T ξ l)
    simp only [Zt, nT]; split_ifs <;> first | omega | tauto
lemma nT_zero {l} : nT T l = 0 ↔ ∀ ω ∈ l, ¬ T ω := by
  induction l with
  | nil => simp [nT]
  | cons a l ih => simp only [nT]; split_ifs with h <;> simp [h, ih]
lemma Zt_mem {l ω} (h : nT T l ≤ 1) (hω : ω ∈ l) (t : T ω) : ξ ω ∈ Zt T ξ l := by
  induction l with
  | nil => simp at hω
  | cons a l ih =>
    have h' : nT T l ≤ 1 := by simp only [nT] at h; split_ifs at h <;> omega
    rcases List.mem_cons.1 hω with rfl | hω
    · simp [Zt, h', t]
    · simp only [Zt]; split_ifs <;> simp [ih h' hω]
lemma Za_card (δ0 : 0 ≤ δ) (hδ : ∀ a b, (#(rt a b) : ℝ) ≤ δ) (l) :
    (#(Za T rt l) : ℝ) ≤ δ * (l.length * (l.length - 1) / 2) := by
  induction l with
  | nil => simp [Za]
  | cons a l ih =>
    have h1 : (#(Za T rt (a :: l)) : ℝ) ≤ #(Za T rt l) + #(Rf T rt a l) := by exact_mod_cast card_union_le _ _
    have h2 := Rf_card (T := T) hδ a l
    simp only [List.length_cons]; push_cast
    nlinarith [mul_nonneg δ0 (Nat.cast_nonneg (nT T l))]
lemma Za_mem {ω ω' l x} (h : ω ∈ l) (h' : ω' ∈ l) (n : ω' ≠ ω) (f : ¬ T ω) (f' : ¬ T ω') (hx : x ∈ rt ω ω')
    (hx' : x ∈ rt ω' ω) : x ∈ Za T rt l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with e | k <;> rcases List.mem_cons.1 h' with e' | k'
    exacts [absurd (e'.trans e.symm) n, mem_union_right _ (Rf_mem k' f' (e ▸ hx)), mem_union_right _ (Rf_mem k f (e' ▸ hx')),
      mem_union_left _ (ih k k')]
lemma two_true {x0 : K} {l} (n : ¬ nT T l ≤ 1) (z : x0 ∉ Zt T ξ l) (k : ¬ co T ξ l) :
    ∃ ω ∈ l, ∃ ω' ∈ l, ξ ω ≠ x0 ∧ ξ ω' ≠ x0 ∧ ξ ω' ≠ ξ ω ∧ T ω ∧ T ω' := by
  induction l with
  | nil => simp [nT] at n
  | cons a l ih =>
    by_cases e : nT T l ≤ 1
    · have t : T a := by by_contra t; simp [nT, t, e] at n
      have e1 : nT T l = 1 := by simp [nT, t] at n; omega
      obtain ⟨ω, h, t'⟩ : ∃ ω ∈ l, T ω := by
        by_contra c; push Not at c; have := nT_zero.2 c; omega
      have m := Zt_mem (ξ := ξ) e h t'
      simp only [Zt, e, t, and_self, if_true, mem_insert, not_or] at z
      exact ⟨a, List.mem_cons_self, ω, List.mem_cons_of_mem _ h, fun c => z.1 c.symm, fun c => z.2 (c ▸ m),
        fun c => k (Or.inr ⟨e1, t, c ▸ m⟩), t, t'⟩
    · obtain ⟨ω, h, ω', h', r⟩ := ih e (by simpa [Zt, e] using z) fun c => k (Or.inl c)
      exact ⟨ω, List.mem_cons_of_mem _ h, ω', List.mem_cons_of_mem _ h', r⟩
/-- count ≤ [a wrong vote is cast twice] + [the right one is not] -/
lemma lval_cost (x0 : K) (vt : Ω → V) (vs : V) (l) : (LinearAlgebraFacts.cost (lval ξ x0 vt l) vs : ℝ) ≤
    ind (∃ v, v ≠ vs ∧ Twice ξ x0 vt l v) + ind (¬ Twice ξ x0 vt l vs) := by
  have a := ind0 (∃ v, v ≠ vs ∧ Twice ξ x0 vt l v); have b := ind0 (¬ Twice ξ x0 vt l vs)
  unfold lval; split_ifs with h
  · by_cases e : h.choose = vs
    · simp only [LinearAlgebraFacts.cost, e]; simpa using add_nonneg a b
    · rw [ind_pos ⟨_, e, h.choose_spec.1⟩, ind_pos fun t => e (h.choose_spec.2 _ t).symm]; simp [LinearAlgebraFacts.cost, e]; norm_num
  · by_cases t : Twice ξ x0 vt l vs
    · rw [ind_pos (by by_contra c; exact h ⟨vs, t, fun v tv => by_contra fun ne => c ⟨v, ne, tv⟩⟩)]; simpa [LinearAlgebraFacts.cost] using b
    · rw [ind_pos t]; simpa [LinearAlgebraFacts.cost] using a
end Det

section Prob
variable {T : Ω → Prop} {ξ : Ω → K}
lemma A0_eq (m) : (Em c m fun l => ind (nT T l = 0)) = (1 - c.Pr T) ^ m := by
  induction m with
  | zero => simp [Em, nT]
  | succ m ih =>
    rw [Em, pow_succ', ← ih, ← Em_mul]
    refine Em_congr c m fun l _ => ?_
    rw [c.E_congr (g := fun ω => if T ω then 0 else ind (nT T l = 0)) fun ω => by
      simp only [nT]; split_ifs <;> simp, E_ite]; ring
lemma A1_eq (m) : (Em c m fun l => ind (nT T l = 1)) = m * c.Pr T * (1 - c.Pr T) ^ (m - 1) := by
  induction m with
  | zero => simp [Em, nT]
  | succ m ih =>
    rw [Em, Em_congr c m (G := fun l => c.Pr T * ind (nT T l = 0) + (1 - c.Pr T) * ind (nT T l = 1)) fun l _ => by
      rw [← E_ite]; exact c.E_congr fun ω => by simp only [nT]; split_ifs <;> simp,
      Em_add, Em_mul, Em_mul, ih, A0_eq]
    cases m <;> simp [pow_succ] <;> ring
lemma co_le {τ κ : ℝ} (τ0 : 0 ≤ τ) (κ0 : 0 ≤ κ) (h : ∀ x, τ * (c.Pr fun ω => T ω ∧ ξ ω = x) ≤ κ * c.Pr T) (m) :
    (Em c m fun l => τ * ind (co T ξ l) + -κ * ind ¬ nT T l ≤ 1) ≤ 0 := by
  induction m with
  | zero => simp [Em, co, nT]
  | succ m ih =>
    refine le_trans (Em_mono c m fun l _ _ => ?_) ih
    by_cases e : nT T l = 1
    · obtain ⟨ω0⟩ := c.nonempty
      obtain ⟨x, hx⟩ : ∃ x, ∀ y ∈ Zt T ξ l, y = x := by
        have := Zt_card (T := T) (ξ := ξ) l
        rcases (Zt T ξ l).eq_empty_or_nonempty with z | ⟨x, z⟩
        · exact ⟨ξ ω0, by simp [z]⟩
        · exact ⟨x, fun y hy => card_le_one.1 (by omega) y hy x z⟩
      refine (c.E_mono (g := fun ω => τ * ind (co T ξ l) + (τ * ind (T ω ∧ ξ ω = x) + -κ * ind (T ω)))
        fun ω => ?_).trans ?_
      · by_cases t : T ω <;> by_cases k : co T ξ l <;> by_cases z : ξ ω ∈ Zt T ξ l <;>
          simp [co, nT, t, k, z, e, mul_nonneg τ0 (ind0 _)]
        simp [hx _ z]
      · have := h x
        simp only [E_add, E_const, E_mul, e, le_refl, not_true, ind_false]; unfold Pr at this; linarith
    · refine c.E_le fun ω => add_le_add (le_of_eq (by simp [co, e])) ?_
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (ind_mono (by simp only [nT]; split_ifs <;> omega)) κ0
end Prob
end FiniteLaws
