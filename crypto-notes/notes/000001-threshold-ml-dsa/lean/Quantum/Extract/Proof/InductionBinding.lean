import Quantum.Extract.Proof.InductionBase
/-! # Binding

A database is bad if two cells have one mark, or if a cell has the mark of an extraction that gave another answer. An
extraction adds no weight to the bad databases, a query adds little, and a miss lies on bad databases alone. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
variable (mark : C → Y → T)

def Bad (E : List (T × Option C)) (D : DB C Y) : Prop :=
  (∃ c y c' y', c ≠ c' ∧ D c = some y ∧ D c' = some y' ∧ mark c y = mark c' y') ∨
    ∃ e ∈ E, ∃ c y, D c = some y ∧ mark c y = e.1 ∧ e.2 ≠ some c
theorem _root_.Quantum.Extract.Rare.apart {mark : C → Y → T} {γ : ℝ} (h : Rare mark γ) : Apart mark γ :=
  ⟨h.1, fun c _ _ _ => h.2 c _⟩
theorem first_some {τ : T} {D : DB C Y} {c y} (h : D c = some y) (e : mark c y = τ) :
    ∃ c' y', first mark τ D = some c' ∧ D c' = some y' ∧ mark c' y' = τ := by
  obtain ⟨c', hc⟩ := Finset.min_of_mem (s := Finset.univ.filter fun c => ∃ y, D c = some y ∧ mark c y = τ) (a := c)
    (by simpa using ⟨y, h, e⟩)
  obtain ⟨y', a, b⟩ := (Finset.mem_filter.1 (Finset.mem_of_min hc)).2
  exact ⟨c', y', hc, a, b⟩
theorem bad_extract {τ : T} {E} {D : DB C Y} (h : Bad mark ((τ, first mark τ D) :: E) D) : Bad mark E D := by
  rcases h with h | ⟨e, he, c, y, a, b, n⟩
  · exact .inl h
  · rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨c', y', f, a', b'⟩ := first_some mark a b
      exact .inl ⟨c, y, c', y', fun e => n (f.trans (congrArg some e.symm)), a, a', b.trans b'.symm⟩
    · exact .inr ⟨e, he, c, y, a, b, n⟩
theorem share_or (P P' : Y → Prop) : share (fun y => P y ∨ P' y) ≤ share P + share P' := by
  have top (E : Y → Prop) : (unif Y).toOuterMeasure {y | E y} ≠ ⊤ := by rw [measure_eq]; exact avg_ne_top _ _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, top _⟩)
    (MeasureTheory.measure_union_le (μ := (unif Y).toOuterMeasure) {y | P y} {y | P' y})
  rwa [ENNReal.toReal_add (top _) (top _)] at this
theorem scarce {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') (E : List (T × Option C)) (n l : ℕ) (hl : E.length ≤ l) :
    Scarce (Bad mark E) n (n * γ' + l * γ) := by
  intro c D hc
  have keep {c' y y'} (h : D c' = some y') : update D c (some y) c' = some y' := by
    rw [update_of_ne (fun e => by rw [e, hc] at h; cases h), h]
  refine ⟨fun h y => ?_, fun nb hn => ?_⟩
  · rcases h with ⟨a, u, b, v, ne, ha, hb, e⟩ | ⟨e, he, a, u, ha, r⟩
    · exact .inl ⟨a, u, b, v, ne, keep ha, keep hb, e⟩
    · exact .inr ⟨e, he, a, u, keep ha, r⟩
  · let old : List C := (Finset.univ.filter fun c => D c ≠ none).toList
    have len : old.length ≤ n := by rw [Finset.length_toList]; exact hn
    have mem {c' y' y} (h : D c' = some y') (e : mark c y = mark c' y') : ∃ c' ∈ old, mark c y = mark c' ((D c').getD default) :=
      ⟨c', by simp [old, h], by simp [h, e]⟩
    refine (share_mono (P' := fun y => (∃ c' ∈ old, mark c y = mark c' ((D c').getD default)) ∨ ∃ e ∈ E, mark c y = e.1)
      fun y h => ?_).trans ((share_or _ _).trans (add_le_add
        ((share_le_sum old _ fun c' hc' => apart.2 c c' _ fun e => by simp [old, ← e, hc] at hc').trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast len) apart.1))
        ((share_le_sum E _ fun e _ => rare.2 c e.1).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) rare.1))))
    have back {c' y'} (ne : c' ≠ c) (h : update D c (some y) c' = some y') : D c' = some y' := by rwa [update_of_ne ne] at h
    have here {y'} (h : update D c (some y) c = some y') : y = y' := by simpa using h
    rcases h with ⟨a, u, b, v, ne, ha, hb, e⟩ | ⟨e, he, a, u, ha, r⟩
    · by_cases ea : a = c
      · subst ea; obtain rfl := here ha; exact .inl (mem (back ne.symm hb) e)
      · by_cases eb : b = c
        · subst eb; obtain rfl := here hb; exact .inl (mem (back ea ha) e.symm)
        · exact (nb (.inl ⟨a, u, b, v, ne, back ea ha, back eb hb, e⟩)).elim
    · by_cases ea : a = c
      · subst ea; obtain rfl := here ha; exact .inr ⟨e, he, r.1⟩
      · exact (nb (.inr ⟨e, he, a, u, back ea ha, r⟩)).elim

/-- Each cell that was read classically holds its answer. -/
def Holds (L : Finset C) (H : List (C × Y)) (φ : (regs S C Y).Basis → ℂ) : Prop :=
  ∀ v ∈ H, v.1 ∈ L ∧ ∀ z, φ z ≠ 0 → db z v.1 = some v.2
theorem holds_onDB {c y} {M : Matrix (DB C Y) (DB C Y) ℂ} (hM : ∀ D D', M D D' ≠ 0 → D' c = some y → D c = some y)
    {φ : (regs S C Y).Basis → ℂ} (h : ∀ z, φ z ≠ 0 → db z c = some y) (z) (hz : (onDB M *ᵥ φ) z ≠ 0) : db z c = some y := by
  rw [onDB_mulVec] at hz
  obtain ⟨D, _, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact hM _ _ (left_ne_zero_of_mul hD) (h _ (right_ne_zero_of_mul hD))
theorem turn_holds {L : Finset C} {c} (hc : c ∈ L) (y : Y) (D D' : DB C Y) (h : turn L D D' ≠ 0) (e : D' c = some y) : D c = some y := by
  have := Finset.prod_ne_zero_iff.1 h c (Finset.mem_univ c)
  rw [if_pos hc] at this
  by_contra n; exact this (if_neg fun e' => n (e'.trans e))
theorem cell_holds {c c' : C} {y : Y} {F : Matrix (Option Y) (Option Y) ℂ} (hF : c' = c → ∀ a, F a (some y) ≠ 0 → a = some y)
    (D D' : DB C Y) (h : cell c F D D' ≠ 0) (e : D' c' = some y) : D c' = some y := by
  rw [cell_apply] at h
  split_ifs at h with u
  · by_cases ec : c' = c
    · subst ec; exact hF rfl _ (e ▸ h)
    · rw [u, update_of_ne ec] at e; exact e
  · exact (h rfl).elim
variable {L : Finset C} {H : List (C × Y)} {φ : (regs S C Y).Basis → ℂ}
theorem Holds.query (h : Holds L H φ) (l) (f : S.X → Code C T Y R S.V) : Holds L H (query L l f *ᵥ φ) := fun v hv => by
  refine ⟨(h v hv).1, ?_⟩
  have e : Extract.query L l f *ᵥ φ = onDB (turn L) *ᵥ (adds l f *ᵥ (onDB (turn L) *ᵥ φ)) := by
    rw [mulVec_mulVec, mulVec_mulVec]; rfl
  rw [e]
  refine holds_onDB (turn_holds (h v hv).1 _) fun z hz => ?_
  rw [adds_mulVec] at hz
  have := holds_onDB (turn_holds (h v hv).1 _) (h v hv).2 (back l f z) hz
  rwa [db_back] at this
theorem Holds.look (h : Holds L H φ) (c) (u : Y ⊕ Y) : Holds (insert c L) ((c, u.elim id id) :: H) (look L c u *ᵥ φ) := by
  rw [look_eq, ← mulVec_mulVec]
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · refine ⟨Finset.mem_insert_self _ _, fun z hz => ?_⟩
    rw [cell_mulVec] at hz
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have := left_ne_zero_of_mul ha
    cases u <;> exact by_contra fun n => this (if_neg fun e => n e.1)
  · refine ⟨Finset.mem_insert_of_mem (h v hv).1, holds_onDB (cell_holds fun _ a ha => ?_)
      (holds_onDB (cell_holds fun e a ha => ?_) (h v hv).2)⟩
    · cases u with
      | inl y => exact by_contra fun n => ha (if_neg fun e => n (e.1.trans e.2.symm))
      | inr y => exact (ha (if_neg fun e => by cases e.2)).elim
    · rw [gate, if_pos (e ▸ (h v hv).1)] at ha
      exact by_contra fun n => ha (one_apply_ne n)
theorem Holds.pj (h : Holds L H φ) (P) : Holds L H (pj P φ) := fun v hv =>
  ⟨(h v hv).1, fun z hz => (h v hv).2 z fun e => hz (by rw [pj_apply, e, ite_self])⟩
theorem Holds.onOwn (h : Holds L H φ) (M) : Holds L H (onOwn M *ᵥ φ) := fun v hv => ⟨(h v hv).1, fun z hz => by
  rw [onOwn_mulVec] at hz
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (h v hv).2 (mk b (db z)) (right_ne_zero_of_mul hb)⟩
theorem Holds.shift (h : Holds L H φ) (l w) : Holds L H (shift (S := regs S C Y) l w φ) := fun v hv =>
  ⟨(h v hv).1, fun z hz => (h v hv).2 (z.1, fun i => if i ∈ l then z.2.1 i - w (z.1 i) else z.2.1 i, z.2.2) hz⟩

theorem binding_run (enter : Enter) (sparse : Sparse) {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') (n l : ℕ) {ok}
    (host : (x : Q) → σ → PMF (R x × σ)) (val) (t : Player S C T Y R α) :
    ∀ {q d h q' d' l' m : ℕ} L E H (φ : (regs S C Y).Basis → ℂ) s, t.Caps (· matches .hash _) ok q d h →
    t.Caps (· matches .extract _) ok q' d' l' → Within m φ → m + q + h ≤ n → E.length + l' ≤ l → Holds L H φ →
    (compress mark (logged t E H) L).form host val (ind fun r => Missed mark r.1.2.1 r.1.2.2) φ s ≤
      .ofReal ((√(mass (pj (Bad mark E) φ)) + (q + h) * (2 * √(2 * (n * γ' + l * γ))) * √(mass φ)) ^ 2) := by
  set κ := 2 * √(2 * (n * γ' + l * γ))
  have hκ : 0 ≤ κ := by positivity
  have join {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {r X Y' Z : ℝ} (hr : 0 ≤ r)
      (a : √(∑ i, x i) ≤ X) (b : ∑ i, y i = Y') (c : X + r * √Y' ≤ Z) :
      ∑ i, ENNReal.ofReal ((√(x i) + r * √(y i)) ^ 2) ≤ .ofReal (Z ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal ((sum_sq_le x y hx hy hr a b).trans (pow_le_pow_left₀
      (add_nonneg ((Real.sqrt_nonneg _).trans a) (by positivity)) c 2))
  induction t with
  | ret a =>
    intro q d h q' d' l' m L E H φ s _ _ _ _ _ holds
    simp only [logged, compress, Tree.form, ind]
    split_ifs with miss
    · obtain ⟨e, he, v, hv, a1, a2⟩ := miss
      have : pj (Bad mark E) φ = φ := funext fun z => by
        rw [pj_apply]
        by_cases hz : φ z = 0
        · rw [hz, ite_self]
        · exact if_pos (.inr ⟨e, he, v.1, v.2, (holds v hv).2 z hz, a1, a2⟩)
      rw [this, one_mul]
      refine ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (mass_nonneg φ)).symm.le.trans ?_)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
    · simp
  | draw p k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    simp only [logged, compress, Tree.form]
    exact (wsum_le fun x hx => ih x L E H φ s (c1 x hx) (c2 x hx) w a b holds).trans (psum_const p _).le
  | ask x k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    cases x with
    | other x =>
      simp only [logged, compress, Tree.form]
      exact (wsum_le fun r _ => ih r.1 L E H φ r.2 (c1.2 r.1) (c2.2 r.1) w a b holds).trans (psum_const (host x s) _).le
    | hash c =>
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c1.1)
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ E _ _ s (c1.2 _) (c2.2 _)
        (((sparse C T Q Y R S φ m L).2 w).2.1 c v) (by simp; omega) b (holds.look c v)).trans ?_
      refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by positivity)
        ((enter C T Q Y R S _ n m _ L φ (scarce mark rare apart E n l (by omega)) w).2 c (by omega)) (sum_mass_look L c φ) (le_of_eq ?_)
      simp only [pj, κ]; push_cast; simp; ring
    | extract τ =>
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l' from c2.1)
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ _ H _ s (c1.2 _) (c2.2 _)
        (((sparse C T Q Y R S φ m L).2 w).2.2.1 _) a (by simp; omega) (holds.pj _)).trans ?_
      refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by positivity) (Real.sqrt_le_sqrt ?_)
        (sum_mass_pj (first mark τ) φ) le_rfl
      rw [← sum_mass_pj (first mark τ) (pj (Bad mark E) φ)]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
      change ‖pj _ (pj _ φ) z‖ ^ 2 ≤ _
      simp only [pj_apply]
      by_cases e : first mark τ (db z) = v
      · subst e
        by_cases bad : Bad mark ((τ, first mark τ (db z)) :: E) (db z)
        · simp [bad, bad_extract mark bad]
        · simp [bad]
      · simp [e]
  | act m' op k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    simp only [logged, compress, Tree.form]
    refine (Finset.sum_le_sum fun i _ => ih i L E H _ s (c1.2 i) (c2.2 i)
      (((sparse C T Q Y R S φ m L).2 w).2.2.2.1 _) a b (holds.onOwn _)).trans ?_
    refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by positivity) (le_of_eq ?_) (sum_mass_onOwn c1.1 φ) le_rfl
    simp only [pj_onOwn, sum_mass_onOwn c1.1]
  | layer l₀ f k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.1
    rw [logged, form_layer]
    have w1 := ((sparse C T Q Y R S φ m L).2 w).1 l₀ f
    refine (ih L E H _ s c1.2.2.2 c2.2.2.2 (((sparse C T Q Y R S _ _ L).2 w1).2.2.2.2 _ _) (by simp; omega) b
      ((holds.query l₀ f).shift _ _)).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    have e := (enter C T Q Y R S _ n m _ L φ (scarce mark rare apart E n l (by omega)) w).1 l₀ f (by omega)
    rw [pj_shift, mass_shift, mass_shift, mass_query]
    refine (add_le_add_left e _).trans (le_of_eq ?_)
    simp only [pj, κ]; push_cast; simp; ring
theorem bindingStep : BindingStep := by
  intro enter stays sparse C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l γ γ' host s one fits rare apart still
  rw [simulated_form stays mark still (caps_logged fits.1 [] []) one]
  have := binding_run mark enter sparse rare apart (q + h) l host (value host) t ∅ [] [] (empty ψ) s fits.1 fits.2
    ((sparse C T Q Y R S 0 0 ∅).1 ψ) (by omega) (by simp) fun _ hv => nomatch hv
  have zero : pj (Bad mark []) (empty ψ : (regs S C Y).Basis → ℂ) = 0 := funext fun z => by
    rw [pj_apply, empty]
    split_ifs with a b
    · rw [b] at a; rcases a with ⟨_, _, _, _, _, a, _⟩ | ⟨_, a, _⟩ <;> cases a
    all_goals rfl
  rw [zero, mass_eq_zero.2 rfl, mass_empty, one] at this
  refine (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this).trans (le_of_eq ?_)
  have := rare.1
  have := apart.1
  simp only [Real.sqrt_zero, Real.sqrt_one, zero_add, mul_one, mul_pow]
  rw [Real.sq_sqrt (by positivity)]; push_cast; ring
end Quantum.Extract.Induct
