import Quantum.Extract.Proof.PointsRun
/-! # Marked, Avoids and BindingAfter -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Textbook Reset Induct
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]

/-! ## Leaving a small set of values -/
/-- At each cell, either the set does not read the cell, or few values lie outside it. -/
def Wide (B : DB C Y → Prop) (μ : ℝ) : Prop := ∀ c (D : DB C Y), D c = none →
  (∀ u, B (update D c u) ↔ B D) ∨ (B D ∧ share (fun y => ¬ B (update D c (some y))) ≤ μ)
variable {B : DB C Y → Prop} {μ : ℝ} (L : Finset C)
/-- The rest of the database makes the set blind to the cell c. -/
def Free (B : DB C Y → Prop) (c : C) (D : DB C Y) : Prop := ∀ u, B (update D c u) ↔ B (update D c none)
theorem free_update (c : C) (D : DB C Y) (u) : Free B c (update D c u) ↔ Free B c D := by simp [Free]
theorem Wide.small (h : Wide B μ) (hμ : 0 ≤ μ) (c : C) : Small c (fun D => ¬ B D ∧ ¬ Free B c D) μ := fun D hD => by
  have e : update D c none = D := by rw [← hD, update_eq_self]
  rcases h c D hD with k | k
  · have f : Free B c D := fun u => by rw [e]; exact k u
    exact ⟨fun x => x.2 f, (share_false fun y x => x.2 ((free_update c D _).2 f)).trans_le hμ⟩
  · exact ⟨fun x => x.1 k.1, (Extract.share_mono fun y x => x.1).trans k.2⟩
/-- On the databases whose rest is free, a matrix on the cell moves nothing into the set. -/
theorem free_out {c : C} {φ : (regs S C Y).Basis → ℂ} (h : ∀ z, φ z ≠ 0 → ¬ B (db z) ∧ Free B c (db z)) :
    Rest c (fun E => ¬ B E ∧ Free B c E) φ := fun z hz =>
  ⟨fun b => (h z hz).1 (by have := ((h z hz).2 (db z c)).2 b; rwa [update_eq_self] at this), (free_update c _ _).2 (h z hz).2⟩
theorem Rest.none_in {c : C} {φ : (regs S C Y).Basis → ℂ} (h : Rest c (fun E => ¬ B E ∧ Free B c E) φ) : pj B φ = 0 :=
  part_zero fun z k => by_contra fun hz => (h z hz).1 (by
    have := ((free_update c _ _).1 (h z hz).2 (db z c)).1; rw [update_eq_self] at this; exact this k)
theorem split_out {c : C} {φ : (regs S C Y).Basis → ℂ} (out : ∀ z, B (db z) → φ z = 0) :
    (∀ z, pj (Free B c) φ z ≠ 0 → ¬ B (db z) ∧ Free B c (db z)) ∧
      ∀ z, ¬ (¬ B (db z) ∧ ¬ Free B c (db z)) → pj (¬ Free B c ·) φ z = 0 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> rw [pj_apply] at *
  · split_ifs at hz with k
    · exact ⟨fun b => hz (out z b), k⟩
    · exact (hz rfl).elim
  · split_ifs with k
    · rfl
    · exact out z (by_contra fun b => hz ⟨b, k⟩)
theorem pj_add (P : DB C Y → Prop) (φ ψ : (regs S C Y).Basis → ℂ) : pj P (φ + ψ) = pj P φ + pj P ψ := mulVec_add _ _ _
theorem leave_out (h : Wide B μ) (hμ : 0 ≤ μ) {φ : (regs S C Y).Basis → ℂ} (out : ∀ z, B (db z) → φ z = 0) (i : Fin S.K)
    (f : S.X → Code C T Y R S.V) : mass (pj B (query L {i} f *ᵥ φ)) ≤ 8 * μ * mass φ := by
  rw [mass_at, mass_at φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have out' : ∀ z, B (db z) → at_ x φ z = 0 := fun z k => by simp [at_, out z k]
  rw [pj, at_onDB, at_query]
  rcases slot_cases L f x i with k | ⟨c, g, k⟩ <;> rw [k]
  · rw [part_zero out', mass_zero]; exact mul_nonneg (by linarith) (mass_nonneg _)
  · obtain ⟨s1, s2⟩ := split_out (c := c) out'
    set χ := pj (¬ Free B c ·) (at_ x φ)
    have sm := h.small hμ c
    have s3 : ∀ z, ¬ (¬ B (db z) ∧ ¬ Free B c (db z)) → (adds {i} (fun _ => g) *ᵥ χ) z = 0 := fun z hz => by
      rw [adds_mulVec]; exact s2 _ (by rwa [db_back])
    have e : onDB (part B) *ᵥ (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ (G S Y L c *ᵥ at_ x φ))) =
        pj B (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ (G S Y L c *ᵥ χ - χ))) +
          pj B (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ χ) - adds {i} (fun _ => g) *ᵥ χ) := by
      have z1 := ((((free_out s1).cell (gate L c)).adds {i} fun _ => g).cell (gate L c)).none_in
      have z2 : pj B (adds {i} (fun _ => g) *ᵥ χ) = 0 := part_zero fun z k => s3 z fun x => x.1 k
      conv_lhs => rw [part_split (Free B c) (at_ x φ)]
      simp only [mulVec_add, mulVec_sub, pj_sub, z2]
      exact (congrArg (· + _) z1).trans (by simp [pj, χ])
    have a1 := root_le (by linarith) (right_le L χ sm s2)
    have a2 := root_le (by linarith) (right_le L _ sm s3)
    have a3 : mass χ ≤ mass (at_ x φ) := mass_part_le _ _
    have a4 := sqrt_mass_add_le (S := regs S C Y) (pj B (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ (G S Y L c *ᵥ χ - χ))))
      (pj B (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ χ) - adds {i} (fun _ => g) *ᵥ χ))
    have a5 := Real.sqrt_le_sqrt ((mass_part_le (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ (G S Y L c *ᵥ χ - χ))) B).trans_eq
      ((mass_G L _).trans (mass_adds _ _ _)))
    have a6 := Real.sqrt_le_sqrt (mass_part_le (G S Y L c *ᵥ (adds {i} (fun _ => g) *ᵥ χ) - adds {i} (fun _ => g) *ᵥ χ) B)
    rw [mass_adds] at a2
    rw [e]
    have b : √(mass (_ + _)) ≤ 2 * √(2 * μ) * √(mass χ) := a4.trans (by unfold pj; linarith)
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
    rw [Real.sq_sqrt (mass_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (mass_nonneg _), Real.sq_sqrt (by linarith)] at this
    nlinarith
theorem leave_query (h : Wide B μ) (hμ : 0 ≤ μ) (φ : (regs S C Y).Basis → ℂ) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) :
    √(mass (pj B (query L l f *ᵥ φ))) ≤ √(mass (pj B φ)) + l.card * (2 * √(2 * μ)) * √(mass φ) := by
  have slot (φ : (regs S C Y).Basis → ℂ) (i) :
      √(mass (pj B (query L {i} f *ᵥ φ))) ≤ √(mass (pj B φ)) + 2 * √(2 * μ) * √(mass φ) := by
    have a := root_le (by linarith) (leave_out L h hμ (not_out B φ) i f)
    have b := Real.sqrt_le_sqrt (mass_part_le φ (¬ B ·))
    have d := Real.sqrt_le_sqrt ((mass_part_le (query L {i} f *ᵥ (onDB (part B) *ᵥ φ)) B).trans (mass_query _ _ _ L).le)
    rw [root_eight] at a
    conv_lhs => rw [part_split B φ, mulVec_add, pj_add]
    exact (sqrt_mass_add_le (S := regs S C Y) _ _).trans (add_le_add d (a.trans (mul_le_mul_of_nonneg_left b (by positivity))))
  induction l using Finset.induction_on with
  | empty => rw [query_empty]; simp
  | insert i l hi ih =>
    have a := slot (query L l f *ᵥ φ) i
    rw [mass_query] at a
    rw [Finset.card_insert_of_notMem hi, query_insert L l f φ hi]
    push_cast; linarith
theorem leave_look (h : Wide B μ) (hμ : 0 ≤ μ) (φ : (regs S C Y).Basis → ℂ) (c : C) :
    √(∑ v, mass (pj B (look L c v *ᵥ φ))) ≤ √(mass (pj B φ)) + √(2 * μ) * √(mass φ) := by
  set ψ := onDB (part (¬ B ·)) *ᵥ φ
  obtain ⟨s1, s2⟩ := split_out (c := c) (not_out B φ)
  set χ := pj (¬ Free B c ·) ψ
  have a : ∑ v, mass (pj B (look L c v *ᵥ ψ)) ≤ 2 * μ * mass φ := by
    have e (v) : pj B (look L c v *ᵥ ψ) = pj B (J S c v *ᵥ (G S Y L c *ᵥ χ - χ)) := by
      have z1 := (((free_out s1).cell (gate L c)).cell (settled v)).none_in
      have z2 : pj B (J S c v *ᵥ χ) = 0 := part_zero fun z k => by
        cases v with
        | inl y => rw [J_inl, s2 z fun x => x.1 k, ite_self]
        | inr y => rw [J_inr, s2 _ (((h.small hμ c) _ (by simp)).1), zero_div, ite_self]
      rw [look_eq, ← mulVec_mulVec]
      conv_lhs => rw [part_split (Free B c) ψ]
      simp only [mulVec_add, mulVec_sub, pj_sub, pj_add, z2]
      exact (congrArg (· + _) z1).trans (by simp [pj, χ])
    simp only [e]
    refine (Finset.sum_le_sum fun v _ => mass_part_le _ B).trans ((mass_J _).trans_le ((right_le L χ (h.small hμ c) s2).trans ?_))
    exact mul_le_mul_of_nonneg_left ((mass_part_le _ _).trans (mass_part_le _ _)) (by linarith)
  have d : ∑ v, mass (pj B (look L c v *ᵥ (onDB (part B) *ᵥ φ))) ≤ mass (pj B φ) :=
    (Finset.sum_le_sum fun v _ => mass_part_le _ B).trans (sum_mass_look L c _).le
  conv_lhs => rw [part_split B φ]; simp only [mulVec_add, pj_add]
  exact (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _).trans (add_le_add (Real.sqrt_le_sqrt d) (root_le (by linarith) a))

/-! ## The three claims -/
theorem first_spec {mark : C → Y → T} {τ : T} {D : DB C Y} {c} (h : first mark τ D = some c) : ∃ y, D c = some y ∧ mark c y = τ :=
  (Finset.mem_filter.1 (Finset.mem_of_min h)).2
theorem marked : Marked := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l q₁ h₁ host s one fits aft still γ rare
  let B (E : List (T × Option C)) (D : DB C Y) : Prop := ∃ e ∈ E, ∃ c, e.2 = some c ∧ ¬ ∃ y, D c = some y ∧ mark c y = e.1
  have wide (E) : Wide (B E) γ := fun c D hD => by
    by_cases k : ∃ e ∈ E, e.2 = some c
    · obtain ⟨e, he, hc⟩ := k
      refine .inr ⟨⟨e, he, c, hc, by simp [hD]⟩, (Extract.share_mono fun y hy => ?_).trans (rare.2 c e.1)⟩
      by_contra n
      exact hy ⟨e, he, c, hc, by simpa using n⟩
    · refine .inl fun u => exists_congr fun e => and_congr_right fun he => exists_congr fun c' => and_congr_right fun hc => ?_
      rw [update_of_ne fun x : c' = c => k ⟨e, he, x ▸ hc⟩]
  have none (φ : (regs S C Y).Basis → ℂ) : pj (B []) φ = 0 := part_zero fun z k => by simp [B] at k
  have w : Route S R mark B (fun E H => ∃ e ∈ E, ∃ v ∈ H, e.2 = some v.1 ∧ mark v.1 v.2 ≠ e.1) (q + h) l (fun _ => 0) (fun _ _ => 0) 0
      (2 * √(2 * γ)) (√(2 * γ)) :=
    ⟨⟨fun _ _ => le_rfl, le_rfl, by positivity, by positivity⟩, by simp, by simp [B],
      fun E H D ⟨e, he, v, hv, a, b⟩ hd => ⟨e, he, v.1, a, by simpa [hd v hv] using b⟩,
      fun τ E D ⟨e, he, c, a, b⟩ => (List.mem_cons.1 he).elim (fun x => (b (by subst x; exact first_spec a)).elim) fun x => ⟨e, x, c, a, b⟩,
      fun E L l₀ f φ m _ _ _ => by
        split_ifs with x
        · subst x; simp [none, mass_zero]
        · simpa using leave_query L (wide E) rare.1 φ l₀ f,
      fun E L c φ m _ _ _ => by
        split_ifs with x
        · subst x; simp [none, mass_zero]
        · simpa using leave_look L (wide E) rare.1 φ c⟩
  refine (route_le w s one fits aft still).trans (le_of_eq ?_)
  have := Real.sq_sqrt (show 0 ≤ 2 * γ by linarith [rare.1])
  calc _ = (2 * q₁ + h₁) ^ 2 * √(2 * γ) ^ 2 := by ring
    _ = _ := by rw [this]; ring
theorem bindingAfter : BindingAfter := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l q₁ h₁ host s one fits aft still γ γ' rare apart
  have h1 := rare.1; have h2 := apart.1
  set x := √(((q + h : ℕ) : ℝ) * γ'); set y := √((l : ℝ) * γ)
  have gain (E : List (T × Option C)) (hl : E.length ≤ l) : ∃ μ, 0 ≤ μ ∧ Scarce (Bad mark E) (q + h) μ ∧
      2 * √(2 * μ) ≤ 2 * √2 * x + if E = [] then 0 else 2 * √2 * y := by
    split_ifs with e
    · refine ⟨_, by positivity, scarce mark rare apart E (q + h) 0 (by simp [e]), le_of_eq ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero, add_zero, Real.sqrt_mul zero_le_two, mul_assoc]
    · refine ⟨_, by positivity, scarce mark rare apart E (q + h) l hl, ?_⟩
      have : √(((q + h : ℕ) : ℝ) * γ' + l * γ) ≤ x + y := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have : 0 ≤ 2 * x * y := by positivity
        linarith
      rw [Real.sqrt_mul zero_le_two]
      nlinarith [Real.sqrt_nonneg 2]
  have w : Route S R mark (Bad mark) (Missed mark) (q + h) l (· * (2 * √2 * x)) (fun q _ => q * (2 * √2 * x))
      (2 * √2 * x) (2 * √2 * y) (2 * √2 * y) :=
    ⟨⟨fun _ _ => by positivity, by positivity, by positivity, by positivity⟩, fun _ _ _ => le_of_eq (by push_cast; ring), by simp [Bad],
      fun E H D ⟨e, he, v, hv, a, b⟩ hd => .inr ⟨e, he, v.1, v.2, hd v hv, a, b⟩, fun τ E D => bad_extract mark,
      fun E L l₀ f φ m hl u hm => by
        obtain ⟨μ, p, sc, le⟩ := gain E hl
        rw [← mul_add]; exact (enter_query L sc p u l₀ f hm).trans (add_le_add_right (by gcongr) _),
      fun E L c φ m hl u hm => by
        obtain ⟨μ, p, sc, le⟩ := gain E hl
        exact (enter_look L sc p u c (by omega)).trans (add_le_add_right (by gcongr) _)⟩
  refine (route_le w s one fits aft still).trans (le_of_eq ?_)
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc _ = 4 * √2 ^ 2 * ((q + h) * x + (q₁ + h₁) * y) ^ 2 := by ring
    _ = _ := by rw [this]; simp only [x, y]; push_cast; ring
end Quantum.Extract
