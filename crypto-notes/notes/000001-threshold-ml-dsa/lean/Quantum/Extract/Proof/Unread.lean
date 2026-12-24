import Quantum.Extract.Proof.UnreadCells
/-! # Unread

After the query that one run makes and the other leaves out, the first run holds a family of vectors, one for each outcome.
It is compared with the second run's vector, read at that cell. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Textbook Reset Induct
open scoped ENNReal
variable {C T Q Y α σ ι : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
variable {K L₀ a₁ b₁ a₂ b₂ : ℝ≥0∞}

theorem both_join [Fintype ι] {x y : ι → ℝ≥0∞} {u w e : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    {r u₀ w₀ X Z : ℝ} (hr : 0 ≤ r) (su : ∑ i, u i = u₀) (sw : ∑ i, w i = w₀) (se : √(∑ i, e i) ≤ X) (hZ : X + r * √w₀ ≤ Z)
    (h : ∀ i, Both K L₀ a₁ b₁ a₂ b₂ (x i) (y i) (.ofReal (u i)) (.ofReal (w i)) (.ofReal ((√(e i) + r * √(w i)) ^ 2))) :
    Both K L₀ a₁ b₁ a₂ b₂ (∑ i, x i) (∑ i, y i) (.ofReal u₀) (.ofReal w₀) (.ofReal (Z ^ 2)) := by
  have := Both.sum h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hu i, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, su, sw] at this
  exact this.more (ENNReal.ofReal_le_ofReal ((Induct.sum_sq_le _ _ he hw hr se sw).trans
    (pow_le_pow_left₀ (add_nonneg ((Real.sqrt_nonneg _).trans se) (by positivity)) hZ 2)))
theorem both_leaf [Fintype ι] (leaf : Leaf S K L₀ a₁ b₁ a₂ b₂) {φ : ℝ≥0∞} (hφ : φ ≤ 1) (a b : ι → S.Basis → ℂ) :
    Both K L₀ a₁ b₁ a₂ b₂ (∑ i, φ * M (a i)) (φ * .ofReal (∑ i, mass (b i))) (.ofReal (∑ i, mass (a i))) (.ofReal (∑ i, mass (b i)))
      (.ofReal (∑ i, mass (a i - b i))) := by
  have := Both.sum (K := K) (L := L₀) (a := a₁) (b := b₁) (a' := a₂) (b' := b₂) (x := fun i => φ * M (a i))
    (y := fun i => φ * M (b i)) (u := fun i => M (a i)) (w := fun i => M (b i)) (e := fun i => M (a i - b i))
    fun i => ⟨leaf.2 _ hφ _ _, by
      have := leaf.2 _ hφ (b i) (a i)
      rwa [show M (b i - a i) = M (a i - b i) by unfold M; rw [mass_sub_comm]] at this⟩
  rw [← Finset.mul_sum (f := fun i => M (b i))] at this
  simpa only [sum_M] using this
variable (L : Finset C) (c : C)
/-- The vector with which the member i of the family is compared. -/
def mate (ψ : (regs S C Y).Basis → ℂ) : Option Y ⊕ Y → (regs S C Y).Basis → ℂ | .inl u => rd L c ψ u | .inr _ => 0
theorem sum_mate (ψ : (regs S C Y).Basis → ℂ) : ∑ i, mass (mate L c ψ i) = mass ψ := by
  simp only [Fintype.sum_sum_type, mate, mass_zero, Finset.sum_const_zero, add_zero, sum_rd]
def far (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) (ψ : (regs S C Y).Basis → ℂ) : ℝ := ∑ i, mass (a i - mate L c ψ i)
theorem far_nonneg (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) (ψ) : 0 ≤ far L c a ψ := Finset.sum_nonneg fun _ _ => mass_nonneg _
/-- Each member has a value in the cell c. -/
def Filled (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) : Prop :=
  a (.inl none) = 0 ∧ ∀ i, ∃ y, Holds {c} [(c, y)] (a i)
theorem Holds.more {L L' : Finset C} {H : List (C × Y)} {φ : (regs S C Y).Basis → ℂ} (h : Holds L H φ) (s : ∀ v ∈ H, v.1 ∈ L') :
    Holds L' H φ := fun v hv => ⟨s v hv, (h v hv).2⟩
variable {L c}
theorem Filled.step {a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ} (h : Filled c a) {U : ((regs S C Y).Basis → ℂ) → (regs S C Y).Basis → ℂ}
    (z : U 0 = 0) (L L' : Finset C) (H : List (C × Y))
    (k : ∀ y φ, Holds (insert c L) [(c, y)] φ → Holds L' (H ++ [(c, y)]) (U φ)) : Filled c fun i => U (a i) :=
  ⟨(congrArg U h.1).trans z, fun i => (h.2 i).imp fun y u => fun v hv => ⟨by simp_all,
    (k y _ (Holds.more u (by simp)) v (List.mem_append_right _ hv)).2⟩⟩
theorem far_same [Fintype ι] {a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ} {ψ} (U : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ)
    (hU : ∀ φ, ∑ v, mass (U v *ᵥ φ) = mass φ) (L' : Finset C) (ψ' : ι → (regs S C Y).Basis → ℂ)
    (e : ∀ v u, U v *ᵥ rd L c ψ u = rd L' c (ψ' v) u) : ∑ v, far L' c (fun i => U v *ᵥ a i) (ψ' v) = far L c a ψ := by
  unfold far; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun v _ => ?_).trans (hU _)
  cases i <;> simp only [mate, ← e, mulVec_sub, mulVec_zero]
theorem far_again {a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ} (h : Filled c a) (ψ) :
    ∑ v, far (insert c L) c (fun i => look (insert c L) c v *ᵥ a i) (look L c v *ᵥ ψ) ≤ far L c a ψ := by
  have m := Finset.mem_insert_self c L
  set χ := G S Y L c *ᵥ ψ
  have e1 (v) (ξ : (regs S C Y).Basis → ℂ) : look (insert c L) c v *ᵥ ξ = J S c v *ᵥ ξ := by rw [look_eq, ← mulVec_mulVec, G_of_mem _ _ m]
  have e2 (v u) : rd (insert c L) c (look L c v *ᵥ ψ) u = pj (· c = u) (J S c v *ᵥ χ) := by
    rw [rd, G_of_mem _ _ m, look_eq, ← mulVec_mulVec]
  have e3 (y u) : pj (· c = u) (J S c (.inl y) *ᵥ χ) = J S c (.inl y) *ᵥ pj (· c = u) χ := funext fun z => by
    simp only [pj_apply, J_inl]; split_ifs <;> rfl
  have e4 (y i) : J S c (.inr y) *ᵥ a i = 0 := funext fun z => by
    obtain ⟨y', u⟩ := h.2 i
    rw [J_inr, by_contra (p := a i (put z c none) = 0) fun n => by simpa using (u _ List.mem_cons_self).2 _ n]; simp
  have e5 (y) : J S c (.inr y) *ᵥ χ = J S c (.inr y) *ᵥ pj (· c = none) χ := funext fun z => by simp [J_inr, pj_apply]
  have s1 (ξ : (regs S C Y).Basis → ℂ) : ∑ y, mass (J S c (.inl y) *ᵥ ξ) + ∑ y, mass (J S c (.inr y) *ᵥ ξ) = mass ξ := by
    rw [← mass_J (c := c) ξ, Fintype.sum_sum_type]
  have n1 (ξ : (regs S C Y).Basis → ℂ) (g : Y → Y ⊕ Y) : 0 ≤ ∑ y, mass (J S c (g y) *ᵥ ξ) := Finset.sum_nonneg fun _ _ => mass_nonneg _
  have e6 (y) : J S c (.inl y) *ᵥ pj (· c = none) χ = 0 := funext fun z => by
    rw [J_inl, pj_apply]; split_ifs with a b
    exacts [by simp [a] at b, rfl, rfl]
  unfold far
  simp only [Fintype.sum_sum_type, mate, e1, e2, e3, e4, sub_zero, zero_sub, mass_neg, mass_zero, Finset.sum_const_zero, add_zero,
    ← mulVec_sub, Finset.sum_add_distrib, Fintype.sum_option, h.1, e6]
  simp only [mulVec_zero, zero_sub, mass_neg, mass_zero, Finset.sum_const_zero, zero_add]
  have t1 : ∑ y, ∑ u, mass (J S c (.inl y) *ᵥ (a (.inl (some u)) - pj (· c = some u) χ)) ≤ ∑ u, mass (a (.inl (some u)) - rd L c ψ (some u)) := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum fun u _ => (le_add_of_nonneg_right (n1 _ .inr)).trans_eq (s1 _)
  have t2 : ∑ y, ∑ u, mass (J S c (.inl y) *ᵥ a (.inr u)) ≤ ∑ u, mass (a (.inr u)) := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum fun u _ => (le_add_of_nonneg_right (n1 _ .inr)).trans_eq (s1 _)
  have t3 : ∑ y, mass (J S c (.inr y) *ᵥ χ) ≤ mass (rd L c ψ none) := by
    simp only [e5]; exact (le_add_of_nonneg_left (n1 _ .inl)).trans_eq (s1 _)
  have t4 (y) := sum_mass_pj (fun D : DB C Y => D c) (J S c (.inr y) *ᵥ χ)
  simp only [Fintype.sum_option] at t4
  have t5 := Finset.sum_congr (rfl : (Finset.univ : Finset Y) = _) fun y _ => t4 y
  rw [Finset.sum_add_distrib] at t5
  linarith
variable {mark : C → Y → T} {γ : ℝ} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) (rare : Rare mark γ)
  (host : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) {φ : α × σ → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1)
include leaf rare hφ
theorem after_run (c : C) (t : Player S C T Y R α) : ∀ {q d l : ℕ} L (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) ψ s,
    t.Caps (· matches .extract _) (fun _ => True) q d l → Filled c a →
    Both K L₀ a₁ b₁ a₂ b₂ (∑ i, Tree.form (S := regs S C Y) host val φ (compress mark t (insert c L)) (a i) s)
      (Tree.form (S := regs S C Y) host val φ (compress mark t L) ψ s) (.ofReal (∑ i, mass (a i))) (.ofReal (mass ψ))
      (.ofReal ((√(far L c a ψ) + l * (4 * √γ) * √(mass ψ)) ^ 2)) := by
  have sm {ι : Type} [Fintype ι] (U : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ) (hU : ∀ φ, ∑ v, mass (U v *ᵥ φ) = mass φ)
      (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) : ∑ v, ∑ i, mass (U v *ᵥ a i) = ∑ i, mass (a i) := by
    rw [Finset.sum_comm]; simp only [hU]
  have nn (a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ) : 0 ≤ ∑ i, mass (a i) := Finset.sum_nonneg fun _ _ => mass_nonneg _
  induction t with
  | ret y =>
    intro q d l L a ψ s _ _
    have := both_leaf leaf (hφ (y, s)) a (mate L c ψ)
    rw [sum_mate] at this
    refine this.more (ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (far_nonneg L c a ψ)).symm.le.trans ?_))
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  | draw p k ih =>
    intro q d l L a ψ s c1 fl
    simp only [compress, Tree.form, sum_wsum]
    exact .mean p fun x hx => ih x L a ψ s (c1 x hx) fl
  | ask x k ih =>
    intro q d l L a ψ s c1 fl
    cases x with
    | other x =>
      simp only [compress, Tree.form, sum_wsum]
      exact .mean (host x s) fun r _ => ih r.1 L a ψ r.2 (c1.2 _) fl
    | hash c' =>
      simp only [compress, Extract.form_measuring, Finset.insert_comm c' c L]
      rw [Finset.sum_comm]
      refine both_join (fun _ => nn _) (fun _ => mass_nonneg _) (fun _ => far_nonneg _ _ _ _) (by positivity)
        (sm _ (sum_mass_look _ c') a) (sum_mass_look L c' ψ) (Real.sqrt_le_sqrt ?_) le_rfl fun v => ih _ _ _ _ s (c1.2 _)
          (fl.step (U := (look (insert c L) c' v *ᵥ ·)) (mulVec_zero _) L _ [_] fun y φ u => u.look c' v)
      by_cases e : c' = c
      · subst e; exact far_again fl ψ
      · exact (far_same _ (sum_mass_look _ c') _ _ fun v u => rd_look L ψ e u v).le
    | extract τ =>
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l from c1.1)
      simp only [compress, Extract.form_measuring]
      rw [Finset.sum_comm]
      refine both_join (X := √(far L c a ψ) + 4 * √γ * √(mass ψ)) (fun _ => nn _) (fun _ => mass_nonneg _)
        (fun _ => far_nonneg _ _ _ _) (by positivity) (sm _ (sum_mass_pj (first mark τ)) a) (sum_mass_pj (first mark τ) ψ) ?_
        (le_of_eq (by simp; ring)) fun v => ih _ _ _ _ s (c1.2 _)
          (fl.step (U := pj (first mark τ · = v)) (mulVec_zero _) L _ [] fun y φ u => u.pj _)
      have m := sqrt_sum_mass_add_le (S := regs S C Y) Finset.univ
        (fun p : Option C × (Option Y ⊕ Y) => pj (first mark τ · = p.1) (a p.2 - mate L c ψ p.2))
        fun p => pj (first mark τ · = p.1) (mate L c ψ p.2) - mate L c (pj (first mark τ · = p.1) ψ) p.2
      simp only [Fintype.sum_prod_type, pj_sub, sub_add_sub_cancel] at m
      refine m.trans (add_le_add (le_of_eq (congrArg _ ?_)) (le_trans (le_of_eq (congrArg _ ?_)) (rd_extract L c ψ rare τ)))
      · rw [Finset.sum_comm]; simp only [← pj_sub, sum_mass_pj]; rfl
      · simp [Fintype.sum_sum_type, mate, pj]
  | act m op k ih =>
    intro q d l L a ψ s c1 fl
    simp only [compress, Tree.form]
    rw [Finset.sum_comm]
    exact both_join (fun _ => nn _) (fun _ => mass_nonneg _) (fun _ => far_nonneg _ _ _ _) (by positivity)
      (sm _ (sum_mass_onOwn c1.1) a) (sum_mass_onOwn c1.1 ψ)
      (Real.sqrt_le_sqrt (far_same _ (sum_mass_onOwn c1.1) L _ fun v u => rd_onOwn L c ψ u _).le) le_rfl
      fun i => ih i L _ _ s (c1.2 _) (fl.step (U := (onOwn (op i) *ᵥ ·)) (mulVec_zero _) L _ [] fun y φ u => u.onOwn _)
  | layer l₀ f k ih =>
    intro q d l L a ψ s c1 fl
    simp only [form_layer]
    generalize (fun x => val s (rest (S := regs S C Y) (f x))) = v
    have := ih L (fun i => shift (S := regs S C Y) l₀ v (query (insert c L) l₀ f *ᵥ a i))
      (shift (S := regs S C Y) l₀ v (query L l₀ f *ᵥ ψ)) s c1.2.2.2
      (fl.step (U := fun ξ => shift (S := regs S C Y) l₀ v (query (insert c L) l₀ f *ᵥ ξ)) (by rw [mulVec_zero]; rfl) L _ []
        fun y φ u => (u.query l₀ f).shift _ _)
    have e : far L c (fun i => shift (S := regs S C Y) l₀ v (query (insert c L) l₀ f *ᵥ a i))
        (shift (S := regs S C Y) l₀ v (query L l₀ f *ᵥ ψ)) = far L c a ψ :=
      Finset.sum_congr rfl fun i _ => by
        cases i with
        | inl u => rw [mate, mate, ← rd_shift, ← rd_query, ← shift_sub, mass_shift, ← mulVec_sub, mass_query]
        | inr u => rw [mate, mate, sub_zero, sub_zero, mass_shift, mass_query]
    simp only [e, mass_shift, mass_query] at this
    exact this
/-- The player that makes the first m of the unread queries. -/
def made : Idling S C T Y R α → ℕ → Player S C T Y R α
  | .ret a, _ => .ret a
  | .draw p k, m => .draw p fun b => made (k b) m
  | .ask (.inl x) k, m => .ask x fun r => made (k r) m
  | .ask (.inr _) k, 0 => made (k ()) 0
  | .ask (.inr c) k, m + 1 => .ask (.hash c) fun _ => made (k ()) m
  | .act n op k, m => .act n op fun i => made (k i) m
  | .layer l f k, m => .layer l (fun x => busy (f x)) (made k m)
omit leaf rare hφ in
theorem caps_made {c : Call C T Q ⊕ C → Bool} {c' : Call C T Q → Bool} (e : ∀ x, c' x ≤ c (.inl x)) (e' : ∀ x, c' (.hash x) = false)
    {ok} {ok' : Code C T Y R S.V → Prop} (w : ∀ f, ok f → ok' (busy f)) {t : Idling S C T Y R α} {q d n} (h : t.Caps c ok q d n) (m)
    {n'} (hn : n ≤ n') : (made t m).Caps c' ok' q d n' := by
  induction t generalizing q d n n' m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) m hn
  | ask x k ih =>
    have le (x) : (c' x).toNat ≤ (c (.inl x)).toNat := by have := e x; revert this; cases c' x <;> cases c (.inl x) <;> simp
    rcases x with x | x
    · have := h.1; have := le x
      exact ⟨by omega, fun r => ih r (h.2 r) m (by omega)⟩
    · cases m with
      | zero => exact ih () (h.2 ()) 0 (by omega)
      | succ m => exact ⟨by simp [e'], fun _ => ih () (h.2 ()) m (by simp [e']; omega)⟩
  | act n op k ih => exact ⟨h.1, fun i => ih i (h.2 i) m hn⟩
  | layer l f k ih => exact ⟨fun x => w _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2 m hn⟩
theorem before_run (t : Idling S C T Y R α) : ∀ {q d l : ℕ} m L (ψ : (regs S C Y).Basis → ℂ) s,
    t.Caps (· matches .inl (.extract _)) (fun _ => True) q d l →
    Both K L₀ a₁ b₁ a₂ b₂ (Tree.form (S := regs S C Y) host val φ (compress mark (made t (m + 1)) L) ψ s)
      (Tree.form (S := regs S C Y) host val φ (compress mark (made t m) L) ψ s) (.ofReal (mass ψ)) (.ofReal (mass ψ))
      (.ofReal ((√(2 * void L ψ) + l * (4 * √γ) * √(mass ψ)) ^ 2)) := by
  have nn (L : Finset C) (ψ : (regs S C Y).Basis → ℂ) : 0 ≤ 2 * void L ψ := by linarith [void_nonneg L ψ]
  have lk (c : C) (L : Finset C) (ψ : (regs S C Y).Basis → ℂ) : √(∑ v, 2 * void (insert c L) (look L c v *ᵥ ψ)) ≤ √(2 * void L ψ) :=
    Real.sqrt_le_sqrt (by rw [← Finset.mul_sum]; linarith [void_look L c ψ])
  induction t with
  | ret y =>
    intro q d l m L ψ s _
    have := both_leaf (ι := Unit) leaf (hφ (y, s)) (fun _ => ψ) fun _ => ψ
    simp only [Fintype.sum_unique, sub_self, mass_zero, ENNReal.ofReal_zero] at this
    exact this.more zero_le
  | draw p k ih =>
    intro q d l m L ψ s c1
    simp only [made, compress, Tree.form]
    exact .mean p fun x hx => ih x m L ψ s (c1 x hx)
  | ask x k ih =>
    intro q d l m L ψ s c1
    rcases x with (c | τ | x) | c
    · simp only [made, compress, Extract.form_measuring]
      exact both_join (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => nn _ _) (by positivity) (sum_mass_look L c ψ)
        (sum_mass_look L c ψ) (lk c L ψ) le_rfl fun v => ih _ m _ _ s (c1.2 _)
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l from c1.1)
      simp only [made, compress, Extract.form_measuring]
      refine both_join (X := √(2 * void L ψ) + 4 * √γ * √(mass ψ)) (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => nn _ _)
        (by positivity) (sum_mass_pj (first mark τ) ψ) (sum_mass_pj (first mark τ) ψ) ?_ (le_of_eq (by simp; ring))
        fun v => ih _ m _ _ s (c1.2 _)
      have a := void_extract L ψ rare τ
      have two : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have p : 0 ≤ √γ * √(mass ψ) := by positivity
      rw [← Finset.mul_sum, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
      refine (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg 2)).trans ?_
      nlinarith
    · simp only [made, compress, Tree.form]
      exact .mean (host x s) fun r _ => ih r.1 m L ψ r.2 (c1.2 _)
    · cases m with
      | succ m =>
        simp only [made, compress, Extract.form_measuring]
        exact both_join (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => nn _ _) (by positivity) (sum_mass_look L c ψ)
          (sum_mass_look L c ψ) (lk c L ψ) le_rfl fun v => ih _ m _ _ s (c1.2 _)
      | zero =>
        let a : Option Y ⊕ Y → (regs S C Y).Basis → ℂ := fun
          | .inl none => 0 | .inl (some y) => look L c (.inl y) *ᵥ ψ | .inr y => look L c (.inr y) *ᵥ ψ
        have hl (v : Y ⊕ Y) : Holds {c} [(c, v.elim id id)] (look L c v *ᵥ ψ) :=
          Holds.more (Holds.look (L := L) (H := []) (fun _ h => nomatch h) c v) (by simp)
        have fl : Filled c a := ⟨rfl, fun
          | .inl none => ⟨default, fun v hv => ⟨by simp_all, fun z h => (h rfl).elim⟩⟩
          | .inl (some y) => ⟨_, hl (.inl y)⟩ | .inr y => ⟨_, hl (.inr y)⟩⟩
        have := after_run leaf rare host val hφ c (made (k ()) 0) L a ψ s (caps_made (c' := (· matches .extract _))
          (fun x => by cases x <;> exact le_rfl) (fun _ => rfl) (fun _ _ => trivial) (c1.2 ()) 0 le_rfl) fl
        have sm : ∑ i, mass (a i) = mass ψ := by
          rw [← sum_mass_look L c ψ]; simp [Fintype.sum_sum_type, Fintype.sum_option, a]
        simp only [made, compress, Extract.form_measuring]
        rw [sm] at this
        simp only [Fintype.sum_sum_type, Fintype.sum_option, a, form_zero, zero_add] at this ⊢
        refine this.more (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt ?_) (by simp)) 2))
        have e1 (y : Y) : look L c (.inl y) *ᵥ ψ = rd L c ψ (some y) := funext fun z => by
          rw [look_eq, ← mulVec_mulVec, J_inl, rd, pj_apply]; congr
        have e2 : ∑ y, mass (look L c (.inl y) *ᵥ ψ) + ∑ y, mass (look L c (.inr y) *ᵥ ψ) = mass ψ := by
          rw [← sum_mass_look L c ψ, Fintype.sum_sum_type]
        have e3 := sum_rd L c ψ
        rw [Fintype.sum_option] at e3
        simp only [e1] at e2
        have e4 : mass (rd L c ψ none) ≤ void L ψ :=
          Finset.single_le_sum (f := fun c => mass (rd L c ψ none)) (fun _ _ => mass_nonneg _) (Finset.mem_univ c)
        simp only [far, Fintype.sum_sum_type, Fintype.sum_option, mate, e1, sub_self, zero_sub, sub_zero, mass_neg, mass_zero,
          Finset.sum_const_zero]
        linarith
  | act n op k ih =>
    intro q d l m L ψ s c1
    simp only [made, compress, Tree.form]
    exact both_join (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => nn _ _) (by positivity) (sum_mass_onOwn c1.1 ψ)
      (sum_mass_onOwn c1.1 ψ) (le_of_eq (by rw [← Finset.mul_sum, void_onOwn L ψ c1.1])) le_rfl fun i => ih i m L _ s (c1.2 _)
  | layer l₀ f k ih =>
    intro q d l m L ψ s c1
    simp only [made, form_layer]
    have := ih m L (shift (S := regs S C Y) l₀ (fun x => val s (rest (S := regs S C Y) (busy (f x))))
      (query L l₀ (fun x => busy (f x)) *ᵥ ψ)) s c1.2.2.2
    rw [void_shift, void_query, mass_shift, mass_query] at this
    exact this
omit leaf rare hφ
theorem made_zero (t : Idling S C T Y R α) : made t 0 = idled false t := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x k ih => rcases x with x | x; exacts [congrArg (Tree.ask x) (funext ih), ih ()]
  | act n op k ih => exact congrArg (Tree.act n op) (funext ih)
  | layer l f k ih => exact congrArg (Tree.layer l _) ih
theorem form_made {t : Idling S C T Y R α} {ok q d n} (h : t.Caps Sum.isRight ok q d n) (L) (ψ : (regs S C Y).Basis → ℂ) (s) :
    Tree.form (S := regs S C Y) host val φ (compress mark (made t n) L) ψ s =
      Tree.form (S := regs S C Y) host val φ (compress mark (idled true t) L) ψ s := by
  induction t generalizing q d n L ψ s with
  | ret a => rfl
  | draw p k ih =>
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [ih b (h b hb)]
    · rw [not_not.1 (mt (PMF.mem_support_iff p b).2 hb), zero_mul, zero_mul]
  | ask x k ih =>
    rcases x with (c | τ | x) | c
    · exact Finset.sum_congr rfl fun i _ => ih _ (h.2 _) _ _ _
    · exact Finset.sum_congr rfl fun i _ => ih _ (h.2 _) _ _ _
    · exact tsum_congr fun r => congrArg _ (ih r.1 (h.2 _) _ _ _)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
      exact Finset.sum_congr rfl fun i _ => ih _ (h.2 ()) _ _ _
  | act n op k ih => exact Finset.sum_congr rfl fun i _ => ih i (h.2 i) _ _ _
  | layer l f k ih => simp only [made, idled, form_layer, ih h.2.2.2]
theorem caps_idled {ok} {ok' : Code C T Y R S.V → Prop} (w : ∀ f, ok f → ok' (busy f)) {c} {t : Idling S C T Y R α} {q d n}
    (h : t.Caps c ok q d n) : (idled true t).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [⟨le_rfl, fun r => ih r (h.2 r)⟩, ⟨le_rfl, fun _ => ih () (h.2 ())⟩]
  | act n op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => w _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem unread : Unread := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d n l γ host s E one c1 c2 rare still
  have m1 : mass (empty (C := C) (Y := Y) ψ) = 1 := (mass_empty ψ).trans one
  have cm (m) : (made t m).Caps (fun _ => false) (Slot o j) q d n :=
    caps_made (fun _ => Bool.false_le _) (fun _ => rfl) (fun _ h => h) c1 m le_rfl
  let F m := Tree.form (S := regs S C Y) host (Induct.value host) (ind E) (compress mark (made t m) ∅) (empty ψ) s
  have le (m) : F m ≤ 1 := by
    simpa [m1] using form_le_mass host (Induct.value host) ((stays C T Q Y α R S mark (made t m) ψ o (fun _ => false) j q d 0 ∅).2
      (caps_unmark (fun x => by cases x <;> rfl) (cm m))) (ind_le E) (empty ψ) s
  have step (m) : Close (F m).toReal (F (m + 1)).toReal (l * (4 * √γ)) 0 := by
    have run {K L₀ a₁ b₁ a₂ b₂} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) :=
      before_run leaf rare host (Induct.value host) (ind_le E) t m ∅ (empty ψ) s c2
    simp only [m1, void_empty, mul_zero, Real.sqrt_zero, Real.sqrt_one, zero_add, mul_one, ENNReal.ofReal_one] at run
    exact close_of (le _) (le _) (by positivity) (fun t ht => run (leaf_root ht)) fun t ht => run (leaf_add ht)
  have all (m : ℕ) : Close (F m).toReal (F 0).toReal (m * (l * (4 * √γ))) 0 := by
    induction m with
    | zero => simp [Close]
    | succ m ih =>
      obtain ⟨x1, x2, x3⟩ := step m
      obtain ⟨y1, y2, y3⟩ := ih
      simp only [add_zero] at *
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> simp only [add_zero]
      · rw [abs_sub_le_iff] at *; constructor <;> linarith [x1.1, x1.2, y1.1, y1.2]
      · linarith
      · linarith
  rw [simulated_form stays mark still (caps_idled (fun _ h => h) c1) one, ← form_made host _ c1, ← made_zero,
    simulated_form stays mark still (cm 0) one, show 4 * (n : ℝ) * l * √γ = n * (l * (4 * √γ)) by ring]
  exact all n
end Quantum.Extract
