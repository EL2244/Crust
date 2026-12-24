import Quantum.Extract.Proof.DeferBase
/-! # Early and late plans: the induction

The early game holds one vector for each list of paths of the plans that it has run ahead. The late game holds one vector.
Before the first note no mark is pending, so queries add no distance. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Defer
open Classical Common Matrix Function Textbook Reset Induct
open scoped ENNReal
variable {C T Q Y N B α σ : Type} {R : Q → Type} {S : Regs}
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Inhabited B] (mark : C → Y → T) (plan : N → Plan C T B)

/-- The queries that are left to pay for. -/
def Count (quiet : Prop) (t : Schedule S C T Y N B R α) (q h : ℕ) : Prop :=
  (∃ d, t.Caps (· matches .call (.hash _)) (fun _ => True) q d h) ∨
    quiet ∧ After (· matches .note _) (· matches .call (.hash _)) t q h
theorem defer_run {K L₀ a₁ b₁ a₂ b₂ : ℝ≥0∞} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) {γ : ℝ} (rare : Rare mark γ) (w l : ℕ)
    (hp : ∀ i, Law.Plain (fun _ => true) (plan i) w) {ok} (host : (x : Q) → σ → PMF (R x × σ)) (val) {φ : α × σ → ℝ≥0∞}
    (hφ : ∀ y, φ y ≤ 1) (t : Schedule S C T Y N B R α) :
    ∀ {q d n q₁ h₁ : ℕ} (G : Type) [Fintype G] (lab : DB C Y → G) (E : G → List T) (m : G → N → Option B) (done : N → Bool) L
      (a : G → (regs S C Y).Basis → ℂ) ψ s, t.Caps (· matches .note _) ok q d n → Count (∀ g, E g = []) t q₁ h₁ →
    Asks mark E lab → (∀ g, (E g).length + n * w ≤ l) → (∀ g i, (m g i).isSome = done i) →
    (∀ g i b, m g i = some b → ∃ π, follow w (plan i) π = b ∧ ∀ D, lab D = g → trace mark w (plan i) D = π) →
    Both K L₀ a₁ b₁ a₂ b₂ (∑ g, (compress mark (placed plan true t (m g)) L).form host val φ (a g) s)
      ((compress mark (placed plan false t fun _ => none) L).form host val φ ψ s) (.ofReal (∑ g, mass (a g))) (.ofReal (mass ψ))
      (.ofReal ((√(dist lab a ψ) + (q₁ + h₁) * (8 * √(l * γ)) * √(mass ψ)) ^ 2)) := by
  set κ := 8 * √(l * γ)
  have hκ : 0 ≤ κ := by positivity
  have split {G ι : Type} [Fintype G] [Fintype ι] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ)
      (U : ι → Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ) (hU : ∀ φ, ∑ i, mass (U i *ᵥ φ) = mass φ) {x y : ι → ℝ≥0∞}
      {r c Z : ℝ} (hr : 0 ≤ r) (hc : √(∑ g, ∑ i, mass (U i *ᵥ pj (lab · = g) ψ - pj (lab · = g) (U i *ᵥ ψ))) ≤ c)
      (hZ : √(dist lab a ψ) + c + r * √(mass ψ) ≤ Z)
      (h : ∀ i, Both K L₀ a₁ b₁ a₂ b₂ (x i) (y i) (.ofReal (∑ g, mass (U i *ᵥ a g))) (.ofReal (mass (U i *ᵥ ψ)))
        (.ofReal ((√(dist lab (fun g => U i *ᵥ a g) (U i *ᵥ ψ)) + r * √(mass (U i *ᵥ ψ))) ^ 2))) :
      Both K L₀ a₁ b₁ a₂ b₂ (∑ i, x i) (∑ i, y i) (.ofReal (∑ g, mass (a g))) (.ofReal (mass ψ)) (.ofReal (Z ^ 2)) :=
    join (fun _ => Finset.sum_nonneg fun _ _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => dist_nonneg _ _ _) hr
      (by rw [Finset.sum_comm]; simp only [hU]) (hU ψ) ((dist_step lab a ψ U hU).trans (add_le_add_right hc _)) hZ h
  have both {G ι : Type} [Fintype G] [Fintype ι] (lab : DB C Y → G) (a : G → (regs S C Y).Basis → ℂ) (ψ) (u : DB C Y → ι)
      {x y : ι → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
      (h : ∀ i, Both K L₀ a₁ b₁ a₂ b₂ (x i) (y i) (.ofReal (∑ g, mass (pj (u · = i) (a g)))) (.ofReal (mass (pj (u · = i) ψ)))
        (.ofReal ((√(dist lab (fun g => pj (u · = i) (a g)) (pj (u · = i) ψ)) + r * √(mass (pj (u · = i) ψ))) ^ 2))) :
      Both K L₀ a₁ b₁ a₂ b₂ (∑ i, x i) (∑ i, y i) (.ofReal (∑ g, mass (a g))) (.ofReal (mass ψ))
        (.ofReal ((√(dist lab a ψ) + r * √(mass ψ)) ^ 2)) :=
    join (fun _ => Finset.sum_nonneg fun _ _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => dist_nonneg _ _ _) hr
      (by rw [Finset.sum_comm]; simp only [sum_mass_pj]) (sum_mass_pj u ψ) (le_of_eq (congrArg _ (dist_both lab a ψ u))) le_rfl h
  induction t with
  | ret y =>
    intro q d n q₁ h₁ G _ lab E m done L a ψ s _ _ _ _ _ _
    have := Both.sum (K := K) (L := L₀) (a := a₁) (b := b₁) (a' := a₂) (b' := b₂) (x := fun g => φ (y, s) * M (a g))
      (y := fun g => φ (y, s) * M (pj (lab · = g) ψ)) (u := fun g => M (a g)) (w := fun g => M (pj (lab · = g) ψ))
      (e := fun g => M (a g - pj (lab · = g) ψ)) fun g => ⟨leaf.2 _ (hφ _) _ _, by
        have := leaf.2 _ (hφ (y, s)) (pj (lab · = g) ψ) (a g)
        rwa [show M (pj (lab · = g) ψ - a g) = M (a g - pj (lab · = g) ψ) by unfold M; rw [mass_sub_comm]] at this⟩
    rw [← Finset.mul_sum (f := fun g => M (pj (lab · = g) ψ))] at this
    simp only [sum_M, sum_mass_pj] at this
    refine Both.more this (ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (dist_nonneg lab a ψ)).symm.le.trans ?_))
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  | draw p k ih =>
    intro q d n q₁ h₁ G _ lab E m done L a ψ s c cnt asks len same kept
    simp only [placed, compress, Tree.form, sum_wsum]
    exact .mean p fun x hx => ih x G lab E m done L a ψ s (c x hx)
      (cnt.imp (fun ⟨d, u⟩ => ⟨d, u x hx⟩) fun u => ⟨u.1, u.2 x hx⟩) asks len same kept
  | ask x k ih =>
    intro q d n q₁ h₁ G _ lab E m done L a ψ s c cnt asks len same kept
    cases x with
    | call x =>
      cases x with
      | other x =>
        simp only [placed, compress, Tree.form, sum_wsum]
        exact .mean (host x s) fun r _ => ih r.1 G lab E m done L a ψ r.2 (c.2 _)
          (cnt.imp (fun ⟨d, u⟩ => ⟨d, u.2 _⟩) fun u => ⟨u.1, u.2 _⟩) asks len same kept
      | extract τ =>
        simp only [placed, compress, Induct.form_measuring]
        rw [Finset.sum_comm]
        exact both lab a ψ (first mark τ) (by positivity) fun v => ih v G lab E m done L _ _ s (c.2 _)
          (cnt.imp (fun ⟨d, u⟩ => ⟨d, u.2 _⟩) fun u => ⟨u.1, u.2 _⟩) asks len same kept
      | hash x =>
        obtain ⟨h', μ, next, ins, le⟩ : ∃ (h' : ℕ) (μ : ℝ), (∀ y, Count (∀ g, E g = []) (k y) q₁ h') ∧
            (∀ c, ∃ P, Inside lab c P μ) ∧ 8 * √μ + (q₁ + h') * κ ≤ (q₁ + h₁) * κ := by
          rcases cnt with ⟨d, u⟩ | ⟨e, u⟩
          · obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h₁ from u.1)
            exact ⟨h', _, fun y => .inl ⟨d, u.2 y⟩, asks.inside mark rare (l := l) fun g => (Nat.le_add_right _ _).trans (len g),
              le_of_eq (by simp only [κ]; push_cast; ring)⟩
          · exact ⟨h₁, _, fun y => .inr ⟨e, u y⟩, asks.inside mark rare (l := 0) fun g => by simp [e], by simp⟩
        obtain ⟨P, hP⟩ := ins x
        simp only [placed, compress, Induct.form_measuring]
        rw [Finset.sum_comm]
        refine split lab a ψ (look L x) (sum_mass_look L x) (by positivity) (pass_look L ψ hP) ?_
          fun v => ih _ G lab E m done _ _ _ s (c.2 _) (next _) asks len same kept
        nlinarith [Real.sqrt_nonneg (mass ψ)]
    | note i =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from c.1)
      have next : ∃ d, (k ()).Caps (· matches .call (.hash _)) (fun _ => True) q₁ d h₁ :=
        cnt.elim (fun ⟨d, u⟩ => ⟨d, u.2 _⟩) fun u => u.2 ()
      simp only [placed, if_true, Bool.false_eq_true, if_false, form_plan mark host val φ _ L s w _ (hp i)]
      have := ih () (G × Path C w) _ _ (fun g => update (m g.1) i (some (follow w (plan i) g.2))) (update done i true) L
        (fun g => pj (trace mark w (plan i) · = g.2) (a g.1)) ψ s (c.2 _) (.inl next) (asks.more mark w (plan i))
        (fun g => by
          have := marks_length w (plan i) g.2
          have := len g.1
          simp only [List.length_append, Nat.add_sub_cancel, Bool.toNat_true, Nat.succ_mul] at *; omega)
        (fun g j => by
          by_cases e : j = i
          · subst e; simp
          · simp only [update_of_ne e, same])
        fun g j b hb => by
          by_cases e : j = i
          · subst e
            exact ⟨g.2, by simpa using hb, fun D hD => (Prod.ext_iff.1 hD).2⟩
          · rw [update_of_ne e] at hb
            obtain ⟨π, u, v⟩ := kept g.1 j b hb
            exact ⟨π, u, fun D hD => v D (Prod.ext_iff.1 hD).1⟩
      simp only [Fintype.sum_prod_type, sum_mass_pj, dist_refine] at this
      exact this
    | «recall» i =>
      have next (b) : Count (∀ g, E g = []) (k b) q₁ h₁ := cnt.imp (fun ⟨d, u⟩ => ⟨d, u.2 _⟩) fun u => ⟨u.1, u.2 _⟩
      cases e : done i with
      | false =>
        have no (g) : m g i = none := by simpa [e] using same g i
        simp only [placed, no, form_plan mark host val φ _ L s w _ (hp i)]
        rw [Finset.sum_comm]
        exact both lab a ψ (trace mark w (plan i)) (by positivity) fun π => ih _ G lab E m done L _ _ s (c.2 _) (next _)
          asks len same kept
      | true =>
        have yes (g) : ∃ π, m g i = some (follow w (plan i) π) ∧ ∀ D, lab D = g → trace mark w (plan i) D = π := by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((same g i).trans e)
          obtain ⟨π, rfl, v⟩ := kept g i b hb
          exact ⟨π, hb, v⟩
        choose tr is fix using yes
        simp only [placed, is, form_plan mark host val φ _ L s w _ (hp i)]
        have e1 (g) : (compress mark (placed plan true (k (follow w (plan i) (tr g))) (m g)) L).form host val φ (a g) s =
            ∑ π, (compress mark (placed plan true (k (follow w (plan i) π)) (m g)) L).form host val φ
              (if tr g = π then a g else 0) s := by
          rw [Finset.sum_eq_single (tr g), if_pos rfl]
          · intro π _ hπ; rw [if_neg hπ.symm, form_zero]
          · simp
        simp only [e1]
        rw [Finset.sum_comm]
        refine join (fun _ => Finset.sum_nonneg fun _ _ => mass_nonneg _) (fun _ => mass_nonneg _) (fun _ => dist_nonneg _ _ _)
          (by positivity) ?_ (sum_mass_pj _ ψ) (le_of_eq (congrArg _ (dist_kept lab a ψ _ tr fun D => fix _ D rfl))) le_rfl
          fun π => ih _ G lab E m done L _ _ s (c.2 _) (next _) asks len same kept
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (tr g), if_pos rfl]
        · intro π _ hπ; rw [if_neg hπ.symm]; exact mass_eq_zero.2 rfl
        · simp
  | act n' op k ih =>
    intro q d n q₁ h₁ G _ lab E m done L a ψ s c cnt asks len same kept
    simp only [placed, compress, Tree.form]
    rw [Finset.sum_comm]
    refine split lab a ψ (fun i => onOwn (op i)) (sum_mass_onOwn c.1) (c := 0) (by positivity) (le_of_eq ?_) (le_of_eq (by rw [add_zero]))
      fun i => ih i G lab E m done L _ _ s (c.2 _) (cnt.imp (fun ⟨d, u⟩ => ⟨d, u.2 _⟩) fun u => ⟨u.1, u.2 _⟩) asks len same kept
    simp [pj_onOwn, mass_eq_zero.2]
  | layer l₀ f k ih =>
    intro q d n q₁ h₁ G _ lab E m done L a ψ s c cnt asks len same kept
    obtain ⟨q', μ, cnt', ins, le⟩ : ∃ (q' : ℕ) (μ : ℝ), Count (∀ g, E g = []) k q' h₁ ∧
        (∀ c, ∃ P, Inside lab c P μ) ∧ l₀.card * (8 * √μ) + (q' + h₁) * κ ≤ (q₁ + h₁) * κ := by
      rcases cnt with ⟨d, u⟩ | ⟨e, u⟩
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' u.2.1
        exact ⟨q', _, .inl ⟨_, by simpa using u.2.2.2⟩, asks.inside mark rare (l := l) fun g => (Nat.le_add_right _ _).trans (len g),
          le_of_eq (by simp only [κ]; push_cast; ring)⟩
      · exact ⟨q₁, _, .inr ⟨e, u⟩, asks.inside mark rare (l := 0) fun g => by simp [e], by simp⟩
    simp only [placed, form_layer]
    have hc := pass_query L ψ ins l₀ fun x => down (f x)
    have next := ih G lab E m done L
      (fun g => shift (S := regs S C Y) l₀ (fun x => val s (rest (down (f x)))) (query L l₀ (fun x => down (f x)) *ᵥ a g))
      (shift (S := regs S C Y) l₀ (fun x => val s (rest (down (f x)))) (query L l₀ (fun x => down (f x)) *ᵥ ψ)) s c.2.2.2 cnt'
      asks len same kept
    simp only [Induct.dist, pj_shift, ← shift_sub, mass_shift] at next
    have := split (ι := Unit) lab a ψ (fun _ => query L l₀ fun x => down (f x))
      (fun φ => (Fintype.sum_unique _).trans (mass_query φ l₀ _ L)) (r := (q' + h₁) * κ) (c := l₀.card * (8 * √μ) * √(mass ψ))
      (Z := √(dist lab a ψ) + (q₁ + h₁) * κ * √(mass ψ)) (by positivity) (by simp only [Fintype.sum_unique]; exact hc)
      (by nlinarith [Real.sqrt_nonneg (mass ψ)]) fun _ => next
    simp only [Fintype.sum_unique] at this
    exact this
end Quantum.Extract.Defer
