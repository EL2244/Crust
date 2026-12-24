import KeyMoves.Statement.Rings

/-! # Shares of a finite type -/
noncomputable section
namespace KeyMoves
open Finset Function Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem share_eq (p : X → Prop) [DecidablePred p] : share X p = (#(univ.filter p) : ℝ) / Fintype.card X := by
  rw [share, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem zero_le_share (p : X → Prop) : 0 ≤ share X p := by rw [share_eq]; positivity
theorem share_congr {p q : X → Prop} (h : ∀ x, p x ↔ q x) : share X p = share X q := by rw [show p = q from funext fun x => propext (h x)]
/-- A map that is injective on `p` and leads from `p` to `q`. -/
theorem share_inj {p q : X → Prop} (f : X → X) (hf : ∀ x, p x → q (f x)) (hi : ∀ x y, p x → p y → f x = f y → x = y) : share X p ≤ share X q := by
  rw [share_eq, share_eq]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact card_le_card_of_injOn f (fun x hx => mem_filter.2 ⟨mem_univ _, hf x (mem_filter.1 hx).2⟩) fun x hx y hy => hi x y (mem_filter.1 hx).2 (mem_filter.1 hy).2
theorem share_mono {p q : X → Prop} (h : ∀ x, p x → q x) : share X p ≤ share X q := share_inj id h fun _ _ _ _ e => e
theorem share_false {p : X → Prop} (h : ∀ x, ¬ p x) : share X p = 0 := by simp [share_eq, h]
theorem share_true [Nonempty X] {p : X → Prop} (h : ∀ x, p x) : share X p = 1 := by simp [share_eq, h]
theorem share_le_one (p : X → Prop) : share X p ≤ 1 := by
  rw [share_eq]; exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
theorem share_or (p q : X → Prop) : share X (fun x => p x ∨ q x) ≤ share X p + share X q := by
  simp only [share_eq, ← add_div]
  gcongr
  rw [filter_or]; exact_mod_cast card_union_le _ _
theorem share_not [Nonempty X] (p : X → Prop) : share X (fun x => ¬ p x) = 1 - share X p := by
  have h : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have e : (#(univ.filter p) : ℝ) + #(univ.filter fun x => ¬ p x) = Fintype.card X := by exact_mod_cast card_filter_add_card_filter_not p
  simp only [share_eq]; field_simp; convert eq_sub_of_add_eq' e
theorem share_sum_le {ι : Type} (l : Finset ι) (p : ι → X → Prop) : share X (fun x => ∃ y ∈ l, p y x) ≤ ∑ y ∈ l, share X (p y) := by
  induction l using Finset.induction_on with
  | empty => simp [share_false]
  | insert a l ha ih =>
    rw [sum_insert ha]
    exact (share_congr fun x => by simp).le.trans ((share_or (p a) fun x => ∃ y ∈ l, p y x).trans (by linarith))
theorem share_exists {X Y : Type} [Fintype X] (l : Finset Y) (p : Y → X → Prop) {e : ℝ} (h : ∀ y ∈ l, share X (p y) ≤ e) :
    share X (fun x => ∃ y ∈ l, p y x) ≤ #l * e := by
  refine (share_sum_le l p).trans ?_
  simpa using sum_le_card_nsmul l _ e h
/-- Parts by the value of a function do not overlap. -/
theorem sum_share_le {ι : Type} (l : Finset ι) (p : X → Prop) (s : X → ι) : ∑ o ∈ l, share X (fun x => p x ∧ s x = o) ≤ share X p := by
  simp only [share_eq, ← sum_div]
  gcongr
  have := sum_card_fiberwise_eq_card_filter (univ.filter p) l s
  simp only [filter_filter] at this
  have h2 : #(univ.filter fun x => p x ∧ s x ∈ l) ≤ #(univ.filter p) := card_le_card fun x => by simp +contextual
  have h3 : ∑ o ∈ l, #(univ.filter fun x => p x ∧ s x = o) ≤ #(univ.filter p) := by
    refine le_trans (le_of_eq ?_) h2; convert this
  exact_mod_cast h3
/-- A comparison part by part. -/
theorem share_parts {ι : Type} {p : X → Prop} {q : Y → Prop} (s : X → ι) (s' : Y → ι)
    (h : ∀ o, share X (fun x => p x ∧ s x = o) ≤ share Y fun y => q y ∧ s' y = o) : share X p ≤ share Y q :=
  calc share X p ≤ share X fun x => ∃ o ∈ univ.image s, p x ∧ s x = o := share_mono fun x hx => ⟨s x, by simp, hx, rfl⟩
    _ ≤ _ := share_sum_le _ _
    _ ≤ ∑ o ∈ univ.image s, share Y fun y => q y ∧ s' y = o := sum_le_sum fun o _ => h o
    _ ≤ _ := sum_share_le _ _ _
theorem share_onto {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] (f : X →+ Y) (hf : Surjective f) (y : Y) (p : Y → Prop) :
    share X (fun x => p (y + f x)) = share Y p := by
  have key (p : Y → Prop) : #(univ.filter fun x => p (y + f x)) = #(univ.filter p) * #(univ.filter fun x => f x = 0) := by
    rw [card_eq_sum_card_fiberwise (f := fun x => y + f x) (t := univ.filter p) (fun x hx => by simpa using hx), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    rw [← AddMonoidHom.card_fiber_eq_of_mem_range f (hf.range_eq ▸ Set.mem_univ (-y + z)) (hf.range_eq ▸ Set.mem_univ 0)]
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    constructor
    · rintro ⟨_, rfl⟩; simp
    · intro e; simp [e, hz]
  have all := key fun _ => True
  simp only [filter_true, card_univ] at all
  have h0 : (#(univ.filter fun x => f x = 0) : ℝ) ≠ 0 := by
    have : (0 : X) ∈ univ.filter fun x => f x = 0 := by simp
    exact_mod_cast (card_pos.2 ⟨0, this⟩).ne'
  rw [share_eq, share_eq, all]
  have := key p
  rw [show #(univ.filter fun x => p (y + f x)) = _ from this]
  push_cast; rw [mul_div_mul_right _ _ h0]
theorem share_onto' {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] (f : X →+ Y) (hf : Surjective f) (p : Y → Prop) :
    share X (fun x => p (f x)) = share Y p := by simpa using share_onto f hf 0 p
/-- The share of pairs is the mean of the shares of the second part. -/
theorem share_prod (p : X × Y → Prop) : share (X × Y) p = (∑ x, share Y fun y => p (x, y)) / Fintype.card X := by
  simp only [share_eq, card_filter, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]
  push_cast; rw [div_div, mul_comm]
theorem share_swap (p : X × Y → Prop) : share (X × Y) p = share (Y × X) fun z => p z.swap := by
  simp only [share, Fintype.card_prod, mul_comm (Fintype.card X)]
  rw [Nat.card_congr ((Equiv.prodComm Y X).subtypeEquiv (p := fun z => p z.swap) (q := p) fun _ => Iff.rfl)]
/-- Maps that keep `P` and are injective on it, such that from each point of `P` few of them lead into `E`. -/
theorem share_orbit [Nonempty Y] (P E : X → Prop) (φ : Y → X → X) (hEP : ∀ x, E x → P x) (keep : ∀ s x, P x → P (φ s x))
    (hi : ∀ s x y, P x → P y → φ s x = φ s y → x = y) {e : ℝ} (he : 0 ≤ e) (rare : ∀ x, P x → share Y (fun s => E (φ s x)) ≤ e) : share X E ≤ e := by
  have one (s : Y) : share X E ≤ share X fun x => P x ∧ E (φ s x) := by
    have onto : Surjective fun x : {x // P x} => (⟨φ s x, keep s x x.2⟩ : {x // P x}) :=
      Finite.surjective_of_injective fun x y h => Subtype.ext (hi s x y x.2 y.2 (congrArg Subtype.val h))
    choose g hg using onto
    have hg' (x) (h : P x) : φ s (g ⟨x, h⟩) = x := congrArg Subtype.val (hg ⟨x, h⟩)
    refine share_inj (fun x => if h : P x then g ⟨x, h⟩ else x) (fun x hx => ?_) fun x y hx hy h => ?_
    · simp only [dif_pos (hEP x hx), hg']; exact ⟨(g _).2, hx⟩
    · simp only [dif_pos (hEP x hx), dif_pos (hEP y hy)] at h
      rw [← hg' x (hEP x hx), h, hg']
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  calc share X E ≤ share (Y × X) fun z => P z.2 ∧ E (φ z.1 z.2) := by
        rw [share_prod, le_div_iff₀ hY, mul_comm]
        simpa using card_nsmul_le_sum univ _ _ fun s _ => one s
    _ = (∑ x, share Y fun s => P x ∧ E (φ s x)) / Fintype.card X := by rw [share_swap, share_prod]; rfl
    _ ≤ e := by
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) he ?_
        rw [mul_comm]
        refine (sum_le_card_nsmul univ _ e fun x _ => ?_).trans (by simp)
        by_cases h : P x
        · exact (share_mono fun s hs => hs.2).trans (rare x h)
        · exact (share_false fun s hs => h hs.1).le.trans he

end KeyMoves
