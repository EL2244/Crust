import Indifferentiability.Tree
/-! The maps of one string into the ideal world. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt)

theorem swp_kid_col {B : Type} [Fintype B] {par : B → Option B} (w : WF par) {b e : B} (h : par b = some e) (b' : B) :
    swp par b' b = (if b' = b then 1 else 0) + (((√(kids par e).card)⁻¹ : ℝ) : ℂ) * ((if b' = e then 1 else 0) - swp par b' e) := by
  have n : (kids par e).Nonempty := ⟨b, mem_kids.2 h⟩
  have be : b ≠ e := fun c => by have := w b e h; rw [← c, h] at this; cases this
  rw [swp_root w n, swp, of_apply, sum_eq_single e (fun e' _ ne => ?_) (by simp), if_pos n]
  · simp only [dif, mem_kids, h, if_neg be, if_true]; split_ifs <;> push_cast <;> ring
  split_ifs with k
  · obtain ⟨x, hx⟩ := k
    have a : b ≠ e' := fun c => by have := w x e' (mem_kids.1 hx); rw [← c, h] at this; cases this
    have a' : par b ≠ some e' := fun c => ne (Option.some.inj (c.symm.trans h))
    simp [dif, mem_kids, a, a']
  · rfl
theorem swp_swp_mul {B B' : Type} [Fintype B] {par : B → Option B} (w : WF par) (M : Matrix B B' ℂ) : swp par * (swp par * M) = M := by
  ext i j; exact congrFun (swp_swp w fun b => M b j) i
theorem sqrt_one_div (n : ℕ) : √(1 / n : ℝ) = (√n)⁻¹ := by rw [one_div, Real.sqrt_inv]

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
/-- F_w and the registers K_{w,ρ}; none is the extra vector. -/
abbrev Cell (R C : Type) := Option (R × (R → Option C))
abbrev Ideal (R C : Type) (ℓ : ℕ) := OTab R C × (Str R ℓ → Cell R C)
def io (g : Option (R × C)) : Cell R C := g.map fun y => (y.1, Function.update (fun _ => none) y.1 (some y.2))
/-- The compression of K_{w,F(w)} that leaves out κ. -/
def parC (κ : Option C) (i : Cell R C) : Option (Cell R C) :=
  i.bind fun e => (e.2 e.1).bind fun κ' => if some κ' = κ then none else some (some (e.1, Function.update e.2 e.1 none))
def ι₀ : Matrix (Cell R C) (Option (R × C)) ℂ := pk fun g => some (io g)
def U₀ : Matrix (Cell R C) (Option (R × C)) ℂ := swp (parC none) * ι₀
def U₁ : Matrix (Cell R C) (Option (R × C)) ℂ := U₀ * swp fun g => g.map fun _ => none
variable {κ : Option C} {i e : Cell R C} {g : Option (R × C)}
theorem parC_iff : parC κ i = some e ↔
    ∃ ρ k κ', i = some (ρ, k) ∧ k ρ = some κ' ∧ some κ' ≠ κ ∧ e = some (ρ, Function.update k ρ none) := by
  rcases i with _ | ⟨ρ, k⟩
  · simp [parC]
  rcases h : k ρ with _ | κ'
  · simp [parC, h]
  simp only [parC, Option.bind_some, h]
  refine ⟨fun a => ?_, ?_⟩
  · split_ifs at a with c
    exact ⟨ρ, k, κ', rfl, h, c, (Option.some.inj a).symm⟩
  · rintro ⟨_, _, _, ⟨⟩, a, b, rfl⟩
    rw [h] at a; cases a; rw [if_neg b]
theorem parC_wf (κ : Option C) : WF (parC κ : Cell R C → _) := fun b e h => by
  obtain ⟨ρ, k, κ', -, -, -, rfl⟩ := parC_iff.1 h
  simp [parC]
theorem parC_kids {ρ : R} {k : R → Option C} (h : k ρ = none) (κ : Option C) : kids (parC κ) (some (ρ, k))
    = (univ.filter fun κ' => some κ' ≠ κ).image fun κ' => some (ρ, Function.update k ρ (some κ')) := by
  ext b
  simp only [mem_kids, parC_iff, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨ρ, k', κ', rfl, a, c, ⟨⟩⟩
    exact ⟨κ', c, by rw [Function.update_idem, ← a, Function.update_eq_self]⟩
  · rintro ⟨κ', c, rfl⟩
    exact ⟨ρ, _, κ', rfl, by simp, c, by rw [Function.update_idem, ← h, Function.update_eq_self]⟩
theorem parC_card {ρ : R} {k : R → Option C} (h : k ρ = none) (κ : Option C) :
    (kids (parC κ) (some (ρ, k))).card = (univ.filter fun κ' => some κ' ≠ κ).card := by
  rw [parC_kids h, card_image_of_injective _ fun a b c => by simpa using congrFun (Prod.ext_iff.1 (Option.some.inj c)).2 ρ]
theorem parC_full (h : parC none i = some e) : (kids (parC none) e).card = Fintype.card C := by
  obtain ⟨ρ, k, κ', -, -, -, rfl⟩ := parC_iff.1 h
  rw [parC_card (by simp)]; simp
theorem io_inj : Function.Injective (io : Option (R × C) → _) := Option.map_injective fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 (by have := congrFun h2 a.1; simp only at h1; simpa [← h1] using this)
theorem par_io (y : R × C) : parC none (io (some y)) = some (some (y.1, fun _ => none)) :=
  parC_iff.2 ⟨_, _, y.2, rfl, by simp, by simp, by simp⟩
theorem parO_wf : WF fun g : Option (R × C) => g.map fun _ => none := fun b e h => by
  cases b <;> cases h; rfl
theorem parO_kids : kids (fun g : Option (R × C) => g.map fun _ => none) none = univ.image some := by
  ext b; cases b <;> simp [mem_kids]
theorem parO_card : (kids (fun g : Option (R × C) => g.map fun _ => none) none).card = Fintype.card (R × C) := by
  rw [parO_kids, card_image_of_injective _ (Option.some_injective _), card_univ]
theorem ι_ap : ι₀ i g = if io g = i then 1 else 0 := by simp [ι₀, pk]
theorem U₀_ap : U₀ i g = swp (parC none) i (io g) := mul_pk _ _ _ _
theorem ι_gram : Gram (fun _ => True) (ι₀ : Matrix (Cell R C) _ ℂ) := pk_gram fun _ _ _ _ h => io_inj h
theorem U₀_gram : Gram (fun _ => True) (U₀ : Matrix (Cell R C) _ ℂ) := (swp_gram (parC_wf _)).mul (fun _ _ _ _ => trivial) ι_gram
theorem U₁_gram : Gram (fun _ => True) (U₁ : Matrix (Cell R C) _ ℂ) := U₀_gram.mul (fun _ _ _ _ => trivial) (swp_gram parO_wf)
theorem U₀_none : U₀ i none = if i = none then 1 else 0 := by
  rw [U₀_ap]; convert swp_fix (par := (parC none : Cell R C → _)) (e := none) rfl
    (fun b h => by obtain ⟨_, _, _, -, -, -, ⟨⟩⟩ := parC_iff.1 h) i
  rfl
theorem U₁_none : U₁ i none = if ∃ ρ, i = some (ρ, fun _ => none) then (((√(Fintype.card R))⁻¹ : ℝ) : ℂ) else 0 := by
  have c0 : (0 : ℝ) < √(Fintype.card C) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have k : ∀ ρ : R, ∑ κ : C, swp (parC none) i (io (some (ρ, κ))) = if i = some (ρ, fun _ => none) then (√(Fintype.card C) : ℂ) else 0 := fun ρ => by
    have n : (kids (parC none) (some (ρ, fun _ => (none : Option C)))).Nonempty := ⟨_, mem_kids.2 (par_io (ρ, 0))⟩
    have := congrFun (congrFun (swp_swp_mul (parC_wf none) (of fun a b : Cell R C => if a = b then (1 : ℂ) else 0)) i) (some (ρ, fun _ => none))
    simp only [mul_apply, of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, swp_root (parC_wf none) n,
      parC_full (par_io (ρ, (0 : C))), ← mem_kids, ← sum_filter, filter_univ_mem] at this
    rw [parC_kids rfl, sum_image fun a _ b _ c => by simpa using congrFun (Prod.ext_iff.1 (Option.some.inj c)).2 ρ, ← sum_mul,
      filter_true_of_mem (by simp)] at this
    refine ((eq_mul_inv_iff_mul_eq₀ (by exact_mod_cast (inv_pos.2 c0).ne')).2 this).trans ?_
    split_ifs <;> simp
  rw [U₁, mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [swp_root parO_wf ⟨some 0, mem_kids.2 rfl⟩, parO_card, Option.map_some, Option.map_none, if_true, reduceCtorEq, if_false,
    mul_zero, zero_add, ← sum_mul, U₀_ap, k]
  split_ifs with c
  · obtain ⟨ρ, rfl⟩ := c
    rw [sum_eq_single ρ (fun _ _ n => if_neg (by simpa using n.symm)) (by simp), if_pos rfl, Fintype.card_prod, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, ← Complex.ofReal_mul, mul_left_comm, mul_inv_cancel₀ c0.ne', mul_one]
  · rw [sum_eq_zero fun ρ _ => if_neg fun a => c ⟨ρ, a⟩, zero_mul]
theorem U₁_some (y : R × C) : U₁ i (some y) = U₀ i (some y) + (((√(Fintype.card (R × C)))⁻¹ : ℝ) : ℂ) * (U₀ i none - U₁ i none) := by
  simp only [U₁, mul_apply (M := U₀), swp_kid_col parO_wf (b := some y) rfl, parO_card, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, mul_left_comm (U₀ i _), ← mul_sum, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, mul_comm (U₀ i none)]
/-- Only K_{w,F(w)} can hold an entry. -/
def Sing (i : Cell R C) : Prop := ∀ ρ k, i = some (ρ, k) → ∀ ρ', ρ' ≠ ρ → k ρ' = none
theorem root_iff : (((parC κ i).getD i).map (·.1) = i.map (·.1)) ∧ (Sing ((parC κ i).getD i) ↔ Sing i) := by
  rcases h : parC κ i with _ | e
  · simp
  obtain ⟨ρ, k, κ', rfl, -, -, rfl⟩ := parC_iff.1 h
  refine ⟨rfl, ⟨?_, ?_⟩⟩ <;> rintro a _ _ ⟨⟩ ρ' n <;> simpa [n] using a _ _ rfl ρ' n
theorem io_sing : Sing (io g) := by
  rcases g with _ | y
  · rintro _ _ ⟨⟩
  · rintro _ _ ⟨⟩ ρ' n; simp [n]
theorem U₀_nz (h : U₀ i g ≠ 0) : i.map (·.1) = g.map (·.1) ∧ Sing i := by
  have := swp_nz (parC_wf none) (U₀_ap.symm.trans_ne h)
  refine ⟨(root_iff.1.symm.trans ((congrArg _ this).trans root_iff.1)).trans (by cases g <;> rfl), root_iff.2.1 (this ▸ root_iff.2.2 io_sing)⟩
theorem U₁_nz (h : U₁ i g ≠ 0) : Sing i := by
  obtain ⟨x, -, k⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (U₀_nz (left_ne_zero_of_mul k)).2
theorem ι_U₁ (y : R × C) : ∑ c, star (ι₀ c (some y)) * U₁ c none = 0 := sum_eq_zero fun c _ => by
  rw [ι_ap, U₁_none]
  split_ifs with a b
  · obtain ⟨ρ, b⟩ := b
    have := congrFun (Prod.ext_iff.1 (Option.some.inj (a.trans b))).2 y.1
    simp at this
  all_goals simp
variable {κ : C} {x : Option (R × C) → ℂ}
def Val (κ : C) (g : Option (R × C)) : Prop := ∃ ρ, g = some (ρ, κ)
def ValC (κ : C) (c : Cell R C) : Prop := ∃ ρ, c = io (some (ρ, κ))
/-- Lemma 19(1). -/
theorem U₀_ι (o : On (Val κ) x) : nm (U₀ *ᵥ x - ι₀ *ᵥ x) ≤ √2 * (√(Fintype.card C))⁻¹ * nm x := by
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  rw [U₀, ← mulVec_mulVec, ← sqrt_one_div, ← Real.sqrt_mul two_pos.le, ← ι_gram.nm (v := x) fun _ _ => trivial]
  refine swp_thin (S := ValC κ) (parC_wf _) (by positivity) ?_ (fun e => ?_) fun c z => ?_
  · rintro b _ h ⟨ρ, rfl⟩
    have := parC_wf _ _ _ h; rw [par_io] at this; cases this
  · rcases ((kids (parC none) e).filter (ValC κ)).eq_empty_or_nonempty with z | ⟨b, hb⟩
    · rw [z, card_empty, Nat.cast_zero]; positivity
    rw [parC_full (mem_kids.1 (mem_filter.1 hb).1), one_div_mul_cancel c0.ne', Nat.cast_le_one, card_le_one]
    intro a ha b hb
    obtain ⟨a1, ρ, rfl⟩ := mem_filter.1 ha
    obtain ⟨b1, ρ', rfl⟩ := mem_filter.1 hb
    have := (mem_kids.1 a1).trans (mem_kids.1 b1).symm
    rw [par_io, par_io] at this
    obtain rfl : ρ = ρ' := by simpa using this
    rfl
  · obtain ⟨g, a, b⟩ := mv_nz z
    obtain ⟨ρ, rfl⟩ := o g b
    exact ⟨ρ, (Option.some.inj (pk_nz a)).symm⟩
theorem U₁_ι (o : On (Val κ) x) : nm (U₁ *ᵥ x - ι₀ *ᵥ x) ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * nm x := by
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have := swp_thin (σ := 1 / Fintype.card C) parO_wf (by positivity) (fun b e h ⟨ρ, c⟩ => by
    have := parO_wf _ _ h; rw [c] at this; cases this) (fun e => by
    cases e
    · rw [parO_card, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_assoc, mul_one_div_cancel c0.ne', mul_one, Nat.cast_le, ← card_univ]
      exact (card_le_card fun b hb => by obtain ⟨ρ, rfl⟩ := (mem_filter.1 hb).2; exact mem_image_of_mem _ (mem_univ ρ)).trans
        (card_image_le (f := fun ρ => some (ρ, κ)))
    · rw [show kids _ _ = ∅ from eq_empty_of_forall_notMem fun b h => by cases b <;> cases mem_kids.1 h]; simp) o
  rw [Real.sqrt_mul two_pos.le, sqrt_one_div, ← U₀_gram.nm fun _ _ => trivial, mulVec_sub, mulVec_mulVec] at this
  linarith [nm_tri (U₁ *ᵥ x) (U₀ *ᵥ x) (ι₀ *ᵥ x), U₀_ι o, show nm (U₁ *ᵥ x - U₀ *ᵥ x) ≤ _ from this]
/-- The cell has the entry κ under some ρ with El ρ. -/
def Has (El : R → Prop) (κ : C) (c : Cell R C) : Prop := ∃ ρ, El ρ ∧ (c.bind fun c => c.2 ρ) = some κ
variable {El : R → Prop}
theorem has_io : Has El κ (io g) ↔ ∃ ρ, El ρ ∧ g = some (ρ, κ) := by
  rcases g with _ | ⟨ρ, k⟩
  · simp [Has, io]
  refine exists_congr fun ρ' => and_congr_right fun _ => ?_
  by_cases c : ρ' = ρ <;> simp [io, c, Ne.symm]
/-- Lemma 19(2). -/
theorem U₀_leak (o : On (fun g => g ≠ none ∧ ¬ Has El κ (io g)) x) : nm (cut (Has El κ) (U₀ *ᵥ x)) ≤ (√(Fintype.card C))⁻¹ * nm x := by
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  rw [U₀, ← mulVec_mulVec, ← sqrt_one_div, ← ι_gram.nm (v := x) fun _ _ => trivial]
  refine swp_leak (S := fun c => (∃ y, c = io (some y)) ∧ ¬ Has El κ c) (parC_wf _) (by positivity) ?_ (fun _ h => h.2) ?_ fun c z => ?_
  · rintro b _ h ⟨⟨y, rfl⟩, -⟩
    have := parC_wf _ _ _ h; rw [par_io] at this; cases this
  · rintro _ e ⟨⟨y, rfl⟩, -⟩ h
    rw [parC_full h, one_div_mul_cancel c0.ne', Nat.cast_le_one, card_le_one]
    rw [par_io] at h; cases h
    refine ⟨by simp [Has], fun a ha b hb => ?_⟩
    rw [parC_kids rfl] at ha hb
    obtain ⟨a1, a2⟩ := mem_filter.1 ha
    obtain ⟨b1, b2⟩ := mem_filter.1 hb
    obtain ⟨k, -, rfl⟩ := mem_image.1 a1
    obtain ⟨k', -, rfl⟩ := mem_image.1 b1
    obtain ⟨_, -, ⟨⟩⟩ := (has_io (g := some (y.1, k))).1 a2
    obtain ⟨_, -, ⟨⟩⟩ := (has_io (g := some (y.1, k'))).1 b2
    rfl
  · obtain ⟨g, a, b⟩ := mv_nz z
    obtain rfl := Option.some.inj (pk_nz a)
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 (o g b).1
    exact ⟨⟨y, rfl⟩, (o _ b).2⟩
theorem has_none (h : Has El κ i) : U₀ i none = 0 ∧ U₁ i none = 0 := by
  obtain ⟨ρ, -, h⟩ := h
  rw [U₀_none, U₁_none, if_neg (by rintro rfl; cases h), if_neg (by rintro ⟨_, rfl⟩; cases h), and_self]
theorem U₁_leak (o : On (fun g => g ≠ none ∧ ¬ Has El κ (io g)) x) : nm (cut (Has El κ) (U₁ *ᵥ x)) ≤ (√(Fintype.card C))⁻¹ * nm x := by
  refine le_of_eq_of_le (congrArg nm (funext fun c => if_ctx_congr Iff.rfl (fun h => sum_congr rfl fun g _ => ?_) fun _ => rfl)) (U₀_leak o)
  beta_reduce
  rcases g with _ | y
  · rw [(has_none h).1, (has_none h).2]
  · rw [U₁_some, (has_none h).1, (has_none h).2]; simp

end SpongeIndiff
