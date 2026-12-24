import Chains.Tree
import Indifferentiability.Tensor
/-! The isometry to the ideal world, and the search for a node. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
/-- The register K_w of an inner string or F_w of an input; none is the extra vector. -/
abbrev Cell (R C : Type) := Option (Option (R × C))
abbrev Ideal (c : Chain M X C) (R : Type) := DB X R C × (c.Str → Cell R C)
def io (g : Option (R × C)) : Cell R C := g.map some
def parC (κ : Option C) (i : Cell R C) : Option (Cell R C) := i.bind fun k => k.bind fun y => if some y.2 = κ then none else some (some none)
def ι₀ : Matrix (Cell R C) (Option (R × C)) ℂ := pk fun g => some (io g)
def U₀ (w : c.Str) : Matrix (Cell R C) (Option (R × C)) ℂ := if c.input w.1 then ι₀ else swp (parC none) * ι₀
def U₁ (w : c.Str) : Matrix (Cell R C) (Option (R × C)) ℂ := U₀ w * swp fun g => g.map fun _ => none
def ty (ov : c.Str → Option Bool) (g : GTab c R) (w : c.Str) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  (ov w).elim (if Internal g w then U₀ w else U₁ w) fun b => if b then ι₀ else U₀ w
def TT (ov : c.Str → Option Bool) : Matrix (c.Str → Cell R C) (GTab c R) ℂ := of fun i g => ∏ w, ty ov g w (i w) (g w)
def TG (ov : c.Str → Option Bool) : Matrix (Ideal c R) (DB X R C × GTab c R) ℂ := bk fun _ => TT ov
def T (ov : c.Str → Option Bool) : Matrix (Ideal c R) (DB X R C) ℂ := TG ov * pk fun D => some (unf c D)
def parK (w : c.Str) (κ : Option C) (i : c.Str → Cell R C) : Option (c.Str → Cell R C) := (parC κ (i w)).map (Function.update i w)
def Kof (i : c.Str → Cell R C) : c.Inn → Option (R × C) := fun v => (i v.1).join
/-- The match, or none when no search is made. -/
def found (K : c.Inn → Option (R × C)) (q : Option X) : Option c.Inn := q.bind fun x => if ∃ w : c.Str, Starts x w then none else hit K x
def hitD (q : Option X) (D : DB X R C) : Option c.Inn := found (fun v => (unf c D).2 v.1) q
def ovA (α : Option c.Inn) : c.Str → Option Bool := fun w => if α.map (·.1) = some w then some true else none
def Tt (ov : Option c.Inn → c.Str → Option Bool) (q : Option X) : Matrix (Ideal c R) (DB X R C) ℂ :=
  of fun i D => if found (Kof i.2) q = hitD q D then T (ov (hitD q D)) i D else 0
section cells
variable {κ : Option C} {i e : Cell R C} {g : Option (R × C)} {w : c.Str}
/-- U and U' at an inner string. -/
def V₀ : Matrix (Cell R C) (Option (R × C)) ℂ := swp (parC none) * ι₀
def V₁ : Matrix (Cell R C) (Option (R × C)) ℂ := V₀ * swp fun g => g.map fun _ => none
theorem U_inn (n : ¬ c.input w.1) : (U₀ w : Matrix (Cell R C) _ ℂ) = V₀ ∧ (U₁ w : Matrix (Cell R C) _ ℂ) = V₁ := by
  rw [U₁, U₀, if_neg n]; exact ⟨rfl, rfl⟩
theorem parC_iff : parC κ i = some e ↔ ∃ y, i = some (some y) ∧ some y.2 ≠ κ ∧ e = some none := by
  rcases i with _ | _ | y <;> simp [parC, eq_comm]
theorem parC_wf (κ : Option C) : WF (parC κ : Cell R C → _) := fun b e h => by
  obtain ⟨y, -, -, rfl⟩ := parC_iff.1 h; rfl
theorem parC_kids (κ : Option C) : kids (parC κ : Cell R C → _) (some none) = (univ.filter fun y : R × C => some y.2 ≠ κ).image fun y => some (some y) := by
  ext b; simp only [mem_kids, parC_iff, mem_image, mem_filter, mem_univ, true_and, and_true]
  exact exists_congr fun y => ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
theorem ss_inj : Function.Injective fun y : R × C => (some (some y) : Cell R C) := fun _ _ h => by simpa using h
theorem parC_full : (kids (parC none : Cell R C → _) (some none)).card = Fintype.card (R × C) := by
  rw [parC_kids, card_image_of_injective _ ss_inj]; simp
theorem io_inj : Function.Injective (io : Option (R × C) → _) := Option.map_injective (Option.some_injective _)
theorem par_io (y : R × C) : parC none (io (some y)) = some (some none) := parC_iff.2 ⟨y, rfl, by simp, rfl⟩
theorem ι_ap : ι₀ i g = if io g = i then 1 else 0 := by simp [ι₀, pk]
theorem V₀_ap : V₀ i g = swp (parC none) i (io g) := mul_pk _ _ _ _
theorem ι_gram : Gram (fun _ => True) (ι₀ : Matrix (Cell R C) _ ℂ) := pk_gram fun _ _ _ _ h => io_inj h
theorem V₀_gram : Gram (fun _ => True) (V₀ : Matrix (Cell R C) _ ℂ) := (swp_gram (parC_wf _)).mul (fun _ _ _ _ => trivial) ι_gram
theorem U₀_gram (w : c.Str) : Gram (fun _ => True) (U₀ w : Matrix (Cell R C) _ ℂ) := by
  unfold U₀; split_ifs; exacts [ι_gram, V₀_gram]
theorem U₁_gram (w : c.Str) : Gram (fun _ => True) (U₁ w : Matrix (Cell R C) _ ℂ) := (U₀_gram w).mul (fun _ _ _ _ => trivial) (swp_gram parO_wf)
theorem V₀_none : V₀ i none = if i = none then 1 else 0 := by
  rw [V₀_ap]; convert swp_fix (par := (parC none : Cell R C → _)) (e := none) rfl
    (fun b h => by obtain ⟨_, -, -, ⟨⟩⟩ := parC_iff.1 h) i
  rfl
theorem mul_root (U : Matrix (Cell R C) (Option (R × C)) ℂ) : (U * swp (fun g : Option (R × C) => g.map fun _ => none) : Matrix _ _ ℂ) i none
    = (∑ y, U i (some y)) * (((√(Fintype.card (R × C)))⁻¹ : ℝ) : ℂ) := by
  rw [mul_apply, Fintype.sum_option]
  simp only [swp_root parO_wf ⟨some 0, mem_kids.2 rfl⟩, parO_card, Option.map_some, Option.map_none, if_true, reduceCtorEq, if_false,
    mul_zero, zero_add, ← sum_mul]
theorem V₁_none : V₁ i none = if i = some none then 1 else 0 := by
  have n : (kids (parC none : Cell R C → _) (some none)).Nonempty := ⟨_, mem_kids.2 (par_io 0)⟩
  have := congrFun (congrFun (swp_swp_mul (parC_wf none) (of fun a b : Cell R C => if a = b then (1 : ℂ) else 0)) i) (some none)
  simp only [mul_apply, of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, swp_root (parC_wf none) n,
    parC_full, ← mem_kids, ← sum_filter, filter_univ_mem] at this
  rw [parC_kids, sum_image fun a _ b _ c => ss_inj c, ← sum_mul, filter_true_of_mem (by simp)] at this
  rw [V₁, mul_root]; simp only [V₀_ap]; exact this
theorem U₁_input (n : c.input w.1) : U₁ w i none = if ∃ y, i = some (some y) then (((√(Fintype.card (R × C)))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [U₁, U₀, if_pos n, mul_root]
  split_ifs with h
  · obtain ⟨y, rfl⟩ := h; simp [ι_ap, io]
  · rw [sum_eq_zero fun y _ => ι_ap.trans (if_neg fun k => h ⟨y, k.symm⟩), zero_mul]
theorem V₁_some (y : R × C) : V₁ i (some y) = V₀ i (some y) + (((√(Fintype.card (R × C)))⁻¹ : ℝ) : ℂ) * (V₀ i none - V₁ i none) := by
  simp only [V₁, mul_apply (M := V₀), swp_kid_col parO_wf (b := some y) rfl, parO_card, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, mul_left_comm (V₀ i _), ← mul_sum, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, mul_comm (V₀ i none)]
theorem V₀_nz (h : V₀ i g ≠ 0) : i = none ↔ g = none := by
  have := swp_nz (parC_wf none) (V₀_ap.symm.trans_ne h)
  rcases i with _ | _ | y <;> rcases g with _ | y' <;> simp [parC, io] at this ⊢
theorem ι_V₁ (y : R × C) : ∑ c, star (ι₀ c (some y)) * V₁ c none = 0 := sum_eq_zero fun c _ => by
  rw [ι_ap, V₁_none]
  split_ifs with a b
  · cases a.trans b
  all_goals simp
variable {κ : C} {x : Option (R × C) → ℂ}
/-- The cell holds a value with inner part κ. -/
def Has (κ : C) (c : Cell R C) : Prop := ∃ ρ, c = some (some (ρ, κ))
theorem has_io : Has κ (io g) ↔ Val κ g := exists_congr fun ρ => by cases g <;> simp [io]
theorem has_few (e : Cell R C) : (((kids (parC none) e).filter (Has κ)).card : ℝ) ≤ 1 / Fintype.card C * (kids (parC none) e).card := by
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  rcases (kids (parC none) e).eq_empty_or_nonempty with z | ⟨b, hb⟩
  · simp [z]
  obtain ⟨_, -, -, rfl⟩ := parC_iff.1 (mem_kids.1 hb)
  rw [parC_full, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_assoc, mul_one_div_cancel c0.ne', mul_one, Nat.cast_le, ← card_univ]
  exact (card_le_card fun b hb => by obtain ⟨ρ, rfl⟩ := (mem_filter.1 hb).2; exact mem_image_of_mem _ (mem_univ ρ)).trans
    (card_image_le (f := fun ρ => some (some (ρ, κ))))
theorem V₀_ι (o : On (Val κ) x) : nm (V₀ *ᵥ x - ι₀ *ᵥ x) ≤ √2 * (√(Fintype.card C))⁻¹ * nm x := by
  rw [V₀, ← mulVec_mulVec, ← sqrt_one_div, ← Real.sqrt_mul two_pos.le, ← ι_gram.nm (v := x) fun _ _ => trivial]
  refine swp_thin (S := Has κ) (parC_wf _) (by positivity) ?_ has_few fun c z => ?_
  · rintro b _ h ⟨ρ, rfl⟩
    obtain ⟨_, -, -, ⟨⟩⟩ := parC_iff.1 h
  · obtain ⟨g, a, b⟩ := mv_nz z
    exact Option.some.inj (pk_nz a) ▸ has_io.2 (o g b)
theorem V₁_ι (o : On (Val κ) x) : nm (V₁ *ᵥ x - ι₀ *ᵥ x) ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * nm x := by
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have := swp_thin (σ := 1 / Fintype.card C) parO_wf (by positivity) (fun b e h ⟨ρ, c⟩ => by
    have := parO_wf _ _ h; rw [c] at this; cases this) (fun e => by
    cases e
    · rw [parO_card, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_assoc, mul_one_div_cancel c0.ne', mul_one, Nat.cast_le, ← card_univ]
      exact (card_le_card fun b hb => by obtain ⟨ρ, rfl⟩ := (mem_filter.1 hb).2; exact mem_image_of_mem _ (mem_univ ρ)).trans
        (card_image_le (f := fun ρ => some (ρ, κ)))
    · rw [show kids _ _ = ∅ from eq_empty_of_forall_notMem fun b h => by cases b <;> cases mem_kids.1 h]; simp) o
  rw [Real.sqrt_mul two_pos.le, sqrt_one_div, ← V₀_gram.nm fun _ _ => trivial, mulVec_sub, mulVec_mulVec] at this
  linarith [nm_tri (V₁ *ᵥ x) (V₀ *ᵥ x) (ι₀ *ᵥ x), V₀_ι o, show nm (V₁ *ᵥ x - V₀ *ᵥ x) ≤ _ from this]
theorem V₀_leak (o : On (fun g => g ≠ none ∧ ¬ Val κ g) x) : nm (cut (Has κ) (V₀ *ᵥ x)) ≤ (√(Fintype.card C))⁻¹ * nm x := by
  rw [V₀, ← mulVec_mulVec, ← sqrt_one_div, ← ι_gram.nm (v := x) fun _ _ => trivial]
  refine swp_leak (S := fun c => (∃ y, c = some (some y)) ∧ ¬ Has κ c) (parC_wf _) (by positivity) ?_ (fun _ h => h.2) ?_ fun c z => ?_
  · rintro b _ h ⟨⟨y, rfl⟩, -⟩
    obtain ⟨_, -, -, ⟨⟩⟩ := parC_iff.1 h
  · intro _ e _ h
    refine ⟨?_, has_few e⟩
    obtain ⟨_, -, -, rfl⟩ := parC_iff.1 h; simp [Has]
  · obtain ⟨g, a, b⟩ := mv_nz z
    obtain rfl := Option.some.inj (pk_nz a)
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 (o g b).1
    exact ⟨⟨y, rfl⟩, mt has_io.1 (o _ b).2⟩
theorem has_none (h : Has κ i) : V₀ i none = 0 ∧ V₁ i none = 0 := by
  obtain ⟨ρ, rfl⟩ := h; simp [V₀_none, V₁_none]
theorem V₁_leak (o : On (fun g => g ≠ none ∧ ¬ Val κ g) x) : nm (cut (Has κ) (V₁ *ᵥ x)) ≤ (√(Fintype.card C))⁻¹ * nm x := by
  refine le_of_eq_of_le (congrArg nm (funext fun c => if_ctx_congr Iff.rfl (fun h => sum_congr rfl fun g _ => ?_) fun _ => rfl)) (V₀_leak o)
  beta_reduce
  rcases g with _ | y
  · rw [(has_none h).1, (has_none h).2]
  · rw [V₁_some, (has_none h).1, (has_none h).2]; simp
end cells
variable {ov : c.Str → Option Bool} {w : c.Str} {t : ℕ} {g : GTab c R}
abbrev upC (w v : c.Str) : Prop := w.1.tail = v.1
theorem upC_rank : Ranked (upC : c.Str → _) := ⟨(·.1.length), fun w v h => by
  have : w.1 ≠ [] := fun e => c.ne (e ▸ w.2)
  have := List.length_pos_iff.2 this
  show v.1.length < w.1.length
  rw [← show w.1.tail = v.1 from h, List.length_tail]; omega⟩
def ty' (ov : c.Str → Option Bool) (w : c.Str) (p : Prop) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  (ov w).elim (if p then U₀ w else U₁ w) fun b => if b then ι₀ else U₀ w
theorem TT_tn (ov : c.Str → Option Bool) : (TT ov : Matrix _ (GTab c R) ℂ) = tn upC (ty' ov) := rfl
theorem ty'_gram (w : c.Str) (p : Prop) : Gram (fun _ => True) (ty' ov w p : Matrix (Cell R C) _ ℂ) := by
  unfold ty'
  rcases ov w with _ | _ | _
  · simp only [Option.elim]; split_ifs; exacts [U₀_gram w, U₁_gram w]
  exacts [U₀_gram w, ι_gram]
theorem parK_wf (w : c.Str) (κ : Option C) : WF (parK w κ : (c.Str → Cell R C) → _) := fun b e h => by
  obtain ⟨c, k, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [parK, parC_wf κ _ _ k]
theorem TT_gram (ov : c.Str → Option Bool) : Gram PC (TT ov : Matrix (c.Str → Cell R C) _ ℂ) := by
  rw [TT_tn]; exact tn_gram (M := ty' ov) upC_rank ty'_gram
theorem T_gram (ov : c.Str → Option Bool) : Gram (fun _ => True) (T ov : Matrix (Ideal c R) _ ℂ) :=
  (bk_gram (T := fun x => PC x.2) fun _ => TT_gram ov).mul (fun D _ _ z => Option.some.inj (pk_nz z) ▸ unf_pc D)
    (pk_gram fun _ _ _ _ => unf_inj)
theorem T_ap (ov : c.Str → Option Bool) (i : Ideal c R) (D : DB X R C) :
    T ov i D = if i.1 = (unf c D).1 then TT ov i.2 (unf c D).2 else 0 := by
  rw [T, mul_pk]; simp only [Option.elim, TG, bk, of_apply]
theorem T_empty (i : Ideal c R) : T (fun _ => none) i (fun _ => none) = if i.1 = (fun _ => none) ∧
    ∀ w, if c.input w.1 then ∃ y, i.2 w = some (some y) else i.2 w = some none
    then (((√(Fintype.card (c.Inp → R × C)))⁻¹ : ℝ) : ℂ) else 0 := by
  have n : ∀ w : c.Str, ¬ Internal (fun _ => none : GTab c R) w := fun w ⟨_, _, h⟩ => h rfl
  have s : ∀ a n : ℕ, √((a ^ n : ℕ) : ℝ) = √a ^ n := fun a n => by
    rw [Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (by positivity), ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_pow]
  have k : ∀ w : c.Str, U₁ w (i.2 w) none = if (if c.input w.1 then ∃ y, i.2 w = some (some y) else i.2 w = some none) then
      (if c.input w.1 then (((√(Fintype.card (R × C)))⁻¹ : ℝ) : ℂ) else 1) else 0 := fun w => by
    by_cases h : c.input w.1
    · simp only [U₁_input h, h, if_true]
    · simp only [(U_inn h).2, V₁_none, h, if_false]
  rw [T_ap, unf_empty, ite_and]
  simp only [TT, ty, of_apply, Option.elim, n, if_false, k]
  refine if_congr Iff.rfl ?_ rfl
  by_cases h : ∀ w : c.Str, if c.input w.1 then ∃ y, i.2 w = some (some y) else i.2 w = some none
  · rw [if_pos h, prod_congr rfl fun w _ => if_pos (h w), ← prod_filter, prod_const, Fintype.card_fun, s,
      show Fintype.card c.Inp = _ from Fintype.card_subtype _]
    push_cast; rw [inv_pow]
  · rw [if_neg h]
    obtain ⟨w, h⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ w) (if_neg h)
theorem TT_at {i : c.Str → Cell R C} (z : TT ov i g ≠ 0) (w : c.Str) : ty ov g w (i w) (g w) ≠ 0 := prod_ne_zero_iff.1 z w (mem_univ w)
theorem TT_iota (h : ov w = some true ∨ ov w = some false ∧ c.input w.1) {i : c.Str → Cell R C} {g : GTab c R} (z : TT ov i g ≠ 0) :
    i w = io (g w) := by
  have := TT_at z w
  rcases h with h | ⟨h, n⟩
  · rw [ty, h] at this; exact (Option.some.inj (pk_nz this)).symm
  · simp only [ty, h, Option.elim, U₀, if_pos n, ite_self] at this; exact (Option.some.inj (pk_nz this)).symm
theorem TT_star (h : ov w = some false) {i : c.Str → Cell R C} {g : GTab c R} (z : TT ov i g ≠ 0) : i w = none ↔ g w = none := by
  by_cases n : c.input w.1
  · rw [TT_iota (Or.inr ⟨h, n⟩) z, io, Option.map_eq_none_iff]
  have := TT_at z w
  rw [ty, h, (U_inn n).1] at this
  exact V₀_nz this
theorem parK_ap (κ : Option C) (i' i : c.Str → Cell R C) :
    swp (parK w κ) i' i = if ∀ u, u ≠ w → i' u = i u then swp (parC κ) (i' w) (i w) else 0 := by
  convert swp_site w (fun _ => parC κ) (fun _ _ => rfl) i' i
  rfl
theorem K_TT (h : ov w = some false) (n : ¬ c.input w.1) :
    swp (parK w (none : Option C)) * TT ov = (TT (Function.update ov w (some true)) : Matrix _ (GTab c R) ℂ) := by
  ext i g
  simp only [mul_apply, parK_ap, ite_mul, zero_mul]
  rw [site_sum w i _ fun _ => Iff.rfl]
  simp only [TT, of_apply, prod_at w, Function.update_self, ← mul_assoc]
  rw [sum_congr rfl fun c _ => congrArg _ (prod_congr rfl (g := fun u => ty (Function.update ov w (some true)) g u (i u) (g u))
    fun u hu => by simp [ty, (mem_erase.1 hu).1]), ← sum_mul, ← mul_apply]
  simp [ty, h, U₀, n, swp_swp_mul (parC_wf _)]
theorem TT_input (n : c.input w.1) : (TT (Function.update ov w (some false)) : Matrix _ (GTab c R) ℂ) = TT (Function.update ov w (some true)) := by
  ext i g
  refine prod_congr rfl fun u _ => ?_
  by_cases e : u = w
  · subst e; simp [ty, U₀, n]
  · simp [ty, e]
theorem TT_G (h : ov w = none) (p : ∀ v : c.Str, w.1.tail = v.1 → ov v ≠ none) :
    (TT (Function.update ov w (some false)) : Matrix (c.Str → Cell R C) _ ℂ) * swp (parG w) = TT ov := by
  ext i g
  have s := fun g' => swp_site w (fun g (x : Option (R × C)) => if Internal g w then none else x.map fun _ => none)
    (fun g x => by simp only [show Internal _ w ↔ Internal g w from internal_upd upC_rank x]) g' g
  simp only [mul_apply, show ∀ g', swp (parG w) g' g = _ from s, mul_ite, mul_zero]
  rw [site_sum w g _ fun _ => forall₂_congr fun _ _ => eq_comm]
  simp only [TT, of_apply, prod_at w, Function.update_self, mul_right_comm _ (∏ u ∈ _, _)]
  rw [sum_congr rfl fun c _ => congrArg _ (prod_congr rfl (g := fun u => ty ov g u (i u) (g u)) fun u hu => by
    have n := (mem_erase.1 hu).1
    by_cases e : w.1.tail = u.1
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (p u e)
      simp [ty, n, hb]
    · simp [ty, n, show Internal _ u ↔ Internal g u from internal_upd' (up := upC) e c]), ← sum_mul]
  congr 1
  by_cases c : Internal g w
  · simp only [ty, h, c, Function.update_self, Option.elim, if_true, fun x => swp_fix (par := fun _ : Option (R × C) => none) rfl
      (fun _ => by simp) x (e := g w)]
    simp
  · simp [ty, h, c, U₁, mul_apply]
theorem parK_kids (κ : Option C) (e : c.Str → Cell R C) : (kids (parK w κ) e).card = (kids (parC κ) (e w)).card := by
  refine card_nbij' (· w) (Function.update e w) (fun b h => ?_) (fun c h => ?_) (fun b h => ?_) fun c _ => by simp
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
    simpa [mem_kids] using a
  · simp only [mem_coe, mem_kids] at h ⊢; simp [parK, h]
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
    simp
theorem K_near (c2 : 2 ≤ Fintype.card C) (w : c.Str) (κ : C) :
    Near (fun _ => True) (swp (parK w (some κ) : (c.Str → Cell R C) → _)) (swp (parK w none)) (1.5 * (√(Fintype.card C))⁻¹) := by
  have c2' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast c2
  intro v o
  have := swp_near (S := fun _ => True) (ζ := 1 / Fintype.card C) (fun b => b) (parK_wf w (some κ)) (parK_wf (R := R) w none)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ h => h) (fun b e _ h => by
      obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨y, a1, -, rfl⟩ := parC_iff.1 a
      rw [parK, parC_iff.2 ⟨y, a1, by simp, rfl⟩]; rfl)
    (fun b e _ _ ⟨b', h⟩ => ⟨e, trivial, rfl, by
      obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 (show parK w _ _ = _ from mem_kids.1 h)
      obtain ⟨y, -, -, rfl⟩ := parC_iff.1 a
      rw [parK_kids, parK_kids, Function.update_self, parC_full, parC_kids, card_image_of_injective _ ss_inj,
        show (univ.filter fun y : R × C => some y.2 ≠ some κ) = univ ×ˢ univ.erase κ by ext; simp, card_product,
        card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        mul_left_comm, sub_mul, one_div_mul_cancel (by linarith)]; simp⟩)
    (by positivity) (one_div_le_one_div_of_le two_pos c2') v o
  rwa [← mulVec_mulVec, ← mulVec_mulVec, pk_one, pk_one, sqrt_one_div] at this
variable {κ : C} {v : GTab c R → ℂ}
/-- The maps of T − T_w on the values with inner part κ. -/
def XM (κ : C) (w : c.Inn) (u : c.Str) (p : Prop) : Matrix (Cell R C) (Option (R × C)) ℂ :=
  if u = w.1 then of fun c x => if Val κ x then ty' (fun _ => none) u p c x - ι₀ c x else 0 else ty' (fun _ => none) u p
theorem XM_orth (w w' : c.Inn) (u : c.Str) (y : R × C) : cip (XM κ w u False) (XM κ w' u False) (some y) none = 0 := by
  have a : ∑ c, star (U₁ u c (some y)) * U₁ u c none = 0 := (U₁_gram u _ _ trivial trivial).trans (if_neg (by simp))
  have n : ¬ Val κ (none : Option (R × C)) := fun ⟨_, h⟩ => nomatch h
  simp only [cip, XM, ty', Option.elim, if_false]
  by_cases c : u = w'.1
  · simp only [c, if_true, of_apply, n, if_false, mul_zero, sum_const_zero]
  rw [if_neg c]
  split_ifs with e
  · by_cases d : Val κ (some y)
    · simp only [of_apply, d, if_true, Matrix.sub_apply, star_sub, sub_mul, sum_sub_distrib, a]
      rw [(U_inn (e ▸ w.2)).2, ι_V₁, sub_zero]
    · simp only [of_apply, d, if_false, star_zero, zero_mul, sum_const_zero]
  · exact a
theorem XM_bound {w : c.Inn} (o : On PC v) : nm (tn upC (XM κ w) *ᵥ v) ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * nm v := by
  refine tn_bound upC_rank (w := w.1) (P := fun _ => True) (by positivity) (fun u p n => by rw [XM, if_neg n]; exact ty'_gram _ _)
    (fun y => by rw [cip_swap, XM_orth, star_zero]) (fun p x _ => ?_) (o.mono fun _ h => ⟨h, trivial⟩)
  have s : On (Val κ) (cut (Val κ) x) := fun b z => by_contra fun n => z (if_neg n)
  rw [show XM κ w w.1 p *ᵥ x = (if p then V₀ else V₁) *ᵥ cut (Val κ) x - ι₀ *ᵥ cut (Val κ) x by
    rw [← sub_mulVec]; ext c
    exact sum_congr rfl fun b _ => by
      simp only [XM, ty', cut, Option.elim, if_true, of_apply, (U_inn w.2).1, (U_inn w.2).2]; split_ifs <;> simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nm_cut (Val κ) x) (by positivity))
  split_ifs
  · have := mul_nonneg (show 0 ≤ √2 * (√(Fintype.card C))⁻¹ by positivity) (nm0 (cut (Val κ) x))
    linarith [V₀_ι s]
  · exact V₁_ι s
theorem TT_leak {u : c.Str} (iu : ¬ c.input u.1) (h : ov u = none) (o : On (fun g => PC g ∧ ¬ Val κ (g u)) v) :
    nm (cut (fun i => Has κ (i u)) (TT ov *ᵥ v)) ≤ (√(Fintype.card C))⁻¹ * nm (cut (· u ≠ none) v) := by
  have z : ∀ p c, Has κ c → ty' ov u p c (none : Option (R × C)) = 0 := fun p c k => by
    simp only [ty', h, Option.elim, (U_inn iu).1, (U_inn iu).2]; split_ifs; exacts [(has_none k).1, (has_none k).2]
  let N : c.Str → Prop → Matrix (Cell R C) (Option (R × C)) ℂ := fun w p =>
    if w = u then of fun c x => if Has κ c then ty' ov u p c x else 0 else ty' ov w p
  rw [show cut (fun i => Has κ (i u)) (TT ov *ᵥ v) = tn upC N *ᵥ cut (· u ≠ none) v by
    ext i
    have e : ∀ g : GTab c R, tn upC N i g = if Has κ (i u) then TT ov i g else 0 := fun g => by
      simp only [TT_tn, tn, of_apply, prod_at u, N, if_true]
      rw [prod_congr rfl fun w hw => by rw [if_neg (mem_erase.1 hw).1]]
      split_ifs <;> simp
    simp only [cut, mulVec, dotProduct, e]
    split_ifs with k
    · refine sum_congr rfl fun g _ => ?_
      split_ifs with n
      · rfl
      · rw [TT_tn, tn, of_apply, prod_at u, not_not.1 n, z _ _ k]; simp
    · simp]
  refine tn_bound upC_rank (w := u) (P := fun x => x ≠ none ∧ ¬ Val κ x) (by positivity)
    (fun w p n => by simp only [N, if_neg n]; exact ty'_gram _ _) (fun y => sum_eq_zero fun c _ => ?_) (fun p x s => ?_)
    ((o.cut _).mono fun g k => ⟨k.1.1, k.2, k.1.2⟩)
  · simp only [N, if_true, of_apply]
    split_ifs with k
    · rw [z _ _ k]; simp
    · simp
  rw [show N u p *ᵥ x = cut (Has κ) (ty' ov u p *ᵥ x) by
    ext c; simp only [N, if_true, cut, mulVec, dotProduct, of_apply]; split_ifs <;> simp]
  simp only [ty', h, Option.elim, (U_inn iu).1, (U_inn iu).2]
  split_ifs; exacts [V₀_leak s, V₁_leak s]
theorem val_kof {i : c.Str → Cell R C} {u : c.Inn} : Val κ (Kof i u) ↔ Has κ (i u.1) :=
  exists_congr fun _ => Option.join_eq_some_iff

section search
variable {El : c.Inn → Prop} {h : (c.Inn → Option (R × C)) → Option c.Inn} (hs : ∀ K e, h K = some e → El e ∧ Val κ (K e))
  (hn : ∀ K e, h K = none → El e → ¬ Val κ (K e))
include hs
theorem search_one (o : On (fun g => PC g ∧ (univ.filter fun w => g w ≠ none).card ≤ t) v) :
    nm (TT (fun _ => none) *ᵥ v - (of fun i g => TT (ovA (h fun w => g w.1)) i g) *ᵥ v) ≤ 2 * √2 * (√(Fintype.card C))⁻¹ * √t * nm v := by
  let l : GTab c R → Finset c.Str × Option c.Inn := fun g => (univ.filter fun w => g w ≠ none, h fun w => g w.1)
  have lv : ∀ g w, (l g).2 = some w → Val κ (g w.1) := fun g w k => (hs _ _ k).2
  have oc : ∀ E w, On (fun g => PC g ∧ l g = (E, some w) ∧ E.card ≤ t) (cut (l · = (E, some w)) v) := fun E w =>
    (o.cut _).mono fun g k => ⟨k.1.1, k.2, by rw [← show (l g).1 = E from congrArg Prod.fst k.2]; exact k.1.2⟩
  have e : TT (fun _ => none) *ᵥ v - (of fun i g => TT (ovA (h fun w => g w.1)) i g) *ᵥ v
      = ∑ E, ∑ w, tn upC (XM κ w) *ᵥ cut (l · = (E, some w)) v := by
    ext i
    simp only [Pi.sub_apply, Finset.sum_apply, mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul, of_apply, cut]
    rw [sum_congr rfl fun E _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_eq_single (l g).1 (fun E _ n => sum_eq_zero fun w _ => by rw [if_neg fun k => n (by rw [k]), mul_zero]) (by simp)]
    rcases k : (l g).2 with _ | w
    · rw [sum_eq_zero fun w _ => by rw [if_neg fun a => (by rw [a] at k; cases k), mul_zero],
        show ovA (h fun w => g w.1) = fun _ => none from funext fun w => if_neg (by rw [show h _ = _ from k]; simp)]
      simp
    rw [sum_eq_single w (fun w' _ n => by rw [if_neg fun a => by rw [a] at k; exact n (Option.some.inj k), mul_zero]) (by simp),
      if_pos (show l g = ((l g).1, some w) from Prod.ext rfl k)]
    have k' : (h fun w => g w.1).map (·.1) = some w.1 := congrArg (Option.map (·.1)) k
    simp only [TT_tn, tn, of_apply, prod_at w.1, XM, if_true, lv g w k, Matrix.sub_apply, sub_mul]
    rw [prod_congr rfl (f := fun u => (if u = w.1 then _ else _ : Matrix _ _ ℂ) (i u) (g u)) fun u hu => by rw [if_neg (mem_erase.1 hu).1],
      prod_congr rfl (f := fun u => ty' (ovA _) u _ (i u) (g u)) (g := fun u => ty' (fun _ => none) u (GInt upC g u) (i u) (g u)) fun u hu => by
        simp only [ty', ovA, k', Option.some.injEq, if_neg (mem_erase.1 hu).1.symm]]
    simp only [ty', ovA, k', if_true, Option.elim]
  rw [e, ← sq_le_sq₀ (nm0 _) (by have := nm0 v; positivity)]
  refine (nm_groups (t := t) _ (fun E E' w w' n => ?_) fun E => ?_).trans ?_
  · rw [cip_mv]
    refine sum_eq_zero fun g _ => sum_eq_zero fun g' _ => by_contra fun z => ?_
    have a := oc _ _ _ (star_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul z)))
    have b := oc _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul z))
    refine right_ne_zero_of_mul z (tn_orth upC_rank a.1 b.1 (fun d => n ?_) fun u y => ⟨XM_orth _ _ _ _, by rw [cip_swap, XM_orth, star_zero]⟩)
    rw [← show (l g).1 = E from congrArg Prod.fst a.2.1, ← show (l g').1 = E' from congrArg Prod.fst b.2.1]
    exact filter_congr fun u _ => not_congr (d u)
  · have k : ∀ w, tn upC (XM κ w) *ᵥ cut (l · = (E, some w)) v ≠ 0 → w.1 ∈ E ∧ E.card ≤ t := fun w z => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 z
      obtain ⟨g, -, z⟩ := mv_nz z
      obtain ⟨-, a, b⟩ := oc _ _ _ z
      obtain ⟨ρ, c⟩ := lv g w (congrArg Prod.snd a)
      exact ⟨by rw [← show (l g).1 = E from congrArg Prod.fst a]; exact mem_filter.2 ⟨mem_univ _, by simp [c]⟩, b⟩
    by_cases c : E.card ≤ t
    · exact (card_le_card_of_injOn (·.1) (fun w z => (k w (mem_filter.1 z).2).1) fun _ _ _ _ => Subtype.ext).trans c
    · rw [filter_false_of_mem fun w _ z => c (k w z).2]; simp
  rw [mul_right_comm _ √t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, mul_pow, ← nm_parts l v, Fintype.sum_prod_type, mul_sum]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun E _ => ?_) (Nat.cast_nonneg _)
  rw [Fintype.sum_option, mul_add, mul_sum]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun w _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (nm0 _) (XM_bound ((oc E w).mono fun _ k => k.1)) 2
include hn
theorem search_point (K : c.Inn → Option (R × C)) (y : Option c.Inn → ℂ) (s : ∀ α, y α ≠ 0 → ∀ e, α = some e → El e ∧ Val κ (K e)) :
    ‖∑ α, if h K = α then 0 else y α‖ ^ 2 ≤ 2 * ∑ α, ∑ u, if α ≠ some u ∧ El u ∧ Val κ (K u) then ‖y α‖ ^ 2 else 0 := by
  set J := univ.filter fun α => h K ≠ α ∧ y α ≠ 0
  set N := univ.filter fun u => El u ∧ Val κ (K u)
  rw [show (∑ α, if h K = α then 0 else y α) = ∑ α ∈ J, y α by
    rw [sum_filter]; exact sum_congr rfl fun α _ => by by_cases a : h K = α <;> by_cases b : y α = 0 <;> simp [a, b]]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [mul_sum, mul_sum]
  refine (sum_le_sum fun α hα => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => by positivity)
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨-, a, b⟩ := mem_filter.1 hα
  have c1 : J.card ≤ N.card := by
    have := card_le_card (s := insert (h K) J) (t := insert none (N.image some)) fun β hβ => by
      rcases β with _ | e
      · simp
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
      rcases mem_insert.1 hβ with d | d
      exacts [hs _ _ d.symm, s _ (mem_filter.1 d).2.2 e rfl]
    rw [card_insert_of_notMem (by simp [J]), card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)] at this
    omega
  obtain ⟨e, he⟩ : ∃ e, h K = some e := Option.ne_none_iff_exists'.1 fun z => by
    rcases α with _ | e
    exacts [a z, hn _ e z (s _ b e rfl).1 (s _ b e rfl).2]
  have c2 : 0 < (univ.filter fun u => α ≠ some u ∧ El u ∧ Val κ (K u)).card := card_pos.2 ⟨e,
    mem_filter.2 ⟨mem_univ _, fun z => a (he.trans z.symm), hs _ _ he⟩⟩
  have c3 : N.card ≤ (univ.filter fun u => α ≠ some u ∧ El u ∧ Val κ (K u)).card + 1 :=
    (card_le_card (t := insert (α.getD e) _) fun u hu => by
      by_cases z : α = some u
      exacts [by simp [z], mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, z, (mem_filter.1 hu).2⟩)]).trans (card_insert_le _ _)
  generalize (univ.filter fun u => α ≠ some u ∧ El u ∧ Val κ (K u)).card = n at c2 c3 ⊢
  exact_mod_cast (by omega)
theorem search_two (o : On (fun g => PC g ∧ (univ.filter fun w => g w ≠ none).card ≤ t ∧
      ∀ (w w' : c.Inn) y y', g w.1 = some y → g w'.1 = some y' → y.2 = y'.2 → w = w') v) :
    nm ((of fun i g => TT (ovA (h fun w => g w.1)) i g) *ᵥ v - (of fun i g =>
      if h (Kof i) = h (fun w => g w.1) then TT (ovA (h fun w => g w.1)) i g else 0) *ᵥ v) ≤ √2 * (√(Fintype.card C))⁻¹ * √t * nm v := by
  let l : GTab c R → Option c.Inn := fun g => h fun w => g w.1
  refine nm_le (by have := nm0 v; positivity) ((sum_le_sum fun i _ => le_trans (le_of_eq ?_)
    (search_point hs hn (Kof i) (fun α => (TT (ovA α) *ᵥ cut (l · = α) v) i) fun α z => ?_)).trans ?_)
  · congr 2
    simp only [Pi.sub_apply, mulVec, dotProduct, ← sum_sub_distrib, of_apply, cut]
    rw [sum_congr rfl (g := fun α => ∑ g, if l g = α then (if h (Kof i) = α then 0 else TT (ovA α) i g * v g) else 0) fun α _ => by
      split_ifs <;> simp, Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _)]
    simp only [l]; split_ifs <;> simp
  · obtain ⟨g, a, b⟩ := mv_nz z
    rintro e rfl
    have := hs _ _ (o.cut _ g b).2
    exact ⟨this.1, val_kof.2 (by rw [TT_iota (Or.inl (if_pos rfl)) a]; exact has_io.2 this.2)⟩
  rw [← mul_sum, Finset.sum_comm, mul_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (Nat.cast_nonneg t), mul_assoc,
    mul_assoc, ← nm_parts l v]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun α _ => ?_
  rw [Finset.sum_comm]
  refine (sum_le_sum (g := fun u : c.Inn => (√(Fintype.card C))⁻¹ ^ 2 * nm (cut (· u.1 ≠ none) (cut (l · = α) v)) ^ 2) fun u _ => ?_).trans ?_
  · by_cases c : α ≠ some u ∧ El u
    swap; · rw [sum_eq_zero fun i _ => if_neg fun k => c ⟨k.1, k.2.1⟩]; positivity
    have := TT_leak (ov := ovA α) (κ := κ) u.2 (if_neg fun k => by
      obtain ⟨e, rfl, k'⟩ := Option.map_eq_some_iff.1 k; exact c.1 (congrArg _ (Subtype.ext k')))
      ((o.cut (l · = α)).mono fun g k => ⟨k.1.1, fun z => by
      rcases α with _ | e
      · exact hn _ u k.2 c.2 z
      · obtain ⟨_, a⟩ := (hs _ _ k.2).2
        obtain ⟨_, b⟩ := z
        exact c.1 (congrArg _ (k.1.2.2 _ _ _ _ a b rfl))⟩)
    rw [← mul_pow]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (nm0 _) this 2)
    rw [nm_sq]
    exact sum_congr rfl fun i _ => by simp only [cut, ne_eq, c.1, c.2, not_false_iff, true_and, val_kof]; split_ifs <;> simp
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [nm_sq]
  rw [Finset.sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases z : cut (l · = α) v g = 0
  · rw [z, sum_eq_zero fun u _ => by rw [cut, z]; simp]; simp
  · rw [sum_congr rfl (g := fun u : c.Inn => if g u.1 ≠ none then ‖cut (l · = α) v g‖ ^ 2 else 0) fun u _ => by
      rw [cut]; split_ifs <;> simp, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card_of_injOn (fun u : c.Inn => u.1) (fun w z => mem_filter.2 ⟨mem_univ _, (mem_filter.1 z).2⟩)
      fun _ _ _ _ => Subtype.ext).trans (o.cut _ g z).1.2.1)) (sq_nonneg _)
end search
/-- A point has one slot. -/
theorem fits_slot {x : X} {v v' : c.Inn} {w w' : c.Str} {κ κ' : C} (a : Fits x v w κ) (b : Fits x v' w' κ') : κ = κ' := by
  have k : ∀ {v : c.Inn} {w : c.Str}, w.1.tail = v.1.1 → ∃ m, w.1 = m :: v.1.1 ∧ v.1.1 ≠ [] := fun {v w} h => by
    obtain ⟨_ | ⟨m, u⟩, p⟩ := w
    exacts [absurd p c.ne, ⟨m, congrArg _ h, fun e => c.ne (e ▸ v.1.2)⟩]
  obtain ⟨m, e, n⟩ := k a.1
  obtain ⟨m', e', n'⟩ := k b.1
  exact c.slot m _ κ m' _ κ' (e ▸ w.2) n a.2.1 (e' ▸ w'.2) n' b.2.1 (by rw [← e, ← e', a.2.2, b.2.2])
/-- The slot of the point that is asked, and the strings that fit it. -/
def wanted (c : Chain M X C) (q : Option X) : C := if h : ∃ κ x, q = some x ∧ ∃ (v : c.Inn) (w : c.Str), Fits x v w κ then h.choose else 0
def elig (q : Option X) (v : c.Inn) : Prop := ∃ x, q = some x ∧ (¬ ∃ w : c.Str, Starts x w) ∧ ∃ w, Fits x v w (wanted c q)
theorem wanted_eq {x : X} {v : c.Inn} {w : c.Str} (a : Fits x v w κ) : wanted c (some x) = κ := by
  have h : ∃ κ x', some x = some x' ∧ ∃ (v : c.Inn) (w : c.Str), Fits x' v w κ := ⟨κ, x, rfl, v, w, a⟩
  obtain ⟨_, ⟨⟩, _, _, b⟩ := h.choose_spec
  rw [wanted, dif_pos h]; exact fits_slot b a
theorem found_some {q : Option X} {K : c.Inn → Option (R × C)} {e : c.Inn} (h : found K q = some e) : elig q e ∧ Val (wanted c q) (K e) := by
  obtain ⟨x, rfl, h'⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h' with n
  obtain ⟨w, y, a, b⟩ := least_some h'
  rw [elig, wanted_eq b]
  exact ⟨⟨x, rfl, n, w, b⟩, y.1, a⟩
theorem found_none {q : Option X} {K : c.Inn → Option (R × C)} {e : c.Inn} (h : found K q = none) (a : elig q e) :
    ¬ Val (wanted c q) (K e) := fun ⟨ρ, k⟩ => by
  obtain ⟨x, rfl, n, w, b⟩ := a
  rw [found, Option.bind_some, if_neg n] at h
  exact least_none.1 h e ⟨w, _, k, b⟩
theorem find_node (q : Option X) : Near (fun D => CF c D ∧ size D ≤ t) (T (fun _ => none) : Matrix (Ideal c R) _ ℂ) (Tt ovA q)
    (3 * √2 * (√(Fintype.card C))⁻¹ * √t) := by
  rw [show (Tt ovA q : Matrix (Ideal c R) _ ℂ) = bk (fun _ => of fun i (g : GTab c R) => if found (Kof i) q = found (fun w => g w.1) q then
      TT (ovA (found (fun w => g w.1) q)) i g else 0) * pk fun D => some (unf c D) by
    ext i D
    rw [mul_pk]; simp only [Tt, hitD, T_ap, Option.elim, bk, of_apply]
    split_ifs <;> rfl]
  refine Near.right (S' := fun x => PC x.2 ∧ (univ.filter fun w => x.2 w ≠ none).card ≤ t ∧
      ∀ (w w' : c.Inn) y y', x.2 w.1 = some y → x.2 w'.1 = some y' → y.2 = y'.2 → w = w') (bk_near (by positivity) fun _ v o => ?_) (by positivity)
    (keeps_of fun D x c z => ?_) (pk_gram fun _ _ _ _ => unf_inj).con
  · have a := search_one (h := (found · q)) (fun _ _ => found_some) (o.mono fun _ k => ⟨k.1, k.2.1⟩)
    have b := search_two (h := (found · q)) (fun _ _ => found_some) (fun _ _ => found_none) o
    exact (nm_tri _ _ _).trans ((add_le_add a b).trans_eq (by ring))
  · rw [← Option.some.inj (pk_nz z)]
    exact ⟨unf_pc D, (tree_card c.1).trans c.2, fun w w' y y' a b e =>
      Subtype.ext (Subtype.ext (c.1 _ _ _ _ (Or.inr ⟨w.1.2, w.2⟩) (Or.inr ⟨w'.1.2, w'.2⟩) a b e))⟩

end ChainIndiff
