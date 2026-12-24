import Quantum.Extract.Proof.CellsBase
/-! # A family of vectors, one for each function, as one vector beside a table -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Finset
variable {C T Q Y : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]

theorem onOwn_vec (M : Matrix S.Basis S.Basis ℂ) (φ : (regs S C Y).Basis → ℂ) (z) :
    (onOwn M *ᵥ φ) z = (M *ᵥ fun u => φ (mk u (db z))) (own z) := onOwn_mulVec _ _ z
theorem adds_vec (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) (φ : (regs S C Y).Basis → ℂ) (z) :
    (adds l f *ᵥ φ) z = shift l (fun x => hashed (f x) (db z)) (fun u => φ (mk u (db z))) (own z) := by
  rw [adds_mulVec]; rfl
/-- The table of the function H. -/
def full (H : C → Y) : DB C Y := fun c => some (H c)
theorem full_injective : Injective (full : (C → Y) → DB C Y) := fun _ _ e => funext fun c => Option.some_injective _ (congrFun e c)
def tab (Ψ : (C → Y) → S.Basis → ℂ) (z : (regs S C Y).Basis) : ℂ := ∑ H, if db z = full H then Ψ H (own z) else 0
theorem tab_full (Ψ : (C → Y) → S.Basis → ℂ) (H) (u) : tab Ψ (mk u (full H)) = Ψ H u := by
  rw [tab, sum_eq_single H]
  · exact if_pos rfl
  · exact fun H' _ h => if_neg fun e => h (full_injective e).symm
  · simp
theorem tab_other (Ψ : (C → Y) → S.Basis → ℂ) {z} (h : ∀ H, db z ≠ full H) : tab Ψ z = 0 := sum_eq_zero fun H _ => if_neg (h H)
/-- A map that acts on the player's part, table by table. -/
theorem tab_map {F : ((regs S C Y).Basis → ℂ) → (regs S C Y).Basis → ℂ} (g : DB C Y → (S.Basis → ℂ) → S.Basis → ℂ)
    (hF : ∀ φ z, F φ z = g (db z) (fun u => φ (mk u (db z))) (own z)) (h0 : ∀ D, g D 0 = 0) (Ψ : (C → Y) → S.Basis → ℂ) :
    F (tab Ψ) = tab fun H => g (full H) (Ψ H) := by
  funext z
  rw [hF]
  by_cases h : ∃ H, db z = full H
  · obtain ⟨H, e⟩ := h
    have : z = mk (own z) (full H) := e ▸ rfl
    rw [this, tab_full]
    exact congrArg (fun v => g (full H) v (own z)) (funext fun u => tab_full Ψ H u)
  · have n : ∀ H, db z ≠ full H := fun H e => h ⟨H, e⟩
    rw [tab_other _ n, show (fun u => tab Ψ (mk u (db z))) = 0 from funext fun u => tab_other Ψ n, h0]; rfl
theorem onOwn_tab (M : Matrix S.Basis S.Basis ℂ) (Ψ : (C → Y) → S.Basis → ℂ) : onOwn M *ᵥ tab Ψ = tab fun H => M *ᵥ Ψ H :=
  tab_map (F := (onOwn M *ᵥ ·)) (fun _ v => M *ᵥ v) (onOwn_vec M) (fun _ => mulVec_zero M) Ψ
theorem adds_tab (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) (Ψ : (C → Y) → S.Basis → ℂ) :
    adds l f *ᵥ tab Ψ = tab fun H => shift l (fun x => hashed (f x) (full H)) (Ψ H) :=
  tab_map (F := (adds l f *ᵥ ·)) (fun D v => shift l (fun x => hashed (f x) D) v) (adds_vec l f) (fun _ => rfl) Ψ
theorem shift_tab (l : Finset (Fin S.K)) (v : S.X → S.V) (Ψ : (C → Y) → S.Basis → ℂ) :
    shift (S := regs S C Y) l v (tab Ψ) = tab fun H => shift l v (Ψ H) :=
  tab_map (F := shift (S := regs S C Y) l v) (fun _ w => shift l v w) (fun _ _ => rfl) (fun _ => rfl) Ψ
theorem part_tab (P : DB C Y → Prop) (Ψ : (C → Y) → S.Basis → ℂ) :
    onDB (part P) *ᵥ tab Ψ = tab fun H => if P (full H) then Ψ H else 0 :=
  tab_map (F := (onDB (part P) *ᵥ ·)) (fun D w => if P D then w else 0) (fun φ z => by
    rw [part_mulVec]; split_ifs <;> rfl) (fun _ => by simp) Ψ
theorem settle_inr_tab (c : C) (y : Y) (Ψ : (C → Y) → S.Basis → ℂ) : onDB (settle c (.inr y)) *ᵥ tab Ψ = 0 := by
  funext z
  rw [onDB_mulVec]
  refine sum_eq_zero fun D _ => ?_
  by_cases h : D c = none
  · rw [tab_other Ψ fun H e => by simp [show D = full H from e, full] at h, mul_zero]
  · simp [settle, h]
theorem shift_shift (l : Finset (Fin S.K)) (v w : S.X → S.V) (ψ : S.Basis → ℂ) :
    shift l v (shift l w ψ) = shift l (fun x => w x + v x) ψ := by
  funext z
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  by_cases h : i ∈ l <;> simp [h, sub_sub, add_comm]
/-- The empty database is the uniform superposition of all tables. -/
theorem empty_eq (ψ : S.Basis → ℂ) : empty ψ = onDB (turn (∅ : Finset C)) *ᵥ
    tab fun _ : C → Y => ((1 / (√(Fintype.card Y) : ℝ) : ℂ) ^ Fintype.card C) • ψ := by
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have r : ((√(Fintype.card Y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 N).ne'
  have sq : ((√(Fintype.card Y) : ℝ) : ℂ) * (√(Fintype.card Y) : ℝ) = Fintype.card Y := by
    exact_mod_cast Real.mul_self_sqrt N.le
  have cell (v : Option Y) : ∑ y, swap v (some y) = if v = none then ((√(Fintype.card Y) : ℝ) : ℂ) else 0 := by
    cases v with
    | none => simp only [swap, sum_const, card_univ, nsmul_eq_mul, if_true]; rw [← sq]; field_simp
    | some u =>
      have : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast N.ne'
      simp [swap, sum_sub_distrib, this]
  funext z
  rw [onDB_mulVec]
  have e : ∑ D, turn (∅ : Finset C) (db z) D * tab (fun _ : C → Y => ((1 / (√(Fintype.card Y) : ℝ) : ℂ) ^ Fintype.card C) • ψ)
      (mk (own z) D) = (∑ H : C → Y, turn ∅ (db z) (full H)) * ((1 / (√(Fintype.card Y) : ℝ) : ℂ) ^ Fintype.card C * ψ (own z)) := by
    simp only [tab, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_eq_single (full H)]
    · rw [if_pos (show db (mk (own z) (full H)) = full H from rfl)]; rfl
    · exact fun D _ hD => by rw [if_neg (show ¬ db (mk (own z) D) = full H from hD), mul_zero]
    · simp
  rw [e]
  have p : ∑ H : C → Y, turn (∅ : Finset C) (db z) (full H) = ∏ c, ∑ y, swap (db z c) (some y) := by
    rw [prod_univ_sum]; simp [turn, full]
  rw [p, empty]
  simp only [cell]
  split_ifs with h
  · simp only [h, if_true, prod_const, card_univ]
    rw [← mul_assoc, ← mul_pow, mul_one_div_cancel r, one_pow, one_mul]
  · obtain ⟨c, hc⟩ := not_forall.1 fun a => h (funext a)
    rw [prod_eq_zero (mem_univ c) (if_neg hc), zero_mul]
end Quantum.Extract
