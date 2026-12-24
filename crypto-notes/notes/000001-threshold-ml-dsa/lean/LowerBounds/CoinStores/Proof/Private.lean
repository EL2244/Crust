import LowerBounds.CoinStores.Statement.Linear

/-! # Privacy of a linear store, as a condition on masks

A store is private just if a change of the secrets outside a coalition can be undone, at the residues of the coalition,
by a shift of the masks. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy
open scoped Classical

theorem exists_of_mass_ne_zero {Ω α : Type} [Fintype Ω] {w : Ω → ℝ} {X : Ω → α} {a : α} (h : mass w X a ≠ 0) :
    ∃ ω, X ω = a := by
  by_contra hn
  refine h (sum_eq_zero fun ω hω => absurd ⟨ω, ?_⟩ hn)
  simpa using hω

theorem mass_pos {Ω α : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 < w ω) (X : Ω → α) (ω : Ω) : 0 < mass w X (X ω) :=
  sum_pos (fun ω _ => hw ω) ⟨ω, by simp⟩

theorem mass_eq_sum {Ω α : Type} [Fintype Ω] (w : Ω → ℝ) (X : Ω → α) (a : α) :
    mass w X a = ∑ ω, if X ω = a then w ω else 0 := by
  unfold mass; rw [sum_filter]

/-- On a product with uniform second part, an event whose count in the second part is constant splits. -/
theorem mass_split {X R α : Type} [Fintype X] [Fintype R] (ν : X → ℝ) (Z : X × R → α) (a : α) (E : X → Prop)
    (E' : X → R → Prop) (hZ : ∀ x r, Z (x, r) = a ↔ E x ∧ E' x r) (c : ℕ)
    (hc : ∀ x, E x → {r | E' x r}.ncard = c) :
    mass (fun ω : X × R => ν ω.1 / Fintype.card R) Z a = (∑ x, if E x then ν x else 0) * (c / Fintype.card R) := by
  rw [mass_eq_sum, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x
  · simp only [hZ, hx, true_and, if_true]
    have : (univ.filter (E' x)).card = c := by
      rw [← hc x hx, ← Set.ncard_coe_finset]; congr 1; ext r; simp
    rw [← sum_filter, sum_const, this, nsmul_eq_mul]
    ring
  · simp [hZ, hx]

namespace LinearStore

variable {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T q : ℕ}
  {target : Finset (Fin N) → (∀ i, Y i) → F} (s : LinearStore F Y T q target)

/-- A change of the secrets outside `C` is a shift of the masks at the residues of `C`. -/
def Shifts (C : Finset (Fin N)) : Prop :=
  ∀ x x', (∀ i ∈ C, x i = x' i) → ∃ r, ∀ k : Σ i, Fin (s.d i), k.1 ∈ C → s.U.mulVec r k = s.ψ x k - s.ψ x' k

theorem weight_pos {ν : (∀ i, Fin q → Y i) → ℝ} (hν : ∀ x, 0 < ν x) (ω : s.Dealing) : 0 < s.weight ν ω :=
  div_pos (hν _) (by exact_mod_cast Fintype.card_pos)

theorem shifts_of_private {ν : (∀ i, Fin q → Y i) → ℝ} (hν : ∀ x, 0 < ν x) (h : s.Private ν) {C : Finset (Fin N)}
    (hC : C.card = T - 1) : s.Shifts C := by
  intro x x' hx
  have e := h C hC (fun i => x' i) (fun i => s.residues (x, 0) i) (fun i => x i)
  have p1 : 0 < mass (s.weight ν) (fun ω : s.Dealing => (fun i : {i // i ∉ C} => ω.1 i, fun i : C => ω.1 i))
      (fun i => x' i, fun i => x i) := by
    have := mass_pos (s.weight_pos hν) (fun ω : s.Dealing => (fun i : {i // i ∉ C} => ω.1 i, fun i : C => ω.1 i)) (x', 0)
    rwa [show (fun i : C => x' i) = fun i : C => x i from funext fun i => (hx i i.2).symm] at this
  have p2 := mass_pos (s.weight_pos hν) (fun ω : s.Dealing => (fun i : C => s.residues ω i, fun i : C => ω.1 i)) (x, 0)
  obtain ⟨ω, hω⟩ := exists_of_mass_ne_zero (left_ne_zero_of_mul (e.trans_ne (mul_pos p1 p2).ne'))
  simp only [Prod.mk.injEq] at hω
  have hx' : ω.1 = x' := funext fun i => by
    by_cases hi : i ∈ C
    · exact (congrFun hω.2.2 ⟨i, hi⟩).trans (hx i hi)
    · exact congrFun hω.1 ⟨i, hi⟩
  refine ⟨ω.2, fun k hk => ?_⟩
  have := congrFun (congrFun hω.2.1 ⟨k.1, hk⟩) k.2
  simp only [residues, hx', Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add] at this
  exact eq_sub_of_add_eq this

theorem private_of_shifts (h : ∀ C : Finset (Fin N), C.card = T - 1 → s.Shifts C) (ν : (∀ i, Fin q → Y i) → ℝ) :
    s.Private ν := by
  intro C hC a b g
  let x₀ : ∀ i, Fin q → Y i := fun i => if hi : i ∈ C then g ⟨i, hi⟩ else a ⟨i, hi⟩
  let E' : (∀ i, Fin q → Y i) → (Fin s.masks → F) → Prop := fun x r => (fun i : C => s.residues (x, r) i) = b
  have hc : ∀ x : ∀ i, Fin q → Y i, (fun i : C => x i) = g → {r | E' x r}.ncard = {r | E' x₀ r}.ncard := by
    intro x hx
    obtain ⟨r₀, hr₀⟩ := h C hC x x₀ fun i hi => by
      simp only [x₀, dif_pos hi]; exact congrFun hx ⟨i, hi⟩
    rw [← Set.ncard_preimage_of_injective_subset_range (s := {r | E' x₀ r}) (f := (· + r₀)) (add_left_injective r₀)
      (fun y _ => ⟨y - r₀, sub_add_cancel y r₀⟩)]
    congr 1
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E']
    have : (fun i : C => s.residues (x, r) i) = fun i : C => s.residues (x₀, r + r₀) i := by
      funext i c
      simp only [residues, Matrix.mulVec_add, Pi.add_apply, hr₀ ⟨i, c⟩ i.2]
      ring
    rw [this]
  have hall : ∀ x : ∀ i, Fin q → Y i, {_r : Fin s.masks → F | True}.ncard =
      Fintype.card (Fin s.masks → F) := fun _ => by rw [Set.ofPred_true, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hM : (Fintype.card (Fin s.masks → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 := mass_split ν (fun ω : s.Dealing => (fun i : {i // i ∉ C} => ω.1 i, fun i : C => s.residues ω i,
      fun i : C => ω.1 i)) (a, b, g) (fun x => (fun i : {i // i ∉ C} => x i) = a ∧ (fun i : C => x i) = g) E'
      (fun x r => by simp only [Prod.mk.injEq, E']; tauto) _ (fun x hx => hc x hx.2)
  have e2 := mass_split ν (fun (ω : s.Dealing) (i : C) => ω.1 i) g (fun x => (fun i : C => x i) = g) (fun _ _ => True)
      (fun x r => by simp only [and_true]) _ (fun x _ => hall x)
  have e3 := mass_split ν (fun ω : s.Dealing => (fun i : {i // i ∉ C} => ω.1 i, fun i : C => ω.1 i)) (a, g)
      (fun x => (fun i : {i // i ∉ C} => x i) = a ∧ (fun i : C => x i) = g) (fun _ _ => True)
      (fun x r => by simp only [Prod.mk.injEq, and_true]) _ (fun x _ => hall x)
  have e4 := mass_split ν (fun ω : s.Dealing => (fun i : C => s.residues ω i, fun i : C => ω.1 i)) (b, g)
      (fun x => (fun i : C => x i) = g) E' (fun x r => by simp only [Prod.mk.injEq, E']; tauto) _ hc
  rw [div_self hM] at e2 e3
  refine (congrArg₂ (· * ·) e1 e2).trans (Eq.trans ?_ (congrArg₂ (· * ·) e3 e4).symm)
  ring

end LinearStore

end LowerBounds.CoinStores

end
