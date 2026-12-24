import ExactSeeds.Prep.Proof.Wired
/-! # From a list of gates to nodes and coefficients -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {l : List (Gate V A)} {d : ℕ}
/-- Gate `i` of a list, and an empty gate past its end. -/
def gateAt (l : List (Gate V A)) (i : ℕ) : Gate V A := l.getD i ⟨[], 0⟩
theorem gateAt_lt {i : ℕ} (h : i < l.length) : gateAt l i = l[i] := List.getD_eq_getElem _ _ h
theorem at_gateAt (hF : W.F = gateAt l) : At W 0 l := fun i h => by rw [hF, zero_add, gateAt_lt h]
theorem val_far (hF : W.F = gateAt l) (ω : W.Ω) {i : ℕ} (h : l.length ≤ i) : W.val ω i = 0 := by
  have e : W.F i = ⟨[], 0⟩ := by rw [hF, gateAt, List.getD_eq_default _ _ h]
  rw [W.val_eq ω (ρ := 0) (by rw [e]; rfl), e]
  exact (zero_add _).trans (add_zero (0 : Bit))
theorem name_injective : Injective (Sum.map id fun i => i.1.1 : A ⊕ Node l d → A ⊕ ℕ) :=
  Sum.map_injective.2 ⟨injective_id, fun _ _ h => Subtype.ext (Fin.ext h)⟩
theorem card_node : Fintype.card (Node l d) ≤ (cost l).1 := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
theorem sum_prods : ∑ x : Node l d, l[x.1].prods.length ≤ (cost l).2 := by
  rw [← sum_subtype (p := fun i : Fin l.length => l[i].round ≤ d) (univ.filter fun i => l[i].round ≤ d) (by simp)
    fun i => l[i].prods.length]
  exact (sum_le_sum_of_subset (filter_subset ..)).trans_eq (Fin.sum_univ_fun_getElem l fun g => g.prods.length)

variable [Fintype A] [DecidableEq A]
theorem reads_le (w : Wire V A) (v : V) : #{y : A ⊕ Node l d | w.coef v y ≠ 0} ≤ (w.terms v).card := by
  refine (card_le_card_of_injOn _ (t := (w.terms v).toFinset) (fun y hy => ?_) name_injective.injOn).trans (Multiset.toFinset_card_le _)
  refine Multiset.mem_toFinset.2 (by_contra fun c => (mem_filter.1 hy).2 ?_)
  rw [Wire.coef, Multiset.count_eq_zero.2 c, Nat.cast_zero]
/-- The sum over coefficients, on values `x` of the inputs and nodes that `P` admits. -/
def summed (P : A ⊕ Node l d → Prop) (v : V) (x : A ⊕ Node l d → Bit) (w : Wire V A) : Bit :=
  ∑ y with P y, w.coef v y * x y + w.const v
theorem summed_eq (hF : W.F = gateAt l) {τ : ℕ} (hτ : τ ≤ d) (ω : W.Ω) {P : A ⊕ Node l d → Prop} {x : A ⊕ Node l d → Bit}
    (h₁ : ∀ a, (if P (.inl a) then x (.inl a) else 0) = if W.enters a ≤ τ then W.input a ω else 0)
    (h₂ : ∀ i, (if P (.inr i) then x (.inr i) else 0) = if l[i.1].round ≤ τ then W.val ω i.1 else 0) (w : Wire V A) :
    summed P (W.view τ ω) x w = W.ev τ ω w := by
  refine congrArg (· + _) ?_
  simp only [Wire.coef]
  induction w.terms (W.view τ ω) using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have one : ∑ y with P y, (if Sum.map id (fun i : Node l d => i.1.1) y = z then x y else 0) =
        if W.level z ≤ τ then Sum.elim (W.input · ω) (W.val ω) z else 0 := by
      by_cases e : ∃ y : A ⊕ Node l d, Sum.map id (fun i => i.1.1) y = z
      · obtain ⟨y, rfl⟩ := e
        simp only [name_injective.eq_iff, sum_ite_eq', mem_filter, mem_univ, true_and]
        rcases y with a | i
        · exact h₁ a
        · exact (h₂ i).trans (if_congr (iff_of_eq (congrArg (·.round ≤ τ) ((congrFun hF _).trans (gateAt_lt i.1.2)).symm)) rfl rfl)
      · rw [sum_eq_zero fun y _ => if_neg fun c => e ⟨y, c⟩]
        rcases z with a | i
        · exact absurd ⟨.inl a, rfl⟩ e
        · split_ifs with c
          · refine (val_far hF ω (not_lt.1 fun h => e ⟨.inr ⟨⟨i, h⟩, ?_⟩, rfl⟩)).symm
            exact (congrArg Gate.round ((gateAt_lt h).symm.trans (congrFun hF i).symm)).trans_le (le_trans c hτ)
          · rfl
    rw [Multiset.filter_cons, Multiset.map_add, Multiset.sum_add, ← ih]
    simp only [Multiset.count_cons, Nat.cast_add, add_mul, sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul, one]
    rw [add_comm]
    split_ifs <;> simp
/-- If nodes take their values round by round, each sum over coefficients has the value of its wire. -/
theorem summed_through (hF : W.F = gateAt l) (ω : W.Ω) {v : A → Bit} {P : ℕ → A ⊕ Node l d → Prop}
    {thr : ℕ → A ⊕ Node l d → Bit} (h₁ : ∀ τ a, (if P τ (.inl a) then v a else 0) = if W.enters a ≤ τ then W.input a ω else 0)
    (h₂ : ∀ τ i, P τ (.inr i) ↔ l[i.1].round ≤ τ) (inp : ∀ ρ a, thr ρ (.inl a) = v a)
    (step : ∀ ρ i, thr (ρ + 1) (.inr i) = if l[i.1].round = ρ + 1 then (l[i.1].prods.map fun t =>
      summed (P ρ) (W.view ρ ω) (thr ρ) t.1 * summed (P ρ) (W.view ρ ω) (thr ρ) t.2).sum +
        summed (P ρ) (W.view ρ ω) (thr ρ) l[i.1].lin else thr ρ (.inr i)) {τ : ℕ} (hτ : τ ≤ d) (w : Wire V A) :
    summed (P τ) (W.view τ ω) (thr τ) w = W.ev τ ω w := by
  have of {τ} (hτ : τ ≤ d) (h : ∀ i : Node l d, l[i.1].round ≤ τ → thr τ (.inr i) = W.val ω i.1) :=
    summed_eq hF hτ ω (P := P τ) (x := thr τ) (fun a => inp τ a ▸ h₁ τ a) fun i => ite_congr (propext (h₂ τ i)) (h i) fun _ => rfl
  refine of hτ ?_ w
  induction τ with
  | zero => exact fun i h => absurd h (Nat.not_succ_le_zero _)
  | succ ρ ih =>
    intro i hi
    have ih := ih (Nat.le_of_succ_le hτ) @of
    rw [step]
    split_ifs with e
    · have g : W.F i.1 = l[i.1] := (congrFun hF _).trans (gateAt_lt i.1.2)
      rw [W.val_eq ω ((congrArg Gate.round g).trans e), g]
      simp only [of (Nat.le_of_succ_le hτ) ih]
      rfl
    · exact ih i (by omega)
end ExactSeeds.Prep.Wiring
