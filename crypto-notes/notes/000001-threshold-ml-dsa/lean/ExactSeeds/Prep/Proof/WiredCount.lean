import ExactSeeds.Prep.Proof.WiredRows
import ExactSeeds.Prep.Proof.GatesTree
/-! # The written count of a block, and convolutions -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open Sizes (convSize)
open scoped BigOperators

variable {V A ι : Type} {W : World V A} {τ τ' m m' : ℕ}
/-- A sum of wires, each with a bound of its own on the number of terms. -/
theorem Holds.sum' (s : Finset ι) {w : ι → Wire V A} {f : W.Ω → ι → Bit} {n : ι → ℕ} (h : ∀ i ∈ s, Holds W τ (n i) (w i) (f · i)) :
    Holds W τ (∑ i ∈ s, n i) (.sum s w) fun ω => ∑ i ∈ s, f ω i := by
  have a := Holds.sum s fun i hi => (h i hi).le ⟨le_rfl, single_le_sum (fun _ _ => Nat.zero_le _) hi⟩
  refine ⟨a.ready, fun v => ?_, a.value⟩
  simp only [Wire.sum, Finset.sum_apply, Multiset.card_sum]
  exact sum_le_sum fun i hi => (h i hi).few v
theorem count_ok (cap : ℕ) {x : Row V A} {f : W.Ω → ℕ → Bit} (hf : ∀ t < 8, Holds W τ 1 (x t) (f · t)) (le : 19 ≤ W.cap) :
    Builds W (count cap x) (Flat W (τ + 3) 19 · fun ω => Sorter.count cap (f ω)) := by
  have f₀ := hf 0 (by decide)
  have f₁ := hf 1 (by decide)
  have f₂ := hf 2 (by decide)
  have f₃ := hf 3 (by decide)
  have f₄ := hf 4 (by decide)
  have f₅ := hf 5 (by decide)
  have f₆ := hf 6 (by decide)
  have f₇ := hf 7 (by decide)
  have s₁ := ((f₀.add f₁).add f₂).le (τ' := τ) (m' := 3)
  have s₂ := ((f₃.add f₄).add f₅).le (τ' := τ) (m' := 3)
  have s₃ := ((f₆.add f₇).add s₁).le (τ' := τ) (m' := 5)
  refine (fullCarry_ok f₀ f₁ f₂ (τ + 1)).bind fun _ c₁ => (fullCarry_ok f₃ f₄ f₅ (τ + 1)).bind fun _ c₂ =>
    (fullCarry_ok f₆ f₇ s₁ (τ + 1)).bind fun _ c₃ => (s₂.mul s₃ (τ + 1)).bind fun _ c₄ =>
    (fullCarry_ok c₁ c₂ c₃ (τ + 2)).bind fun _ m₁ => (c₄.mul ((c₁.add c₂).add c₃) (τ + 2)).bind fun _ m₂ =>
    (m₁.mul m₂ (τ + 3)).bind fun _ d₃ => ?_
  have d₀ : Holds W τ 8 _ fun ω => Sorter.digits (f ω) 0 := (s₂.add s₃).le
  have d₁ : Holds W (τ + 1) 4 _ fun ω => Sorter.digits (f ω) 1 := (((c₁.add c₂).add c₃).add c₄).le
  have d₂ : Holds W (τ + 2) 2 _ fun ω => Sorter.digits (f ω) 2 := (m₁.add m₂).le
  replace d₃ : Holds W (τ + 3) 1 _ fun ω => Sorter.digits (f ω) 3 := d₃
  refine (d₀.mul d₁ (τ + 2)).bind fun _ e₃ => (d₀.mul d₂ (τ + 3)).bind fun _ e₅ => (d₁.mul d₂ (τ + 3)).bind fun _ e₆ =>
    (e₃.mul d₂ (τ + 3)).bind fun _ e₇ => .pure fun k => .cond (fun _ => ?_) fun _ => .zero
  refine (Holds.sum' _ (n := fun r => [0, 8, 4, 1, 2, 1, 1, 1, 1].getD r 0) fun r hr => ?_).le
    ⟨le_rfl, (sum_le_sum_of_subset (filter_subset ..)).trans (by decide)⟩
  have hr := mem_range.1 (mem_filter.1 hr).1
  interval_cases r
  · exact Holds.one.congr fun ω => (Gates.forms_eq _).1
  · exact (d₀.le ⟨by omega, le_rfl⟩).congr fun ω => (Gates.forms_eq _).2.1
  · exact (d₁.le ⟨by omega, le_rfl⟩).congr fun ω => (Gates.forms_eq _).2.2.1
  · exact (e₃.le ⟨by omega, le_rfl⟩).congr fun ω => (Gates.forms_eq _).2.2.2.1
  · exact (d₂.le ⟨by omega, le_rfl⟩).congr fun ω => (Gates.forms_eq _).2.2.2.2.1
  · exact e₅.congr fun ω => (Gates.forms_eq _).2.2.2.2.2.1
  · exact e₆.congr fun ω => (Gates.forms_eq _).2.2.2.2.2.2.1
  · exact e₇.congr fun ω => (Gates.forms_eq _).2.2.2.2.2.2.2.1
  · exact d₃.congr fun ω => (Gates.forms_eq _).2.2.2.2.2.2.2.2
theorem count_cost (cap : ℕ) (x : Row V A) : Costs (count cap x) (11, 11) :=
  (Costs.fullCarry.bind fun _ => Costs.fullCarry.bind fun _ => Costs.fullCarry.bind fun _ => Costs.mul.bind fun _ =>
    Costs.fullCarry.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ =>
    Costs.mul.bind fun _ => Costs.mul.last).mono (by decide)

variable {a b : Row V A} {x y : W.Ω → ℕ → Bit}
/-- A convolution with the row of the count 0 takes no gate. -/
theorem Flat.capped (h : Flat W τ m a x) (cap : ℕ) : Flat W τ m (capped cap a) fun ω => Sorter.conv cap Sorter.unit (x ω) := fun s =>
  (Holds.cond (fun _ => h s) fun _ => .zero).congr fun ω => by
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    simp [Sorter.unit]
theorem conv_ok (cap : ℕ) (ha : Flat W τ m a x) (hb : Flat W τ' m' b y) (e : ℕ)
    (le : τ < e ∧ τ' < e ∧ m ≤ W.cap ∧ m' ≤ W.cap := by omega) :
    Builds W (conv cap a b) (Flat W e 1 · fun ω => Sorter.conv cap (x ω) (y ω)) :=
  (Builds.upTo (cap + 1) fun s _ => dot_ok (s + 1) (f := x) (g := fun ω i => y ω (s - i)) (fun i _ => ha i) (fun _ _ => hb _) e le).bind
    fun _ h => .pure fun s => .cond (fun c => h s (Nat.lt_succ_of_le c)) fun _ => .zero
theorem conv_cost (cap : ℕ) (a b : Row V A) : Costs (conv cap a b) (convSize cap) := (Costs.below _ fun _ => .dot).last
/-- The joins of the first 0 to `n` children. Only the join of one child has the terms of this child. -/
theorem prefixes_ok (cap : ℕ → ℕ) {child : ℕ → Row V A} {z : W.Ω → ℕ → ℕ → Bit} (n : ℕ) (h : ∀ k < n, Flat W τ m (child k) (z · k))
    (le : 1 ≤ W.cap ∧ m ≤ W.cap) : Builds W (prefixes cap child n) fun r => ∀ k ≤ n,
      Flat W (τ + (k - 1)) (if k = 1 then m else 1) (r k) fun ω => Sorter.prefixes cap (z ω) k := by
  induction n with
  | zero => exact .pure fun k hk => by obtain rfl := Nat.le_zero.1 hk; exact flat_unit
  | succ n ih =>
    cases n with
    | zero =>
      refine .pure fun k hk => ?_
      interval_cases k
      exacts [flat_unit, (h 0 one_pos).capped _]
    | succ n =>
      refine (ih fun k hk => h k (by omega)).bind fun p hp => (conv_ok (cap (n + 1)) (hp _ le_rfl) (h _ (Nat.lt_succ_self _))
        (τ + (n + 1)) (by split_ifs <;> omega)).bind fun c hc => .pure fun k hk => ?_
      rcases Nat.of_le_succ hk with hk | rfl
      · rw [update_of_ne (by omega)]
        exact hp k hk
      · rw [update_self]
        exact hc
theorem prefixes_cost (cap : ℕ → ℕ) (child : ℕ → Row V A) (n : ℕ) :
    Costs (prefixes cap child n) (∑ k ∈ range (n - 1), convSize (cap (k + 1))) := by
  induction n with
  | zero => exact .pure
  | succ n ih =>
    cases n with
    | zero => exact .pure
    | succ n =>
      rw [Nat.add_sub_cancel, sum_range_succ]
      exact ih.bind fun _ => (conv_cost _ _ _).last
end ExactSeeds.Prep.Wiring
