import ExactSeeds.Prep.Proof.Wired
import ExactSeeds.Prep.Proof.Gates
/-! # Written gates, ripples and products -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ τ' m m' : ℕ} {a b c d : Wire V A} {f g h k : W.Ω → Bit}
/-- A product, which holds after round `e`. -/
theorem Holds.mul (ha : Holds W τ m a f) (hb : Holds W τ' m' b g) (e : ℕ)
    (le : τ < e ∧ τ' < e ∧ m ≤ W.cap ∧ m' ≤ W.cap := by omega) : Builds W (mul a b) (Holds W e 1 · fun ω => f ω * g ω) :=
  (Builds.gate (τ := e - 1) [()] (f := fun ω _ => f ω) (g := fun ω _ => g ω) (fun _ _ => ha.le) (fun _ _ => hb.le) .zero).imp
    fun _ x => x.le.congr fun _ => by simp
/-- A sum of two products. -/
theorem Holds.two {τ₁ τ₂ τ₃ τ₄ m₁ m₂ m₃ m₄ : ℕ} (ha : Holds W τ₁ m₁ a f) (hb : Holds W τ₂ m₂ b g) (hc : Holds W τ₃ m₃ c h)
    (hd : Holds W τ₄ m₄ d k) (e : ℕ) (le : τ₁ < e ∧ τ₂ < e ∧ τ₃ < e ∧ τ₄ < e := by omega)
    (le' : m₁ ≤ W.cap ∧ m₂ ≤ W.cap ∧ m₃ ≤ W.cap ∧ m₄ ≤ W.cap := by omega) :
    Builds W (gate [(a, b), (c, d)]) (Holds W e 1 · fun ω => f ω * g ω + h ω * k ω) :=
  (Builds.gate (τ := e - 1) [true, false] (x := fun i => if i then a else c) (y := fun i => if i then b else d)
    (fun _ _ => .cond (fun _ => ha.le) fun _ => hc.le) (fun _ _ => .cond (fun _ => hb.le) fun _ => hd.le) .zero).imp
    fun _ x => x.le.congr fun _ => by simp
theorem fullCarry_ok {τ₁ τ₂ τ₃ m₁ m₂ m₃ : ℕ} (ha : Holds W τ₁ m₁ a f) (hb : Holds W τ₂ m₂ b g) (hc : Holds W τ₃ m₃ c h) (e : ℕ)
    (le : τ₁ < e ∧ τ₂ < e ∧ τ₃ < e ∧ m₁ + m₃ ≤ W.cap ∧ m₂ + m₃ ≤ W.cap := by omega) :
    Builds W (fullCarry a b c) (Holds W e 1 · fun ω => carryOut (f ω) (g ω) (h ω)) :=
  (Builds.gate (τ := e - 1) [()] (f := fun ω _ => f ω + h ω) (g := fun ω _ => g ω + h ω) (fun _ _ => (ha.add hc).le)
    (fun _ _ => (hb.add hc).le) hc.le).imp fun _ x => x.le.congr fun _ => by simp [carryOut]
theorem dot_ok (n : ℕ) {x y : Row V A} {f g : W.Ω → ℕ → Bit} (hx : ∀ i < n, Holds W τ m (x i) (f · i))
    (hy : ∀ i < n, Holds W τ' m' (y i) (g · i)) (e : ℕ) (le : τ < e ∧ τ' < e ∧ m ≤ W.cap ∧ m' ≤ W.cap := by omega) :
    Builds W (dot n x y) (Holds W e 1 · fun ω => ∑ i ∈ range n, f ω i * g ω i) :=
  (Builds.gate (τ := e - 1) (List.range n) (fun i hi => (hx i (List.mem_range.1 hi)).le)
    (fun i hi => (hy i (List.mem_range.1 hi)).le) .zero).imp fun _ x => x.le.congr fun _ => (add_zero _).symm

variable {x y : Row V A} {u v : W.Ω → ℕ → Bit}
theorem Skew.below (n : ℕ) (hx : ∀ i < n, Holds W (τ + i) m (x i) (u · i)) : Skew W τ m (below n x) fun ω => Lines.below n (u ω) :=
  fun i => .cond (hx i) fun _ => .zero
/-- The carries of a ripple. -/
theorem carries_ok (n : ℕ) {mc : ℕ} (hx : ∀ i < n, Holds W (τ + i) m (x i) (u · i)) (hy : ∀ i < n, Holds W (τ + i) m' (y i) (v · i))
    (hc : Holds W τ mc c f) (le : m + (mc + 1) ≤ W.cap ∧ m' + (mc + 1) ≤ W.cap := by omega) :
    Builds W (carries x y c n) fun r => (∀ i ≤ n, Holds W (τ + i) (mc + 1) (r i) fun ω => carry (u ω) (v ω) (f ω) i) ∧
      ∀ i, n < i → r i = 0 := by
  induction n with
  | zero => exact .pure ⟨fun i hi => by obtain rfl := Nat.le_zero.1 hi; exact hc.le, fun i hi => if_neg hi.ne'⟩
  | succ n ih =>
    refine (ih (fun i hi => hx i (by omega)) fun i hi => hy i (by omega)).bind fun r hr =>
      (fullCarry_ok (hx n n.lt_succ_self) (hy n n.lt_succ_self) (hr.1 n le_rfl) (τ + (n + 1))).bind fun z hz =>
        .pure ⟨fun i hi => ?_, fun i hi => (update_of_ne hi.ne' ..).trans (hr.2 i (by omega))⟩
    rcases Nat.of_le_succ hi with hi | rfl
    · rw [update_of_ne (by omega)]
      exact hr.1 i hi
    · rw [update_self]
      exact hz.le
theorem carries_cost (n : ℕ) : Costs (carries x y c n) (n, n) := by
  induction n with
  | zero => exact .pure
  | succ n ih => exact ih.bind fun _ => Costs.fullCarry.last
/-- The digits of a sum under `2 ^ (n + 1)`. -/
theorem adder_ok {s t : W.Ω → ℕ} (n : ℕ) {mc : ℕ} (hx : Skew W τ m x fun ω => bit (s ω)) (hy : Skew W τ m' y fun ω => bit (t ω))
    (hc : Holds W τ mc c f) (lt : ∀ ω, s ω + t ω + (f ω).val < 2 ^ (n + 1))
    (le : m + (mc + 1) ≤ W.cap ∧ m' + (mc + 1) ≤ W.cap := by omega) :
    Builds W (adder n x y c) (Skew W τ (m + m' + (mc + 1)) · fun ω => bit (s ω + t ω + (f ω).val)) := by
  refine (carries_ok n (fun i _ => hx i) (fun i _ => hy i) hc).bind fun r hr => .pure fun i => ?_
  have k : Holds W (τ + i) (mc + 1) (r i) fun ω => carry (bit (s ω)) (bit (t ω)) (f ω) i := by
    by_cases hi : i ≤ n
    · exact hr.1 i hi
    · rw [hr.2 i (by omega)]
      exact .of_zero fun ω => Gates.carry_of_lt ((lt ω).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  exact (((hx i).add (hy i)).add k).le.congr fun ω => (congrFun (Proof.add_bit ..) i).symm
theorem adder_cost (n : ℕ) : Costs (adder n x y c) (n, n) := (carries_cost n).last
/-- A product of `n` factors. It has one term at most, but for `n = 1`. -/
theorem product_ok (n : ℕ) (h : ∀ i < n, Holds W (τ + (i - 1)) m (x i) (u · i)) (le : 1 ≤ W.cap ∧ m ≤ W.cap := by omega) :
    Builds W (product x n) (Holds W (τ + (n - 1)) (if n = 1 then m else 1) · fun ω => ∏ i ∈ range n, u ω i) := by
  induction n with
  | zero => exact .pure .one
  | succ n ih =>
    cases n with
    | zero => exact .pure ((h 0 one_pos).congr fun _ => prod_range_one _)
    | succ n =>
      refine (ih fun i hi => h i (by omega)).bind fun z hz => (hz.mul (h _ (Nat.lt_succ_self _)) (τ + (n + 1)) ?_).imp
        fun w hw => hw.congr fun _ => prod_range_succ ..
      split_ifs <;> omega
theorem product_cost (n : ℕ) : Costs (product x n) (n - 1, n - 1) := by
  induction n with
  | zero => exact .pure
  | succ n ih =>
    cases n with
    | zero => exact .pure
    | succ n => exact ih.bind fun _ => .mul
/-- The bit that says that digits `j` to `j + n` agree. -/
theorem agrees_ok (j n : ℕ) (h : ∀ i ≤ n, Holds W (τ + (i - 2)) m (x (j + i)) (u · (j + i)))
    (le : 1 ≤ W.cap ∧ m + m ≤ W.cap := by omega) :
    Builds W (agrees x j n) (Holds W (τ + (n - 1)) (if n = 1 then m + m else 1) · fun ω => agree (u ω) j (j + n)) :=
  (product_ok n (u := fun ω i => 1 + u ω (j + i) + u ω (j + i + 1)) fun i hi =>
    ((h i hi.le).one_add.add (h (i + 1) hi)).le).imp fun _ z => z.congr fun ω => by
      rw [agree, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
theorem agrees_cost (j n : ℕ) : Costs (agrees x j n) (n - 1, n - 1) := product_cost n
end ExactSeeds.Prep.Wiring
