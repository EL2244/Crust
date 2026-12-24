import MoulinTables.Proof.Engine.Circuits.Kit
import MoulinTables.Statement.Two.Engine.Gates

/-! # The circuits of a kit in two rounds: five alias tables, the bits of the top part of the coin, and the verdict bits -/
noncomputable section
namespace MoulinTables.Two.Run.Kit
open Common Finset Classical Coin
open MoulinCores (byMass)
open MoulinCores.CoinCheck (byMass_eq)
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits
open MoulinTables.Run.Kit (partNames partLayer partForm part_bounds part_reads small_up pickOf past digit_total)
open scoped ENNReal
variable {w t a T n₃ n₄ : ℕ}

/-! ## The masses of the top part, on all cells -/
def padded (n : ℕ) (m : Fin (T + 1) → ℕ) (j : Fin (n + 1)) : ℕ := if h : j.val < T + 1 then m ⟨j, h⟩ else 0
theorem sum_padded {M : Type} [AddCommMonoid M] {n : ℕ} (hn : T ≤ n) (m : Fin (T + 1) → ℕ) (F : ℕ → ℕ → M) (h : ∀ j, F 0 j = 0) :
    ∑ j : Fin (n + 1), F (padded n m j) (min j.val T) = ∑ j : Fin (T + 1), F (m j) j.val := by
  refine (sum_of_injOn (Fin.castLE (by omega)) (Fin.castLE_injective _).injOn (fun _ _ => mem_univ _) (fun j _ hj => ?_) fun j _ => ?_).symm
  · rw [padded, dif_neg fun z => hj ⟨⟨j, z⟩, mem_univ _, rfl⟩, h]
  · show F (m j) j.val = F (if h : j.val < T + 1 then m ⟨j, h⟩ else 0) (min j.val T)
    rw [dif_pos j.2, min_eq_left (Nat.lt_succ_iff.1 j.2)]
theorem padded_total {n N : ℕ} (hn : T ≤ n) {m : Fin (T + 1) → ℕ} (h : ∑ j, m j = N) : ∑ j, padded n m j = N :=
  (sum_padded hn m (fun x _ => x) fun _ => rfl).trans h
theorem mean_padded {n N : ℕ} (hn : T ≤ n) {m : Fin (T + 1) → ℕ} (h : ∑ j, m j = N) (h0 : N ≠ 0) (g : ℕ → ℝ≥0∞) :
    mean (byMass (padded n m)) (fun j => g (min j.val T)) = mean (byMass m) fun j => g j.val := by
  rw [mean, mean, tsum_fintype, tsum_fintype]
  simp only [byMass_eq _ (padded_total hn h) h0, byMass_eq _ h h0]
  exact sum_padded hn m (fun x j => (x : ℝ≥0∞) / N * g j) fun _ => by simp

/-! ## The coin -/
variable (w t a T) in
abbrev Name := Unit ⊕ (Fin 4 ⊕ Fin 27) ⊕ (Fin 4 ⊕ Fin 31) ⊕ (Fin 4 ⊕ Fin 35) ⊕ (Fin w ⊕ Fin t) ⊕ (Fin a ⊕ Fin 44)
variable (w t a) in
abbrev Drawn := Fin (150 + w + t + a)
def name : Name w t a ≃ Drawn w t a := Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
variable (w t a T) in
abbrev Gate := (Big 4 ⊕ Fin 27) ⊕ (Big 4 ⊕ Fin 31) ⊕ (Big 4 ⊕ Fin 35) ⊕ (Big w ⊕ Fin t) ⊕ (Big a ⊕ Fin 44) ⊕ Fin T
variable (w t a) in
abbrev Sources := Bit × Pick 4 27 × Pick 4 31 × Pick 4 35 × Pick w t × Pick a 44
def sources : (Drawn w t a → Bit) ≃ Sources w t a where
  toFun b := (b (name (.inl ())), pickOf fun y => b (name (.inr (.inl y))), pickOf fun y => b (name (.inr (.inr (.inl y)))),
    pickOf fun y => b (name (.inr (.inr (.inr (.inl y))))), pickOf fun y => b (name (.inr (.inr (.inr (.inr (.inl y)))))),
    pickOf fun y => b (name (.inr (.inr (.inr (.inr (.inr y)))))))
  invFun ω m := Sum.elim (fun _ => ω.1) (Sum.elim (Sum.elim ω.2.1.1 ω.2.1.2) (Sum.elim (Sum.elim ω.2.2.1.1 ω.2.2.1.2)
    (Sum.elim (Sum.elim ω.2.2.2.1.1 ω.2.2.2.1.2) (Sum.elim (Sum.elim ω.2.2.2.2.1.1 ω.2.2.2.2.1.2)
      (Sum.elim ω.2.2.2.2.2.1 ω.2.2.2.2.2.2))))) (name.symm m)
  left_inv b := funext fun m => by
    obtain ⟨x, rfl⟩ := name.surjective m
    simp only [Equiv.symm_apply_apply]
    rcases x with x | (x | x) | (x | x) | (x | x) | (x | x) | (x | x) <;> rfl
  right_inv ω := by simp only [Equiv.symm_apply_apply]; rfl
variable (w t a T) in
abbrev Wire := Drawn w t a ⊕ Gate w t a T
def N₀ : Names (Wire w t a T) 4 27 := partNames (fun y => name (.inr (.inl y))) .inl
def N₁ : Names (Wire w t a T) 4 31 := partNames (fun y => name (.inr (.inr (.inl y)))) fun y => .inr (.inl y)
def N₂ : Names (Wire w t a T) 4 35 := partNames (fun y => name (.inr (.inr (.inr (.inl y))))) fun y => .inr (.inr (.inl y))
def N₃ : Names (Wire w t a T) w t := partNames (fun y => name (.inr (.inr (.inr (.inr (.inl y)))))) fun y => .inr (.inr (.inr (.inl y)))
def N₄ : Names (Wire w t a T) a 44 := partNames (fun y => name (.inr (.inr (.inr (.inr (.inr y)))))) fun y => .inr (.inr (.inr (.inr (.inl y))))
/-- The five tables. -/
structure Five (t n₃ n₄ : ℕ) where (T₀ : Table 15 27) (T₁ : Table 15 31) (T₂ : Table 15 35) (T₃ : Table n₃ t) (T₄ : Table n₄ 44)
/-- The sizes that occur. -/
structure Sizes (w t a T n₃ n₄ : ℕ) : Prop where
  (digit : n₃ + 1 = 2 ^ w) (cells : n₄ + 1 = 2 ^ a) (top : T ≤ n₄) (wide : 4 ≤ w ∧ w ≤ 5 ∧ t ≤ 40) (cell : 4 ≤ a ∧ a ≤ 5 ∧ w + t + a ≤ 50)
variable (D : Five t n₃ n₄) (z : Sizes w t a T n₃ n₄)
def aboveForm (i : Fin T) : Quad Unit (Wire w t a T) :=
  .mul (link N₄.carry 44) (N₄.look fun y => past i (number y) + past i (D.T₄.other (.ofNat _ (number y))))
    (N₄.look fun y => past i (D.T₄.other (.ofNat _ (number y))))
def layer : Gate w t a T → ℕ := Sum.elim partLayer (Sum.elim partLayer (Sum.elim partLayer (Sum.elim partLayer (Sum.elim partLayer fun _ => 49))))
variable (w a T) in
@[reducible] def toss : Circuit Unit (Drawn w t a) where
  Gate := Gate w t a T
  layer := layer
  depth := 49
  form := Sum.elim (partForm N₀ D.T₀) (Sum.elim (partForm N₁ D.T₁) (Sum.elim (partForm N₂ D.T₂) (Sum.elim (partForm N₃ D.T₃)
    (Sum.elim (partForm N₄ D.T₄) (aboveForm D)))))
include z in
theorem toss_layered : (toss w a T D).Layered
  | .inl y => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inl y) => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inl y)) => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inr (.inl y))) => have := part_bounds (by have := z.wide; omega) y
    ⟨this.1, this.2.le.trans (show w + t ≤ 49 by have := z.wide; omega), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inr (.inr (.inl y)))) => have := part_bounds (by have := z.cell; omega) y
    ⟨this.1, this.2.le.trans (show a + 44 ≤ 49 by have := z.cell; omega), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inr (.inr (.inr i)))) => by
    have one : 1 ≤ a := by have := z.cell; omega
    have most : a + 44 ≤ 49 := by have := z.cell; omega
    have l (f) : ((N₄ (w := w) (t := t) (a := a) (T := T)).look (Pub := Unit) f).Reads (Under layer 49) :=
      Names.reads_look (fun _ => trivial) (fun S => (part_bounds (t := 44) one (.inl S)).2.trans_le most) f
    exact ⟨show 1 ≤ 49 by norm_num, le_rfl, Quad.reads_mul.2 ⟨reads_link fun j _ => (part_bounds one (.inr j)).2.trans_le most, l _, l _⟩⟩
variable (w a T) in
def lowForm : Fin (4 + (4 + (4 + w)) + 1) → Quad Unit (Wire w t a T) :=
  Fin.cons ⟨[], .var (.inl (name (.inl ())))⟩ (Fin.append (N₀.chosenForm D.T₀ 0) (Fin.append (N₁.chosenForm D.T₁ 0)
    (Fin.append (N₂.chosenForm D.T₂ 0) (N₃.chosenForm D.T₃ 0))))
theorem number_append {m n : ℕ} (x : Fin m → Bit) (y : Fin n → Bit) : number (Fin.append x y) = number x + 2 ^ m * number y := by
  simp only [number, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, mul_sum, pow_add, mul_assoc]
theorem number_cons {n : ℕ} (b : Bit) (x : Fin n → Bit) : number (n := n + 1) (Fin.cons b x) = b.val + 2 * number x := by
  simp only [number, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul, mul_sum, pow_succ]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)
/-- The low part of the coin. -/
def lowOf (ω : Sources w t a) : ℕ := ω.1.val + (2 ^ 1 * (D.T₀.pick ω.2.1).val + (2 ^ 5 * (D.T₁.pick ω.2.2.1).val +
  (2 ^ 9 * (D.T₂.pick ω.2.2.2.1).val + (2 ^ 13 * (D.T₃.pick ω.2.2.2.2.1).val + 0))))
include z in
theorem number_low (b : Drawn w t a → Bit) : number (fun i => (lowForm w a T D i).value () ((toss w a T D).wires () b)) = lowOf D (sources b) := by
  have gate := Circuit.gate_value (toss_layered D z) () b
  have c₀ (i) : (N₀.chosenForm D.T₀ 0 i).value () ((toss w a T D).wires () b) = D.T₀.chosen (sources b).2.1 i :=
    (Names.value_chosen (fun S => gate (.inl (.inl S))) (fun i => gate (.inl (.inr i))) _ i).trans (by rw [Lin.value_zero, add_zero]; rfl)
  have c₁ (i) : (N₁.chosenForm D.T₁ 0 i).value () ((toss w a T D).wires () b) = D.T₁.chosen (sources b).2.2.1 i :=
    (Names.value_chosen (fun S => gate (.inr (.inl (.inl S)))) (fun i => gate (.inr (.inl (.inr i)))) _ i).trans (by rw [Lin.value_zero, add_zero]; rfl)
  have c₂ (i) : (N₂.chosenForm D.T₂ 0 i).value () ((toss w a T D).wires () b) = D.T₂.chosen (sources b).2.2.2.1 i :=
    (Names.value_chosen (fun S => gate (.inr (.inr (.inl (.inl S))))) (fun i => gate (.inr (.inr (.inl (.inr i))))) _ i).trans
      (by rw [Lin.value_zero, add_zero]; rfl)
  have c₃ (i) : (N₃.chosenForm D.T₃ 0 i).value () ((toss w a T D).wires () b) = D.T₃.chosen (sources b).2.2.2.2.1 i :=
    (Names.value_chosen (fun S => gate (.inr (.inr (.inr (.inl (.inl S)))))) (fun i => gate (.inr (.inr (.inr (.inl (.inr i)))))) _ i).trans
      (by rw [Lin.value_zero, add_zero]; rfl)
  have y : (Quad.mk [] (.var (.inl (name (.inl ())))) : Quad Unit (Wire w t a T)).value () ((toss w a T D).wires () b) = (sources b).1 := by
    simp only [Quad.value, List.map_nil, List.sum_nil, zero_add, Lin.value_var]; rfl
  have e : (fun i => (lowForm w a T D i).value () ((toss w a T D).wires () b)) = Fin.cons (sources b).1 (Fin.append (D.T₀.chosen (sources b).2.1)
      (Fin.append (D.T₁.chosen (sources b).2.2.1) (Fin.append (D.T₂.chosen (sources b).2.2.2.1) (D.T₃.chosen (sources b).2.2.2.2.1)))) := by
    funext i
    refine Fin.cases y (Fin.addCases (m := 4) (fun i => ?_) (Fin.addCases (m := 4) (fun i => ?_) (Fin.addCases (m := 4) (fun i => ?_) fun i => ?_))) i <;>
      simp only [lowForm, Fin.cons_succ, Fin.append_left, Fin.append_right]
    exacts [c₀ i, c₁ i, c₂ i, c₃ i]
  rw [e, number_cons, number_append, number_append, number_append, D.T₀.number_chosen (a := 4) rfl, D.T₁.number_chosen (a := 4) rfl,
    D.T₂.number_chosen (a := 4) rfl, D.T₃.number_chosen z.digit, lowOf]
  ring
include z in
theorem above_value (b : Drawn w t a → Bit) (i : Fin T) :
    (toss w a T D).wires () b (.inr (.inr (.inr (.inr (.inr (.inr i)))))) = past i (D.T₄.pick (sources b).2.2.2.2.2) := by
  have gate := Circuit.gate_value (toss_layered D z) () b
  have hp := fun S => gate (.inr (.inr (.inr (.inr (.inl (.inl S))))))
  have c := value_below (x := (toss w a T D).wires () b) (π := ()) (cmp := N₄.cmp) (name := N₄.carry)
    (K := fun i => N₄.look fun y => bitAt (D.T₄.keep (.ofNat _ (number y))) i) (fun i => Names.value_look (N := N₄) hp _)
    (fun i => gate (.inr (.inr (.inr (.inr (.inl (.inr i))))))) 44 le_rfl
  refine (gate _).trans (Quad.value_mul.trans ?_)
  rw [Names.value_look (N := N₄) hp, Names.value_look (N := N₄) hp, c, below_eq, low_bitAt, Nat.mod_eq_of_lt (Fin.is_lt _), ← number_eq]
  have e : (Fin.ofNat (n₄ + 1) (number (sources b).2.2.2.2.2.1)).val = number (sources b).2.2.2.2.2.1 := Nat.mod_eq_of_lt (z.cells ▸ number_lt _)
  have two : ∀ x y : Bit, 1 * (x + y) + y = x := by decide
  show (if number (sources b).2.2.2.2.2.2 < D.T₄.keep (.ofNat _ (number (sources b).2.2.2.2.2.1)) then 1 else 0) *
    (past i (number (sources b).2.2.2.2.2.1) + past i (D.T₄.other (.ofNat _ (number (sources b).2.2.2.2.2.1)))) +
      past i (D.T₄.other (.ofNat _ (number (sources b).2.2.2.2.2.1))) = _
  unfold Table.pick
  simp only []
  split_ifs
  · rw [two, e]
  · rw [zero_mul, zero_add]
theorem card_over (m : ℕ) : #{i : Fin T | past i m = 1} = min m T := by
  rw [min_comm, ← Fin.card_filter_val_lt]
  exact congrArg card (filter_congr fun i _ => by unfold past; split_ifs with h <;> simp [h])
include z in
/-- The two parts of the coin have the distribution of the five tables. -/
theorem coin_law {m₀ m₁ m₂ : Fin 16 → ℕ} {m₃ : Fin (n₃ + 1) → ℕ} {m₄ : Fin (T + 1) → ℕ} {N : ℕ} (h₀ : D.T₀.Draws m₀) (h₁ : D.T₁.Draws m₁)
    (h₂ : D.T₂.Draws m₂) (h₃ : D.T₃.Draws m₃) (h₄ : D.T₄.Draws (padded n₄ m₄)) (total : ∑ j, m₄ j = N) (h0 : N ≠ 0) (g : ℕ × ℕ → ℝ≥0∞) :
    mean (unif (Drawn w t a → Bit)) (fun b => g (lowOf D (sources b), min (D.T₄.pick (sources b).2.2.2.2.2).val T)) =
      mean (unif (Fin 2)) fun b => mean (byMass m₀) fun j₀ => mean (byMass m₁) fun j₁ => mean (byMass m₂) fun j₂ => mean (byMass m₃) fun j₃ =>
        mean (byMass m₄) fun j => g (b.val + (2 ^ 1 * j₀.val + (2 ^ 5 * j₁.val + (2 ^ 9 * j₂.val + (2 ^ 13 * j₃.val + 0)))), j.val) := by
  refine (mean_unif_congr sources fun ω => g (lowOf D ω, min (D.T₄.pick ω.2.2.2.2.2).val T)).trans ?_
  have pick {n t a : ℕ} {β : Type} [Fintype β] [Nonempty β] (T : Table n t) (h : n + 1 = 2 ^ a) {w} (hT : T.Draws w) (G : Fin (n + 1) → β → ℝ≥0∞) :
      mean (unif (Pick a t × β)) (fun ω => G (T.pick ω.1) ω.2) = mean (byMass w) fun j => mean (unif β) (G j) := by
    rw [mean_unif_prod, ← hT, ← T.mean_pick h]
  refine (mean_unif_prod _).trans (mean_congr _ fun b _ => ?_)
  refine (pick D.T₀ (a := 4) rfl h₀ fun j₀ (ω : Pick 4 31 × Pick 4 35 × Pick w t × Pick a 44) => g (b.val + (2 ^ 1 * j₀.val +
    (2 ^ 5 * (D.T₁.pick ω.1).val + (2 ^ 9 * (D.T₂.pick ω.2.1).val + (2 ^ 13 * (D.T₃.pick ω.2.2.1).val + 0)))),
      min (D.T₄.pick ω.2.2.2).val T)).trans (mean_congr _ fun j₀ _ => ?_)
  refine (pick D.T₁ (a := 4) rfl h₁ fun j₁ (ω : Pick 4 35 × Pick w t × Pick a 44) => g (b.val + (2 ^ 1 * j₀.val +
    (2 ^ 5 * j₁.val + (2 ^ 9 * (D.T₂.pick ω.1).val + (2 ^ 13 * (D.T₃.pick ω.2.1).val + 0)))),
      min (D.T₄.pick ω.2.2).val T)).trans (mean_congr _ fun j₁ _ => ?_)
  refine (pick D.T₂ (a := 4) rfl h₂ fun j₂ (ω : Pick w t × Pick a 44) => g (b.val + (2 ^ 1 * j₀.val +
    (2 ^ 5 * j₁.val + (2 ^ 9 * j₂.val + (2 ^ 13 * (D.T₃.pick ω.1).val + 0)))), min (D.T₄.pick ω.2).val T)).trans (mean_congr _ fun j₂ _ => ?_)
  refine (pick D.T₃ z.digit h₃ fun j₃ (ω : Pick a 44) => g (b.val + (2 ^ 1 * j₀.val +
    (2 ^ 5 * j₁.val + (2 ^ 9 * j₂.val + (2 ^ 13 * j₃.val + 0)))), min (D.T₄.pick ω).val T)).trans (mean_congr _ fun j₃ _ => ?_)
  exact ((D.T₄.mean_pick z.cells fun j => g (_, min j.val T)).trans (congrArg (mean · fun j => g (_, min j.val T)) h₄)).trans
    (mean_padded z.top total h0 fun m => g (_, m))
theorem part_small {I G : Type} {n a t : ℕ} (N : Names (I ⊕ G) a t) (T : Table n t) (h : a ≤ 5) : ∀ y, (partForm N T y).Small 64 64 :=
  have h' : 2 ^ a ≤ 64 := (Nat.pow_le_pow_right two_pos h).trans (by norm_num)
  fun
  | .inl S => small_up (Names.small_prod S) (by norm_num) h'
  | .inr j => small_up (Names.small_carry j) (by norm_num) h'
include z in
theorem toss_within : (toss w a T D).Within 400 60 64 64 := by
  have p (x : ℕ) (h : x ≤ 5) : 2 ^ x ≤ 32 := (Nat.pow_le_pow_right two_pos h).trans (by norm_num)
  have := z.wide; have := z.cell; have := z.top; have := z.cells; have := p w (by omega); have := p a (by omega)
  refine ⟨(Fintype.card_congr (.refl (Gate w t a T))).trans_le ?_, show 49 ≤ 60 by norm_num, ?_⟩
  · simp only [Fintype.card_sum, card_big, Fintype.card_fin]; omega
  · rintro (y | y | y | y | y | i)
    iterate 5 exact part_small _ _ (by omega) y
    have l (f) : ((N₄ (w := w) (t := t) (a := a) (T := T)).look (Pub := Unit) f).len ≤ 64 := by
      have := Names.len_look (Pub := Unit) (N := N₄ (w := w) (t := t) (a := a) (T := T)) f; omega
    exact Quad.small_mul (by norm_num) ((len_link ..).trans (by norm_num)) (l _) (l _)
include z in
theorem low_small (i) : (lowForm w a T D i).Small 64 64 := by
  have : 2 ^ w ≤ 64 := (Nat.pow_le_pow_right two_pos z.wide.2.1).trans (by norm_num)
  refine Fin.cases ⟨Nat.zero_le _, nofun, show 1 ≤ 64 by norm_num⟩ (Fin.addCases (m := 4) (fun i => ?_)
    (Fin.addCases (m := 4) (fun i => ?_) (Fin.addCases (m := 4) (fun i => ?_) fun i => ?_))) i <;>
    simp only [lowForm, Fin.cons_succ, Fin.append_left, Fin.append_right]
  iterate 3 exact small_up (Names.small_chosen (Nat.zero_le _) i) (by norm_num) (by norm_num)
  exact small_up (Names.small_chosen (Nat.zero_le _) i) (by norm_num) this

/-! ## The cells and the verdict bits -/
variable (a T n₄) in
abbrev CellBit := (Fin a ⊕ Fin T) ⊕ (Big a ⊕ Fin (n₄ + 1))
def top (i : Fin a) : Lin Unit (CellBit a T n₄) := .var (.inl (.inl i))
def monomial (S : Big a) : CellBit a T n₄ := .inr (.inl S)
/-- The bit that is 1 in the cell `c` alone. -/
def hot (c : Fin (n₄ + 1)) : Lin Unit (CellBit a T n₄) := anyLin (fun _ y => if c.val = number y then 1 else 0) (prodLin top monomial)
/-- The bit that says that the top part of the coin reaches `T - d`. -/
def reach (d : ℤ) : Lin Unit (CellBit a T n₄) := if h : d.toNat < T then .var (.inl (.inr ⟨T - 1 - d.toNat, by omega⟩)) else .con 1
def verdictForm (k : ℕ) (j : Fin (n₄ + 1)) : Quad Unit (CellBit a T n₄) :=
  ⟨(List.finRange (n₄ + 1)).map fun c => (hot c, reach (((c.val : ℤ) - j.val - k - 1) % (n₄ + 1 : ℕ))), 0⟩
variable (a T n₄) in
@[reducible] def cells (k : ℕ) : Circuit Unit (Fin a ⊕ Fin T) where
  Gate := Big a ⊕ Fin (n₄ + 1)
  layer := Sum.elim (fun S => #S.1 - 1) fun _ => 5
  depth := 5
  form := Sum.elim (prodForm top monomial) (verdictForm k)
variable {k : ℕ}
include z in
theorem cells_layered : (cells a T n₄ k).Layered
  | .inl S => by
    have := Big.le S; have := z.cell
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ 5 by omega, reads_prodForm (fun _ => (Lin.reads_var _).2 trivial)
      fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inr j => ⟨show 1 ≤ 5 by norm_num, le_rfl, fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨reads_anyLin fun S => reads_prodLin (fun _ => (Lin.reads_var _).2 trivial)
        fun h => show #S - 1 < 5 by have := Big.le ⟨S, h⟩; have := z.cell; simp only at *; omega, ?_⟩
      unfold reach; split_ifs
      exacts [(Lin.reads_var _).2 trivial, Lin.reads_con _], Lin.reads_zero⟩
include z in
theorem verdict_value (β : Fin a → Bit) (m : ℕ) (j : Fin (n₄ + 1)) : (cells a T n₄ k).wires () (Sum.elim β fun i => past i m) (.inr (.inr j)) =
    if 0 ≤ ((number β : ℤ) - j.val - k - 1) % (n₄ + 1 : ℕ) - T + (min m T : ℕ) then 1 else 0 := by
  have gate := Circuit.gate_value (cells_layered (k := k) z) () (Sum.elim β fun i => past i m)
  have h (c) : (hot c).value () ((cells a T n₄ k).wires () (Sum.elim β fun i => past i m)) = if c.val = number β then 1 else 0 :=
    value_anyLin fun S => (value_prodLin (fun S => gate (.inl S)) S).trans (prod_congr rfl fun _ _ => Lin.value_var _)
  have r (d : ℤ) (h0 : 0 ≤ d) : (reach d).value () ((cells a T n₄ k).wires () (Sum.elim β fun i => past i m)) =
      if 0 ≤ d - T + (min m T : ℕ) then 1 else 0 := by
    unfold reach; split_ifs with a b b
    · rw [Lin.value_var]; exact if_pos (show T - 1 - d.toNat < m by omega)
    · rw [Lin.value_var]; exact if_neg (show ¬ T - 1 - d.toNat < m by omega)
    · exact Lin.value_con _
    · omega
  refine (gate _).trans ?_
  show (verdictForm k j).value () _ = _
  rw [verdictForm, Quad.value, Lin.value_zero, add_zero, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp, h, ite_mul, one_mul, zero_mul]
  refine (sum_eq_single (⟨number β, z.cells ▸ number_lt β⟩ : Fin (n₄ + 1)) (fun c _ e => if_neg fun y => e (Fin.ext y)) (by simp)).trans
    ((if_pos rfl).trans ?_)
  exact r _ (Int.emod_nonneg _ (by exact_mod_cast Nat.succ_ne_zero n₄))
include z in
theorem cells_within : (cells a T n₄ k).Within 64 8 64 64 := by
  have := z.cell; have := z.cells
  have p : 2 ^ a ≤ 32 := (Nat.pow_le_pow_right two_pos z.cell.2.1).trans (by norm_num)
  refine ⟨(Fintype.card_congr (.refl (Big a ⊕ Fin (n₄ + 1)))).trans_le ?_, show 5 ≤ 8 by norm_num, ?_⟩
  · simp only [Fintype.card_sum, card_big, Fintype.card_fin]; omega
  · rintro (S | j)
    · exact small_prodForm (by norm_num) (by norm_num) (fun _ => (Lin.len_var _).trans_le (by norm_num)) S
    · refine ⟨((List.length_map _).trans List.length_finRange).trans_le (by omega), fun x hx => ?_, Nat.zero_le _⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨(len_anyLin_le (by simp [prodLin]) (len_prodLin le_rfl fun _ => (Lin.len_var _).le)).trans (by omega), ?_⟩
      show (reach _).len ≤ 64
      unfold reach; split_ifs <;> simp

/-! ## The three rows -/
/-- Five tables give the coin of a row with four digits. -/
theorem tables (r : Row) {w t a n₃ n₄ : ℕ} (z : Sizes w t a r.top n₃ n₄) (e : n₃ = 2 ^ w - 1) (d : r.digits = [(4, 27), (4, 31), (4, 35), (w, t)])
    (c : r.cells = n₄ + 1) : ∃ D : Five t n₃ n₄,
      (Common.unif (Drawn w t a → Bit)).map (fun b => (lowOf D (sources b), min (D.T₄.pick (sources b).2.2.2.2.2).val r.top)) = r.coin := by
  subst e
  have chain := (rowOk r).2.1
  rw [d] at chain
  have four : ∃ x₀ x₁ x₂ x₃ l, lowData r = x₀ :: x₁ :: x₂ :: x₃ :: l := by
    generalize lowData r = l at chain
    rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, l⟩⟩⟩⟩
    exacts [chain.elim, chain.2.2.elim, chain.2.2.2.2.elim, chain.2.2.2.2.2.2.elim, ⟨_, _, _, _, _, rfl⟩]
  obtain ⟨x₀, x₁, x₂, x₃, l, four⟩ := four
  rw [four] at chain
  obtain ⟨T₀, h₀⟩ := exists_table 15 27 (r.digitMasses 1 4 27) ((digit_total chain).trans (by norm_num))
  obtain ⟨T₁, h₁⟩ := exists_table 15 31 (r.digitMasses 5 4 31) ((digit_total chain.2.2).trans (by norm_num))
  obtain ⟨T₂, h₂⟩ := exists_table 15 35 (r.digitMasses 9 4 35) ((digit_total chain.2.2.2.2).trans (by norm_num))
  obtain ⟨T₃, h₃⟩ := exists_table (2 ^ w - 1) t (r.digitMasses 13 w t) ((digit_total chain.2.2.2.2.2.2).trans (by rw [z.digit, pow_add]))
  have high := (totals r).2.2
  obtain ⟨T₄, h₄⟩ := exists_table n₄ 44 (padded n₄ r.highMasses) ((padded_total z.top high).trans (by rw [c, mul_comm]))
  refine ⟨⟨T₀, T₁, T₂, T₃, T₄⟩, ext_mean fun g => ?_⟩
  rw [mean_map]
  refine (coin_law ⟨T₀, T₁, T₂, T₃, T₄⟩ z h₀ h₁ h₂ h₃ h₄ high (by rw [c]; positivity) g).trans ?_
  simp only [Row.coin, d, Row.above, mean_bind', mean_pure', Nat.reduceAdd]
  rfl

variable (w a T) in
/-- The bits whose count is the top part of the coin. -/
def aboveLin (i : Fin T) : Lin Unit (Wire w t a T) := .var (.inr (.inr (.inr (.inr (.inr (.inr i))))))
include z in
theorem above_eq (b) : (fun i => (aboveLin w a T i).value () ((toss w a T D).wires () b)) = fun i : Fin T => past i (D.T₄.pick (sources b).2.2.2.2.2) :=
  funext fun i => (Lin.value_var _).trans (above_value D z b i)
include z in
theorem coin_eq (b) : (number fun i => (lowForm w a T D i).value () ((toss w a T D).wires () b),
    #{i | (aboveLin w a T i).value () ((toss w a T D).wires () b) = 1}) = (lowOf D (sources b), min (D.T₄.pick (sources b).2.2.2.2.2).val T) := by
  refine Prod.ext (number_low D z b) ((congrArg card (filter_congr fun i _ => ?_)).trans (card_over _))
  rw [congrFun (above_eq D z b) i]
include z in
theorem verdict_eq (b) (β : Fin a → Bit) (j : Fin (n₄ + 1)) :
    (Lin.var (.inr (.inr j)) : Lin Unit (CellBit a T n₄)).value () ((cells a T n₄ k).wires ()
      (Sum.elim β fun i => (aboveLin w a T i).value () ((toss w a T D).wires () b))) =
    if 0 ≤ ((number β : ℤ) - j.val - k - 1) % (n₄ + 1 : ℕ) - T + (min (D.T₄.pick (sources b).2.2.2.2.2).val T : ℕ) then 1 else 0 := by
  rw [above_eq D z b, Lin.value_var, verdict_value z]
theorem verdict_form {x x' y y' k k' G n T c c' : ℕ} (hx : x' = x) (hy : y' = y) (hk : k' = k) (hG : G = n + 1) (hc : c' = c) (hT : T + k = n) :
    (if 0 ≤ ((x : ℤ) - y - k - 1) % (n + 1 : ℕ) - T + c then 1 else 0 : Bit) = if 0 ≤ ((x' : ℤ) - y' - k' - 1) % G + k' - G + 1 + c' then 1 else 0 := by
  subst hx hy hk hG hc
  exact if_congr (by omega) rfl rfl

/-- The circuits of this row, from five tables. -/
@[reducible] def kitTwo (D : Five 40 31 15) : KitCircuit .two := ⟨150 + 5 + 40 + 4, toss 5 4 Row.two.top D, lowForm 5 4 Row.two.top D,
  aboveLin (t := 40) 5 4 Row.two.top, cells 4 Row.two.top 15 1, fun j => .var (.inr (.inr j))⟩
theorem kit_two : ∃ c : KitCircuit .two, c.Ok ∧ c.Counted := by
  have z : Sizes 5 40 4 Row.two.top 31 15 := ⟨rfl, rfl, by decide, by decide, by decide⟩
  obtain ⟨D, law⟩ := tables .two z rfl rfl rfl
  have coin (b) : (kitTwo D).coin b = _ := coin_eq D z b
  refine ⟨kitTwo D, ⟨⟨toss_layered D z, cells_layered z⟩, (congrArg (PMF.map · _) (funext coin)).trans law, fun b β j => ?_⟩,
    show 150 + 5 + 40 + 4 ≤ 200 by norm_num, toss_within D z, low_small D z, fun _ => show 1 ≤ 64 by norm_num, cells_within z, fun _ => le_rfl⟩
  exact (verdict_eq D z b β j).trans (verdict_form rfl rfl rfl rfl (congrArg Prod.snd (coin b)) rfl)
/-- The circuits of this row, from five tables. -/
@[reducible] def kitFine (D : Five 39 15 31) : KitCircuit .twoFine := ⟨150 + 4 + 39 + 5, toss 4 5 Row.twoFine.top D, lowForm 4 5 Row.twoFine.top D,
  aboveLin (t := 39) 4 5 Row.twoFine.top, cells 5 Row.twoFine.top 31 1, fun j => .var (.inr (.inr j))⟩
theorem kit_twoFine : ∃ c : KitCircuit .twoFine, c.Ok ∧ c.Counted := by
  have z : Sizes 4 39 5 Row.twoFine.top 15 31 := ⟨rfl, rfl, by decide, by decide, by decide⟩
  obtain ⟨D, law⟩ := tables .twoFine z rfl rfl rfl
  have coin (b) : (kitFine D).coin b = _ := coin_eq D z b
  refine ⟨kitFine D, ⟨⟨toss_layered D z, cells_layered z⟩, (congrArg (PMF.map · _) (funext coin)).trans law, fun b β j => ?_⟩,
    show 150 + 4 + 39 + 5 ≤ 200 by norm_num, toss_within D z, low_small D z, fun _ => show 1 ≤ 64 by norm_num, cells_within z, fun _ => le_rfl⟩
  exact (verdict_eq D z b β j).trans (verdict_form rfl rfl rfl rfl (congrArg Prod.snd (coin b)) rfl)
/-- The circuits of this row, from five tables. -/
@[reducible] def kitSmall (D : Five 39 15 31) : KitCircuit .twoSmall := ⟨150 + 4 + 39 + 5, toss 4 5 Row.twoSmall.top D, lowForm 4 5 Row.twoSmall.top D,
  aboveLin (t := 39) 4 5 Row.twoSmall.top, cells 5 Row.twoSmall.top 31 1, fun j => .var (.inr (.inr j))⟩
theorem kit_twoSmall : ∃ c : KitCircuit .twoSmall, c.Ok ∧ c.Counted := by
  have z : Sizes 4 39 5 Row.twoSmall.top 15 31 := ⟨rfl, rfl, by decide, by decide, by decide⟩
  obtain ⟨D, law⟩ := tables .twoSmall z rfl rfl rfl
  have coin (b) : (kitSmall D).coin b = _ := coin_eq D z b
  refine ⟨kitSmall D, ⟨⟨toss_layered D z, cells_layered z⟩, (congrArg (PMF.map · _) (funext coin)).trans law, fun b β j => ?_⟩,
    show 150 + 4 + 39 + 5 ≤ 200 by norm_num, toss_within D z, low_small D z, fun _ => show 1 ≤ 64 by norm_num, cells_within z, fun _ => le_rfl⟩
  exact (verdict_eq D z b β j).trans (verdict_form rfl rfl rfl rfl (congrArg Prod.snd (coin b)) rfl)

end MoulinTables.Two.Run.Kit
