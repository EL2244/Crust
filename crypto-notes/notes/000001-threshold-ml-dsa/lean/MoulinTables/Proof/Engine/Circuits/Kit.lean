import MoulinTables.Proof.Engine.Circuits.Place

/-! # The circuits of a kit: four alias tables, the bits of the top part of the coin, and the verdict bits -/
noncomputable section
namespace MoulinTables.Run.Kit
open Common Finset Classical Coin
open MoulinCores (byMass)
open MoulinCores.CoinCheck (lo hi encl byMass_eq)
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits
open scoped ENNReal

/-! ## Totals and tables -/
theorem digit_total {r : Row} {s d l x xs e e'} (c : Chain (circleQ r) s (d :: l) (x :: xs) e e') : ∑ j, r.digitMasses s d.1 d.2 j = 2 ^ (d.1 + d.2) := by
  obtain ⟨listed, step, -⟩ := c
  have hr : ratio r ^ 2 ^ s = Real.exp (-((2 ^ s * circleQ r / 2 ^ 22 : ℚ) : ℝ)) := by rw [ratio_pow]; push_cast; rw [circle_cast]
  obtain ⟨hl, hh⟩ := encl step.1 step.2.1
  rw [← hr] at hl hh
  have l0 : (0 : ℝ) < lo (2 ^ s * circleQ r / 2 ^ 22) := by exact_mod_cast step.2.2.1
  have masses : r.digitMasses s d.1 d.2 = fun j => x.1.getD j.val 0 := by
    have e (j : Fin (2 ^ d.1 - 1 + 1)) : Real.exp (-(2 ^ s * j.val * r.circle / 2 ^ 22)) = (ratio r ^ 2 ^ s) ^ j.val := by
      rw [← pow_mul, ratio_pow]; push_cast; rfl
    simp only [Row.digitMasses, e]
    refine listed.eq fun j => ?_
    rw [Fin.sum_univ_eq_sum_range fun i => (ratio r ^ 2 ^ s) ^ i]
    push_cast
    generalize ratio r ^ 2 ^ s = R at hl hh
    generalize ((lo (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = a at hl l0
    generalize ((hi (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = b at hh
    have R0 := l0.trans_le hl
    have pos (y : ℝ) (hy : 0 < y) : 0 < ∑ i ∈ range (2 ^ d.1 - 1 + 1), y ^ i := sum_pos (fun _ _ => pow_pos hy _) (by simp)
    have := pos R R0; have := pos a l0; have := (R0.trans_le hh).le
    constructor <;> gcongr
  rw [masses, listed.sum]
theorem digit_totals : ∑ j, Row.three.digitMasses 1 4 27 j = 2 ^ 31 ∧ ∑ j, Row.three.digitMasses 5 5 32 j = 2 ^ 37 ∧
    ∑ j, Row.three.digitMasses 10 5 37 j = 2 ^ 42 :=
  have c := (rowOk .three).2.1
  ⟨digit_total c, digit_total c.2.2, digit_total c.2.2.2.2⟩
/-- The masses of the top part, on 128 cells. -/
def padded (j : Fin 128) : ℕ := if h : j.val < 124 then Row.three.highMasses ⟨j, h⟩ else 0
theorem sum_padded {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) (h : ∀ j, F 0 j = 0) :
    ∑ j : Fin 128, F (padded j) (min j.val 123) = ∑ j : Fin 124, F (Row.three.highMasses j) j.val := by
  rw [Fin.sum_univ_add (a := 124) (b := 4), sum_eq_zero (s := univ) (f := fun j : Fin 4 => F (padded (Fin.natAdd 124 j)) _)
    fun j _ => by rw [padded, dif_neg (by simp), h], add_zero]
  exact sum_congr rfl fun j _ => by
    rw [padded, dif_pos (show (Fin.castAdd 4 j).val < 124 from j.2), min_eq_left (show (Fin.castAdd 4 j).val ≤ 123 from Nat.lt_succ_iff.1 j.2)]; rfl
theorem high_total : ∑ j : Fin 124, Row.three.highMasses j = 2 ^ 51 := (totals .three).2.2.trans (by norm_num [Row.cells])
theorem padded_total : ∑ j, padded j = 2 ^ 51 := (sum_padded (fun m _ => m) fun _ => rfl).trans high_total
theorem mean_padded (g : ℕ → ℝ≥0∞) : mean (byMass padded) (fun j => g (min j.val 123)) = mean (byMass Row.three.highMasses) fun j => g j.val := by
  rw [mean, mean, tsum_fintype, tsum_fintype]
  simp only [byMass_eq _ padded_total (by positivity), byMass_eq (n := Row.three.top) _ high_total (by positivity)]
  exact sum_padded (fun m j => (m : ℝ≥0∞) / (2 ^ 51 : ℕ) * g j) fun _ => by simp

/-! ## One table inside a circuit -/
section Part
variable {I G : Type} {n a t : ℕ}
def partNames (i : Fin a ⊕ Fin t → I) (g : Big a ⊕ Fin t → G) : Names (I ⊕ G) a t :=
  ⟨fun j => .inl (i (.inl j)), fun j => .inl (i (.inr j)), fun S => .inr (g (.inl S)), fun j => .inr (g (.inr j))⟩
def partLayer : Big a ⊕ Fin t → ℕ | .inl S => #S.1 - 1 | .inr j => a + j
def partForm (N : Names (I ⊕ G) a t) (T : Table n t) : Big a ⊕ Fin t → Quad Unit (I ⊕ G) | .inl S => N.prodForm S | .inr j => N.carryForm T j
theorem part_bounds (ha : 1 ≤ a) : ∀ y : Big a ⊕ Fin t, 1 ≤ partLayer y ∧ partLayer y < a + t
  | .inl S => by have := Big.le S; exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 < a + t by omega⟩
  | .inr j => ⟨show 1 ≤ a + j.val by omega, show a + j.val < a + t by omega⟩
theorem part_reads {i : Fin a ⊕ Fin t → I} {g : Big a ⊕ Fin t → G} {layer : G → ℕ} (h : ∀ y, layer (g y) = partLayer y) (T : Table n t) :
    ∀ y, (partForm (partNames i g) T y).Reads (Under layer (partLayer y))
  | .inl S => Names.reads_prod (fun _ => trivial) fun S' e => show layer (g (.inl S')) < #S.1 - 1 by
      rw [h]; have := S'.2; show #S'.1 - 1 < _; omega
  | .inr j => Names.reads_carry (fun _ => trivial) (fun S => show layer (g (.inl S)) < a + j.val by
      rw [h]; have := Big.le S; show #S.1 - 1 < _; omega) (fun _ => trivial) fun k e => show layer (g (.inr k)) < a + j.val by
      rw [h]; show a + k.val < _; omega
theorem small_up {V : Type} {φ : Quad Unit V} {k m k' m'} (s : φ.Small k m) (h₁ : k ≤ k') (h : m ≤ m') : φ.Small k' m' :=
  ⟨s.1.trans h₁, fun x hx => ⟨(s.2.1 x hx).1.trans h, (s.2.1 x hx).2.trans h⟩, s.2.2.trans h⟩
theorem part_small (N : Names (I ⊕ G) a t) (T : Table n t) (h : 2 ^ a ≤ 128) : ∀ y, (partForm N T y).Small 128 128
  | .inl S => small_up (Names.small_prod S) (by norm_num) h
  | .inr j => small_up (Names.small_carry j) (by norm_num) h
end Part

/-! ## The coin -/
abbrev Name := Unit ⊕ (Fin 4 ⊕ Fin 27) ⊕ (Fin 5 ⊕ Fin 32) ⊕ (Fin 5 ⊕ Fin 37) ⊕ (Fin 7 ⊕ Fin 44)
def name : Name ≃ Fin 162 := Fintype.equivFinOfCardEq (by simp)
abbrev Gate := (Big 4 ⊕ Fin 27) ⊕ (Big 5 ⊕ Fin 32) ⊕ (Big 5 ⊕ Fin 37) ⊕ (Big 7 ⊕ Fin 44) ⊕ Fin 123
abbrev Sources := Bit × Pick 4 27 × Pick 5 32 × Pick 5 37 × Pick 7 44
def pickOf {a t : ℕ} (f : Fin a ⊕ Fin t → Bit) : Pick a t := (fun i => f (.inl i), fun i => f (.inr i))
def sources : (Fin 162 → Bit) ≃ Sources where
  toFun b := (b (name (.inl ())), pickOf fun y => b (name (.inr (.inl y))), pickOf fun y => b (name (.inr (.inr (.inl y)))),
    pickOf fun y => b (name (.inr (.inr (.inr (.inl y))))), pickOf fun y => b (name (.inr (.inr (.inr (.inr y))))))
  invFun ω m := Sum.elim (fun _ => ω.1) (Sum.elim (Sum.elim ω.2.1.1 ω.2.1.2) (Sum.elim (Sum.elim ω.2.2.1.1 ω.2.2.1.2)
    (Sum.elim (Sum.elim ω.2.2.2.1.1 ω.2.2.2.1.2) (Sum.elim ω.2.2.2.2.1 ω.2.2.2.2.2)))) (name.symm m)
  left_inv b := funext fun m => by
    obtain ⟨x, rfl⟩ := name.surjective m
    simp only [Equiv.symm_apply_apply]
    rcases x with x | (x | x) | (x | x) | (x | x) | (x | x) <;> rfl
  right_inv ω := by simp only [Equiv.symm_apply_apply]; rfl
def N₀ : Names (Fin 162 ⊕ Gate) 4 27 := partNames (fun y => name (.inr (.inl y))) .inl
def N₁ : Names (Fin 162 ⊕ Gate) 5 32 := partNames (fun y => name (.inr (.inr (.inl y)))) fun y => .inr (.inl y)
def N₂ : Names (Fin 162 ⊕ Gate) 5 37 := partNames (fun y => name (.inr (.inr (.inr (.inl y))))) fun y => .inr (.inr (.inl y))
def N₃ : Names (Fin 162 ⊕ Gate) 7 44 := partNames (fun y => name (.inr (.inr (.inr (.inr y))))) fun y => .inr (.inr (.inr (.inl y)))
/-- The four tables. -/
structure Four where (T₀ : Table 15 27) (T₁ : Table 31 32) (T₂ : Table 31 37) (T₃ : Table 127 44)
variable (D : Four)
def past (i m : ℕ) : Bit := if i < m then 1 else 0
def aboveForm (i : Fin 123) : Quad Unit (Fin 162 ⊕ Gate) :=
  .mul (link N₃.carry 44) (N₃.look fun y => past i (number y) + past i (D.T₃.other (.ofNat _ (number y))))
    (N₃.look fun y => past i (D.T₃.other (.ofNat _ (number y))))
def layer : Gate → ℕ := Sum.elim partLayer (Sum.elim partLayer (Sum.elim partLayer (Sum.elim partLayer fun _ => 51)))
@[reducible] def toss : Circuit Unit (Fin 162) where
  Gate := Gate
  layer := layer
  depth := 51
  form := Sum.elim (partForm N₀ D.T₀) (Sum.elim (partForm N₁ D.T₁) (Sum.elim (partForm N₂ D.T₂) (Sum.elim (partForm N₃ D.T₃) (aboveForm D))))
theorem toss_layered : (toss D).Layered
  | .inl y => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inl y) => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inl y)) => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le.trans (by norm_num), part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inr (.inl y))) => have := part_bounds (by norm_num) y
    ⟨this.1, this.2.le, part_reads (layer := layer) (fun _ => rfl) _ y⟩
  | .inr (.inr (.inr (.inr i))) => by
    have l (f) : (N₃.look (Pub := Unit) f).Reads (Under layer 51) :=
      Names.reads_look (fun _ => trivial) (fun S => (part_bounds (t := 44) (by norm_num) (.inl S)).2) f
    exact ⟨show 1 ≤ 51 by norm_num, le_rfl, Quad.reads_mul.2 ⟨reads_link fun j _ => (part_bounds (a := 7) (by norm_num) (.inr j)).2, l _, l _⟩⟩
def lowForm : Fin 15 → Quad Unit (Fin 162 ⊕ Gate) :=
  Fin.cons ⟨[], .var (.inl (name (.inl ())))⟩ (Fin.append (N₀.chosenForm D.T₀ 0) (Fin.append (N₁.chosenForm D.T₁ 0) (N₂.chosenForm D.T₂ 0)))
theorem number_parts (z : Bit) (x : Fin 4 → Bit) (y w : Fin 5 → Bit) : number (n := 15) (Fin.cons z (Fin.append x (Fin.append y w))) =
    z.val + (2 ^ 1 * number x + (2 ^ 5 * number y + (2 ^ 10 * number w + 0))) := by
  rw [number, Fin.sum_univ_succ, Fin.sum_univ_add (a := 4) (b := 10), Fin.sum_univ_add (a := 5) (b := 5)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, number, mul_sum, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_zero, pow_zero, one_mul, add_zero, ← mul_assoc, ← pow_add]
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun i _ => ?_) (congrArg₂ _ (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_))) <;>
    exact congrArg (2 ^ · * _) (by omega)
theorem number_low (b : Fin 162 → Bit) : number (fun i => (lowForm D i).value () ((toss D).wires () b)) = (sources b).1.val +
    (2 ^ 1 * (D.T₀.pick (sources b).2.1).val + (2 ^ 5 * (D.T₁.pick (sources b).2.2.1).val + (2 ^ 10 * (D.T₂.pick (sources b).2.2.2.1).val + 0))) := by
  have gate := Circuit.gate_value (toss_layered D) () b
  have c₀ (i) : (N₀.chosenForm D.T₀ 0 i).value () ((toss D).wires () b) = D.T₀.chosen (sources b).2.1 i :=
    (Names.value_chosen (fun S => gate (.inl (.inl S))) (fun i => gate (.inl (.inr i))) _ i).trans (by rw [Lin.value_zero, add_zero]; rfl)
  have c₁ (i) : (N₁.chosenForm D.T₁ 0 i).value () ((toss D).wires () b) = D.T₁.chosen (sources b).2.2.1 i :=
    (Names.value_chosen (fun S => gate (.inr (.inl (.inl S)))) (fun i => gate (.inr (.inl (.inr i)))) _ i).trans (by rw [Lin.value_zero, add_zero]; rfl)
  have c₂ (i) : (N₂.chosenForm D.T₂ 0 i).value () ((toss D).wires () b) = D.T₂.chosen (sources b).2.2.2.1 i :=
    (Names.value_chosen (fun S => gate (.inr (.inr (.inl (.inl S))))) (fun i => gate (.inr (.inr (.inl (.inr i))))) _ i).trans
      (by rw [Lin.value_zero, add_zero]; rfl)
  have z : (Quad.mk [] (.var (.inl (name (.inl ())))) : Quad Unit (Fin 162 ⊕ Gate)).value () ((toss D).wires () b) = (sources b).1 := by
    simp only [Quad.value, List.map_nil, List.sum_nil, zero_add, Lin.value_var]; rfl
  have e : (fun i => (lowForm D i).value () ((toss D).wires () b)) = Fin.cons (sources b).1 (Fin.append (D.T₀.chosen (sources b).2.1)
      (Fin.append (D.T₁.chosen (sources b).2.2.1) (D.T₂.chosen (sources b).2.2.2.1))) := by
    funext i
    refine Fin.cases z (Fin.addCases (m := 4) (n := 10) (fun i => ?_) (Fin.addCases (m := 5) (n := 5) (fun i => ?_) fun i => ?_)) i <;>
      simp only [lowForm, Fin.cons_succ, Fin.append_left, Fin.append_right]
    exacts [c₀ i, c₁ i, c₂ i]
  rw [e, number_parts, D.T₀.number_chosen (a := 4) rfl, D.T₁.number_chosen (a := 5) rfl, D.T₂.number_chosen (a := 5) rfl]
theorem above_value (b : Fin 162 → Bit) (i : Fin 123) :
    (toss D).wires () b (.inr (.inr (.inr (.inr (.inr i))))) = past i (D.T₃.pick (sources b).2.2.2.2) := by
  have gate := Circuit.gate_value (toss_layered D) () b
  have hp := fun S => gate (.inr (.inr (.inr (.inl (.inl S)))))
  have c := value_below (x := (toss D).wires () b) (π := ()) (cmp := N₃.cmp) (name := N₃.carry)
    (K := fun i => N₃.look fun y => bitAt (D.T₃.keep (.ofNat _ (number y))) i) (fun i => Names.value_look (N := N₃) hp _)
    (fun i => gate (.inr (.inr (.inr (.inl (.inr i)))))) 44 le_rfl
  refine (gate _).trans (Quad.value_mul.trans ?_)
  rw [Names.value_look (N := N₃) hp, Names.value_look (N := N₃) hp, c, below_eq, low_bitAt, Nat.mod_eq_of_lt (Fin.is_lt _), ← number_eq]
  have e : (Fin.ofNat 128 (number (sources b).2.2.2.2.1)).val = number (sources b).2.2.2.2.1 := Nat.mod_eq_of_lt (number_lt _)
  have two : ∀ x y : Bit, 1 * (x + y) + y = x := by decide
  show (if number (sources b).2.2.2.2.2 < D.T₃.keep (.ofNat _ (number (sources b).2.2.2.2.1)) then 1 else 0) *
    (past i (number (sources b).2.2.2.2.1) + past i (D.T₃.other (.ofNat _ (number (sources b).2.2.2.2.1)))) +
      past i (D.T₃.other (.ofNat _ (number (sources b).2.2.2.2.1))) = _
  unfold Table.pick
  simp only []
  split_ifs
  · rw [two, e]
  · rw [zero_mul, zero_add]
theorem card_over (m : ℕ) : #{i : Fin 123 | past i m = 1} = min m 123 := by
  rw [min_comm, ← Fin.card_filter_val_lt]
  exact congrArg card (filter_congr fun i _ => by unfold past; split_ifs with h <;> simp [h])

/-! ## The cells and the verdict bits -/
abbrev In := Fin 7 ⊕ Fin 123
abbrev CellBit := In ⊕ (Big 7 ⊕ Fin 128)
def top (i : Fin 7) : Lin Unit CellBit := .var (.inl (.inl i))
def monomial (S : Big 7) : CellBit := .inr (.inl S)
/-- The bit that is 1 in the cell `c` alone. -/
def hot (c : Fin 128) : Lin Unit CellBit := anyLin (fun _ y => if c.val = number y then 1 else 0) (prodLin top monomial)
/-- The bit that says that the top part of the coin reaches `123 - d`. -/
def reach (d : ℤ) : Lin Unit CellBit := if h : d.toNat < 123 then .var (.inl (.inr ⟨122 - d.toNat, by omega⟩)) else .con 1
def verdictForm (j : Fin 128) : Quad Unit CellBit := ⟨(List.finRange 128).map fun c => (hot c, reach (((c.val : ℤ) - j.val - 5) % 128)), 0⟩
@[reducible] def cells : Circuit Unit In where
  Gate := Big 7 ⊕ Fin 128
  layer := Sum.elim (fun S => #S.1 - 1) fun _ => 7
  depth := 7
  form := Sum.elim (prodForm top monomial) verdictForm
theorem cells_layered : cells.Layered
  | .inl S => by
    have := Big.le S
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ 7 by omega, reads_prodForm (fun _ => (Lin.reads_var _).2 trivial)
      fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inr j => ⟨show 1 ≤ 7 by norm_num, le_rfl, fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨reads_anyLin fun S => reads_prodLin (fun _ => (Lin.reads_var _).2 trivial)
        fun h => show #S - 1 < 7 by have := Big.le ⟨S, h⟩; simp only at this; omega, ?_⟩
      unfold reach; split_ifs
      exacts [(Lin.reads_var _).2 trivial, Lin.reads_con _], Lin.reads_zero⟩
theorem verdict_value (β : Fin 7 → Bit) (m : ℕ) (j : Fin 128) : cells.wires () (Sum.elim β fun i => past i m) (.inr (.inr j)) =
    if 0 ≤ ((number β : ℤ) - j.val - 5) % 128 - 123 + (min m 123 : ℕ) then 1 else 0 := by
  have gate := Circuit.gate_value cells_layered () (Sum.elim β fun i => past i m)
  have h (c) : (hot c).value () (cells.wires () (Sum.elim β fun i => past i m)) = if c.val = number β then 1 else 0 :=
    value_anyLin fun S => (value_prodLin (fun S => gate (.inl S)) S).trans (prod_congr rfl fun _ _ => Lin.value_var _)
  have r (d : ℤ) (h0 : 0 ≤ d) : (reach d).value () (cells.wires () (Sum.elim β fun i => past i m)) =
      if 0 ≤ d - 123 + (min m 123 : ℕ) then 1 else 0 := by
    unfold reach; split_ifs with a b b
    · rw [Lin.value_var]; exact if_pos (show 122 - d.toNat < m by omega)
    · rw [Lin.value_var]; exact if_neg (show ¬ 122 - d.toNat < m by omega)
    · exact Lin.value_con _
    · omega
  refine (gate _).trans ?_
  show (verdictForm j).value () _ = _
  rw [verdictForm, Quad.value, Lin.value_zero, add_zero, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp, h, ite_mul, one_mul, zero_mul]
  refine (sum_eq_single (⟨number β, number_lt β⟩ : Fin 128) (fun c _ e => if_neg fun z => e (Fin.ext z)) (by simp)).trans ((if_pos rfl).trans ?_)
  exact r _ (Int.emod_nonneg _ (by norm_num))

@[reducible] def kit : KitCircuit :=
  ⟨162, toss D, lowForm D, fun i => .var (.inr (.inr (.inr (.inr (.inr i))))), cells, fun j => .var (.inr (.inr j))⟩
theorem aboveBits_eq (b) : (kit D).aboveBits b = fun i : Fin 123 => past i (D.T₃.pick (sources b).2.2.2.2) :=
  funext fun i => (Lin.value_var _).trans (above_value D b i)
theorem high_eq (b) : ((kit D).coin b).2 = min (D.T₃.pick (sources b).2.2.2.2).val 123 := by
  rw [← card_over, KitCircuit.coin, aboveBits_eq]

theorem exists_kit : ∃ c : KitCircuit, c.Ok ∧ c.drawn = 162 ∧ c.toss.Within 446 51 128 128 ∧ (∀ i, (c.low i).Small 1 32) ∧
    (∀ i, (c.above i).Small 1) ∧ c.cells.Within 248 7 128 128 ∧ ∀ j, (c.verdict j).Small 1 := by
  obtain ⟨T₀, h₀⟩ := exists_table 15 27 (Row.three.digitMasses 1 4 27) (digit_totals.1.trans (by norm_num))
  obtain ⟨T₁, h₁⟩ := exists_table 31 32 (Row.three.digitMasses 5 5 32) (digit_totals.2.1.trans (by norm_num))
  obtain ⟨T₂, h₂⟩ := exists_table 31 37 (Row.three.digitMasses 10 5 37) (digit_totals.2.2.trans (by norm_num))
  obtain ⟨T₃, h₃⟩ := exists_table 127 44 padded (padded_total.trans (by norm_num))
  let D : Four := ⟨T₀, T₁, T₂, T₃⟩
  refine ⟨kit D, ⟨⟨toss_layered D, cells_layered⟩, ext_mean fun g => ?_, fun b β j => ?_⟩, rfl, ⟨?_, le_rfl, ?_⟩, ?_, fun _ => le_rfl,
    ⟨?_, le_rfl, ?_⟩, fun _ => le_rfl⟩
  · have v (b) : (kit D).coin b = ((sources b).1.val + (2 ^ 1 * (T₀.pick (sources b).2.1).val + (2 ^ 5 * (T₁.pick (sources b).2.2.1).val +
        (2 ^ 10 * (T₂.pick (sources b).2.2.2.1).val + 0))), min (T₃.pick (sources b).2.2.2.2).val 123) := Prod.ext (number_low D b) (high_eq D b)
    simp only [mean_map, v]
    refine (mean_unif_congr sources fun ω => g (ω.1.val + (2 ^ 1 * (T₀.pick ω.2.1).val + (2 ^ 5 * (T₁.pick ω.2.2.1).val +
        (2 ^ 10 * (T₂.pick ω.2.2.2.1).val + 0))), min (T₃.pick ω.2.2.2.2).val 123)).trans ?_
    have pick {n t a : ℕ} {β : Type} [Fintype β] [Nonempty β] (T : Table n t) (h : n + 1 = 2 ^ a) {w} (hT : T.Draws w) (G : Fin (n + 1) → β → ℝ≥0∞) :
        mean (unif (Pick a t × β)) (fun ω => G (T.pick ω.1) ω.2) = mean (byMass w) fun j => mean (unif β) (G j) := by
      rw [mean_unif_prod, ← hT, ← T.mean_pick h]
    simp only [Row.coin, Row.digits, Row.above, mean_bind', mean_pure']
    refine (mean_unif_prod _).trans (mean_congr _ fun b _ => ?_)
    refine (pick T₀ (a := 4) rfl h₀ fun j₀ (ω : Pick 5 32 × Pick 5 37 × Pick 7 44) => g (b.val + (2 ^ 1 * j₀.val + (2 ^ 5 * (T₁.pick ω.1).val +
      (2 ^ 10 * (T₂.pick ω.2.1).val + 0))), min (T₃.pick ω.2.2).val 123)).trans (mean_congr _ fun j₀ _ => ?_)
    refine (pick T₁ (a := 5) rfl h₁ fun j₁ (ω : Pick 5 37 × Pick 7 44) => g (b.val + (2 ^ 1 * j₀.val + (2 ^ 5 * j₁.val +
      (2 ^ 10 * (T₂.pick ω.1).val + 0))), min (T₃.pick ω.2).val 123)).trans (mean_congr _ fun j₁ _ => ?_)
    refine (pick T₂ (a := 5) rfl h₂ fun j₂ (ω : Pick 7 44) => g (b.val + (2 ^ 1 * j₀.val + (2 ^ 5 * j₁.val +
      (2 ^ 10 * j₂.val + 0))), min (T₃.pick ω).val 123)).trans (mean_congr _ fun j₂ _ => ?_)
    exact ((T₃.mean_pick (a := 7) rfl fun j => g (_, min j.val 123)).trans (congrArg (mean · fun j => g (_, min j.val 123)) h₃)).trans
      (mean_padded fun m => g (_, m))
  · rw [aboveBits_eq, high_eq]
    exact (Lin.value_var _).trans (verdict_value β _ j)
  · refine (Fintype.card_congr (.refl Gate)).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin]; norm_num
  · rintro (y | y | y | y | i)
    iterate 4 exact part_small _ _ (by norm_num) y
    have l (f) : (N₃.look (Pub := Unit) f).len ≤ 128 := by have := Names.len_look (Pub := Unit) (N := N₃) f; omega
    exact Quad.small_mul (by norm_num) ((len_link ..).trans (by norm_num)) (l _) (l _)
  · refine Fin.cases ⟨Nat.zero_le _, nofun, show 1 ≤ 32 by norm_num⟩ (Fin.addCases (m := 4) (n := 10) (fun i => ?_)
      (Fin.addCases (m := 5) (n := 5) (fun i => ?_) fun i => ?_)) <;> simp only [lowForm, Fin.cons_succ, Fin.append_left, Fin.append_right]
    exacts [small_up (Names.small_chosen (Nat.zero_le _) i) le_rfl (by norm_num), Names.small_chosen (Nat.zero_le _) i,
      Names.small_chosen (Nat.zero_le _) i]
  · refine (Fintype.card_congr (.refl (Big 7 ⊕ Fin 128))).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin]; norm_num
  · rintro (S | j)
    · exact small_prodForm (by norm_num) (by norm_num) (fun _ => (Lin.len_var _).trans_le (by norm_num)) S
    · refine ⟨by simp [verdictForm], fun x hx => ?_, Nat.zero_le _⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine ⟨(len_anyLin_le (by simp [prodLin]) (len_prodLin le_rfl fun _ => (Lin.len_var _).le)).trans (by norm_num), ?_⟩
      show (reach _).len ≤ 128
      unfold reach; split_ifs <;> simp

end MoulinTables.Run.Kit
