import ExactSeeds.Prep.Statement.KeyProgram
import ExactSeeds.Prep.Proof.ExistsReads
/-! # A straight-line program that computes the folds of key generation

A node tests that the entered bits on a set of positions equal a given row, with one product more than the node of a smaller
set. The nodes on all positions are the indicators of the rows, so each function of the entered bits is a sum of them. The folds
read the entered bits alone. The program is far larger than that of the design, and serves to show that the premise can be met. -/
noncomputable section
namespace ExactSeeds.Prep
namespace Key.Table
open Classical Finset Function KeyBatch Lines
open Common hiding shown
open scoped BigOperators

/-! ## What the folds read -/

section Reads
variable (D : Design)
/-- The bit is entered. -/
def Entered (x : In D.n D.ι) : Prop := D.Used x.1 ∧ x.2.val < width x.1.1
variable {D} {v v' : In D.n D.ι → Bit} (h : ∀ x, Entered D x → v' x = v x)
include h
theorem line_congr {F : Family} {l : ℕ} (hl : l < D.count F) : D.line v' F l = D.line v F l := by
  unfold Design.line
  rw [Proof.Table.bits_congr fun d i hi => ?_]
  split_ifs with a
  exacts [h _ ⟨(Nat.mul_div_le ..).trans_lt hl, hi⟩, rfl]
theorem entries_congr : D.entries v' = D.entries v :=
  congrArg₂ Entries.mk (funext fun j => line_congr h j.2) (funext fun i => line_congr h i.2)
end Reads

/-! ## The nodes -/

/-- A node: a set of positions and a row of bits. -/
abbrev Cell (n : ℕ) (ι : Type) := Finset (In n ι) × (In n ι → Bit)
/-- The rounds, for `m` positions. -/
def schedule (m : ℕ) : Times := ⟨fun _ => 4, 3, m + 6, m + 8, 4, m + 9⟩
section Cells
variable {c g n : ℕ} {ι : Type}
def Cell.round (x : Cell n ι) : ℕ := 5 + #x.1
/-- The sum of the bits `e a` with fixed coefficients, and a constant. -/
def comb {α β : Type} [Fintype α] (e : α → β) (w : α → Bit) (k : Bit) : Lin c g β := ⟨fun _ y => ∑ a with y = e a, w a, fun _ => k⟩
def Cell.prods (x : Cell n ι) : List (Lin c g (In n ι ⊕ Cell n ι) × Lin c g (In n ι ⊕ Cell n ι)) :=
  if h : x.1.Nonempty then [(comb (fun _ : Unit => .inl h.choose) 1 (1 + x.2 h.choose),
    comb (fun _ : Unit => .inr (x.1.erase h.choose, x.2)) 1 0)] else []
def Cell.lin (x : Cell n ι) : Lin c g (In n ι ⊕ Cell n ι) := ⟨0, fun _ => if x.1.Nonempty then 0 else 1⟩
/-- The function `f` of the entered bits. -/
def table [Fintype ι] (f : (In n ι → Bit) → Bit) : Lin c g (In n ι ⊕ Cell n ι) := comb (fun w => .inr (univ, w)) f 0
theorem round_le [Fintype ι] (x : Cell n ι) : 5 ≤ x.round ∧ x.round ≤ Fintype.card (In n ι) + 5 := by
  have := card_le_univ x.1
  unfold Cell.round
  omega
end Cells

variable (D : Design)
/-- The design with this program. -/
@[reducible] def tabled : Design :=
  { D with
    times := schedule (Fintype.card (In D.n D.ι)), Node := Cell D.n D.ι, nodes := inferInstance, round := Cell.round
    prods := Cell.prods, lin := Cell.lin
    opens := fun y => table fun w => D.read (Run.opened ⟨D.expandA, ⟨0, 0, 0, 0⟩, D.entries w⟩) (.opens y) }

theorem schedule_ok (m : ℕ) : (schedule m).Ok ∧ (schedule m).tied + 4 ≤ (schedule m).depth := by
  simp [Times.Ok, schedule]

theorem eval_comb {α : Type} [Fintype α] (o ρ v) (e : α → In D.n D.ι ⊕ D.Node) (w : α → Bit) (k : Bit) :
    D.eval o ρ v (comb e w k) = ∑ a, (if ∃ b ∈ D.since (e a), b < ρ then w a * v (e a) else 0) + k := by
  simp only [Design.eval, comb, sum_filter, sum_mul, ite_sum_zero, ite_mul, zero_mul]
  rw [sum_comm]
  refine congrArg (· + k) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (e a) (fun y _ hy => by simp [hy]) (by simp)]
  simp

variable {D}
/-- The bits that are entered, and zeros elsewhere. -/
def kept (v : In D.n D.ι → Bit) (x : In D.n D.ι) : Bit := if Entered D x then v x else 0
variable (o : Opened D.c D.g) (v : In D.n D.ι → Bit)

theorem through_inl (ρ : ℕ) (x : In D.n D.ι) : D.through o v ρ (.inl x) = v x := by cases ρ <;> rfl
theorem read_entered (z : Cell D.n D.ι) (x : In D.n D.ι) :
    (if ∃ b ∈ (tabled D).since (.inl x), b < z.round then v x else 0) = kept v x := by
  unfold kept
  by_cases b : Entered D x
  · have : (tabled D).since (.inl x) = some 4 := if_pos b
    exact (if_pos ⟨_, this, (round_le z).1⟩).trans (if_pos b).symm
  · have : (tabled D).since (.inl x) = none := if_neg b
    simp [b, this]
/-- From its round on, a node holds its test. -/
theorem through_cell (ρ : ℕ) (z : Cell D.n D.ι) (h : z.round ≤ ρ) :
    (tabled D).through o v ρ (.inr z) = ∏ x ∈ z.1, (kept v x + (1 + z.2 x)) := by
  induction ρ generalizing z with
  | zero => exact absurd ((round_le z).1.trans h) (by decide)
  | succ ρ ih =>
    rw [Design.through, Sum.elim_inr]
    split_ifs with e
    swap
    · exact ih z (by change ¬ z.round = _ at e; omega)
    change z.round = _ at e
    have lin : (tabled D).eval o (ρ + 1) ((tabled D).through o v ρ) z.lin = if z.1.Nonempty then 0 else 1 := by
      simp [Design.eval, Cell.lin]
    change (z.prods.map _).sum + (tabled D).eval o (ρ + 1) _ z.lin = _
    rw [lin, Cell.prods]
    by_cases hS : z.1.Nonempty
    swap
    · rw [dif_neg hS, if_neg hS, not_nonempty_iff_eq_empty.1 hS]
      simp
    rw [dif_pos hS, if_pos hS]
    have mem := hS.choose_spec
    generalize hS.choose = x at mem
    have lt : Cell.round (z.1.erase x, z.2) ≤ ρ := by
      have := card_erase_add_one mem
      simp only [Cell.round] at e ⊢
      omega
    rw [List.map_singleton, List.sum_singleton, add_zero, eval_comb, eval_comb, ← mul_prod_erase _ _ mem, Fintype.sum_unique,
      Fintype.sum_unique, through_inl, ih _ lt, ← e, Pi.one_apply, one_mul, read_entered v z x,
      if_pos ⟨_, rfl, (Nat.lt_succ_of_le lt).trans_eq e.symm⟩, one_mul, add_zero]

/-- A table gives its function of the entered bits. -/
theorem eval_table (ρ ρ' : ℕ) (f : (In D.n D.ι → Bit) → Bit) (h : Fintype.card (In D.n D.ι) + 5 ≤ ρ') (h' : ρ' < ρ) :
    (tabled D).eval o ρ ((tabled D).through o v ρ') (table f) = f (kept v) := by
  have le (w) : Cell.round (univ, w) ≤ ρ' := (round_le (n := D.n) (ι := D.ι) _).2.trans h
  rw [table, eval_comb, add_zero, sum_eq_single (kept v) (fun w _ hw => ?_) fun a => (a (mem_univ _)).elim]
  · rw [if_pos ⟨_, rfl, (le _).trans_lt h'⟩, through_cell o v _ _ (le _), prod_eq_one, mul_one]
    exact fun x _ => (by decide : ∀ a : Bit, a + (1 + a) = 1) _
  · obtain ⟨x, hx⟩ := ne_iff.1 hw
    rw [through_cell o v _ _ (le _), prod_eq_zero (mem_univ x), mul_zero, ite_self]
    exact (by decide : ∀ a b : Bit, a ≠ b → b + (1 + a) = 0) _ _ hx

variable (D)
theorem tabled_computes : (tabled D).Computes := fun ξ v y => by
  refine (eval_table (D := D) _ v _ _ _ ?_ ?_).trans ?_
  · obtain ⟨i, k | k⟩ := y <;> simp [Times.opens, schedule]
  · obtain ⟨i, k | k⟩ := y <;> simp [Times.opens, schedule]
  · rw [entries_congr (D := D) (v := v) (v' := kept v) fun x hx => if_pos hx]
    obtain ⟨i, k | k⟩ := y <;> rfl
theorem tabled_round (x : (tabled D).Node) : 1 ≤ (tabled D).round x ∧ (tabled D).round x ≤ (tabled D).times.depth := by
  have := round_le x
  change 1 ≤ Cell.round x ∧ Cell.round x ≤ _ + 9
  omega
end Key.Table

open Key.Table in
/-- A straight-line program that computes the folds exists for each design. -/
theorem Proof.keyExists : Key.Design.Exists := fun D _ => ⟨_, _, (tabled D).nodes, _, _, _, _, (schedule_ok _).1, (schedule_ok _).2,
  tabled_round D, tabled_computes D⟩
end ExactSeeds.Prep
