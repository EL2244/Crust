import ExactSeeds.Prep.Statement.Program
import ExactSeeds.Prep.Proof.ExistsReads
/-! # A straight-line program that computes the forms

A node tests that the entered bits on a set of positions equal a given row, with one product more than the node of a smaller
set. The nodes on all positions are the indicators of the rows, so each function of the entered bits is a sum of them. Early nodes
read the bits of nonce lines alone and stand before the tops. Late nodes read all bits and stand after the inputs of the
rounding. The program is far larger than that of the design, and serves to show that the premise can be met. -/
noncomputable section
namespace ExactSeeds.Prep.Proof
namespace Table
open Classical Finset Function Batch Lines
open Common hiding shown
open scoped BigOperators

/-- A node: its stage, a set of positions and a row of bits. -/
structure Cell (n : ℕ) (ι : Type) where (late : Bool) (S : Finset (In n ι)) (w : In n ι → Bit)
instance (n : ℕ) (ι : Type) [Fintype ι] : Fintype (Cell n ι) := Fintype.ofEquiv (Bool × Finset (In n ι) × (In n ι → Bit))
  ⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun c => (c.late, c.S, c.w), fun _ => rfl, fun _ => rfl⟩
/-- The rounds, for `m` positions. -/
def schedule (m : ℕ) : Times :=
  ⟨fun F => if F = .round then m + 7 else 1, m + 3, m + 6, 2 * m + 9, 2 * m + 11, 1, m + 7, 2 * m + 72⟩
def Cell.round {n : ℕ} {ι : Type} [Fintype ι] (c : Cell n ι) : ℕ := (if c.late then Fintype.card (In n ι) + 8 else 2) + #c.S
/-- The sum of the bits `e a` with fixed coefficients, and a constant. -/
def comb {α β : Type} [Fintype α] (e : α → β) (c : α → Bit) (k : Bit) : Lin β := ⟨fun _ y => ∑ a with y = e a, c a, fun _ => k⟩
/-- The positions that a stage reads. -/
def Reads {n : ℕ} {ι : Type} (late : Bool) (x : In n ι) : Prop := late = true ∨ x.1.1 = .nonce
def Cell.prods {n : ℕ} {ι : Type} (c : Cell n ι) : List (Lin (In n ι ⊕ Cell n ι) × Lin (In n ι ⊕ Cell n ι)) :=
  if h : c.S.Nonempty then [(comb (fun _ : Unit => .inl h.choose) (fun _ => if Reads c.late h.choose then 1 else 0) (1 + c.w h.choose),
    comb (fun _ : Unit => .inr { c with S := c.S.erase h.choose }) 1 0)] else []
def Cell.lin {n : ℕ} {ι : Type} (c : Cell n ι) : Lin (In n ι ⊕ Cell n ι) := ⟨0, fun _ => if c.S.Nonempty then 0 else 1⟩
/-- The function `g` of the bits that a stage reads. -/
def table {n : ℕ} {ι : Type} [Fintype ι] (late : Bool) (g : (In n ι → Bit) → Bit) : Lin (In n ι ⊕ Cell n ι) :=
  comb (fun w => .inr ⟨late, univ, w⟩) g 0
/-- Tops open from early nodes. -/
def lateAt {n : ℕ} : Opening n → Bool | .top .. => false | _ => true

variable {N : ℕ} (D : Design N)
/-- A run with this request and these bits, and zeros elsewhere. -/
def plainRun (r : BatchReq N) (v : In D.n D.ι → Bit) : Run D.batch :=
  ⟨⟨D.A, 0, r, 0, ⟨fun _ _ => none, 0⟩⟩, ⟨0, 0, 0, 0, 0, 0⟩, D.entries v⟩
/-- The design with this program. -/
@[reducible] def tabled : Design N :=
  { D with
    times := schedule (Fintype.card (In D.n D.ι)), Node := Cell D.n D.ι, nodes := inferInstance, round := Cell.round
    prods := fun _ => Cell.prods, lin := fun _ => Cell.lin
    opens := fun r y => table (lateAt y) fun w => D.opened (plainRun D r w).opened y
    gives := fun r y => table true fun w =>
      D.value ((computed (plainRun D r w)).cut D.batch r ((plainRun D r w).opened.Gives D.batch 0 r)) .bit y }

theorem schedule_ok (m : ℕ) : (schedule m).Ok ∧ (schedule m).tied + 4 ≤ (schedule m).depth := by
  refine ⟨⟨fun F => ?_, ?_⟩, ?_⟩
  · cases F <;> simp [schedule]
  all_goals simp [schedule]; omega
theorem round_le {n : ℕ} {ι : Type} [Fintype ι] (c : Cell n ι) : 2 ≤ c.round ∧
    c.round ≤ (if c.late then 2 * Fintype.card (In n ι) + 8 else Fintype.card (In n ι) + 2) := by
  have := card_le_univ c.S
  unfold Cell.round
  split_ifs <;> omega

theorem eval_comb {α : Type} [Fintype α] (r o ρ v) (e : α → In D.n D.ι ⊕ D.Node) (c : α → Bit) (k : Bit) :
    D.eval r o ρ v (comb e c k) = ∑ a, (if ∃ b ∈ D.since r (e a), b < ρ then c a * v (e a) else 0) + k := by
  simp only [Design.eval, comb, sum_filter, sum_mul, ite_sum_zero, ite_mul, zero_mul]
  rw [sum_comm]
  refine congrArg (· + k) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (e a) (fun y _ hy => by simp [hy]) (by simp)]
  simp

variable {D}
/-- The bits that a stage reads and that are entered, and zeros elsewhere. -/
def kept (r : BatchReq N) (late : Bool) (v : In D.n D.ι → Bit) (x : In D.n D.ι) : Bit :=
  if Reads late x ∧ Entered D r x then v x else 0
variable (r : BatchReq N) (o : Opened) (v : In D.n D.ι → Bit)

theorem through_inl (ρ : ℕ) (x : In D.n D.ι) : D.through r o v ρ (.inl x) = v x := by cases ρ <;> rfl
theorem read_entered (c : Cell D.n D.ι) (x : In D.n D.ι) : (if ∃ b ∈ (tabled D).since r (.inl x), b < c.round then
    (if Reads c.late x then 1 else 0) * v x else 0) = kept r c.late v x := by
  unfold kept
  by_cases a : Reads c.late x
  swap
  · simp [a]
  by_cases b : Entered D r x
  swap
  · have : (tabled D).since r (.inl x) = none := if_neg b
    simp [b, this]
  have : (tabled D).since r (.inl x) = some _ := if_pos b
  rw [if_pos a, one_mul, if_pos (And.intro a b)]
  refine if_pos ⟨_, this, ?_⟩
  rcases a with a | a
  · simp only [schedule, Cell.round, a, if_true]
    split_ifs <;> omega
  · simp only [schedule, a, Stock.family, reduceCtorEq, if_false]
    exact (round_le c).1
/-- From its round on, a node holds its test. -/
theorem through_cell (ρ : ℕ) (c : Cell D.n D.ι) (h : c.round ≤ ρ) :
    (tabled D).through r o v ρ (.inr c) = ∏ x ∈ c.S, (kept r c.late v x + (1 + c.w x)) := by
  induction ρ generalizing c with
  | zero => exact absurd ((round_le c).1.trans h) (by decide)
  | succ ρ ih =>
    rw [Design.through, Sum.elim_inr]
    split_ifs with e
    swap
    · exact ih c (by change ¬ c.round = _ at e; omega)
    change c.round = _ at e
    have lin : (tabled D).eval r o (ρ + 1) ((tabled D).through r o v ρ) c.lin = if c.S.Nonempty then 0 else 1 := by
      simp [Design.eval, Cell.lin]
    change (c.prods.map _).sum + (tabled D).eval r o (ρ + 1) _ c.lin = _
    rw [lin, Cell.prods]
    by_cases hS : c.S.Nonempty
    swap
    · rw [dif_neg hS, if_neg hS, not_nonempty_iff_eq_empty.1 hS]
      simp
    rw [dif_pos hS, if_pos hS]
    have mem := hS.choose_spec
    generalize hS.choose = x at mem
    have lt : Cell.round { c with S := c.S.erase x } ≤ ρ := by
      have := card_erase_add_one mem
      simp only [Cell.round] at e ⊢
      omega
    rw [List.map_singleton, List.sum_singleton, add_zero, eval_comb, eval_comb, ← mul_prod_erase _ _ mem, Fintype.sum_unique,
      Fintype.sum_unique, through_inl, ih _ lt, ← e, read_entered r v c x,
      if_pos ⟨_, rfl, (Nat.lt_succ_of_le lt).trans_eq e.symm⟩, Pi.one_apply, one_mul, add_zero]

/-- A table gives its function of the bits that its stage reads. -/
theorem eval_table (ρ ρ' : ℕ) (late : Bool) (g : (In D.n D.ι → Bit) → Bit)
    (h : (if late then 2 * Fintype.card (In D.n D.ι) + 8 else Fintype.card (In D.n D.ι) + 2) ≤ ρ') (h' : ρ' < ρ) :
    (tabled D).eval r o ρ ((tabled D).through r o v ρ') (table late g) = g (kept r late v) := by
  have le (w) : Cell.round ⟨late, univ, w⟩ ≤ ρ' := (round_le (n := D.n) (ι := D.ι) _).2.trans h
  rw [table, eval_comb, add_zero, sum_eq_single (kept r late v) (fun w _ hw => ?_) (by simp)]
  · rw [if_pos ⟨_, rfl, (le _).trans_lt h'⟩, through_cell r o v _ _ (le _), prod_eq_one, mul_one]
    exact fun x _ => (by decide : ∀ a : Bit, a + (1 + a) = 1) _
  · obtain ⟨x, hx⟩ := ne_iff.1 hw
    rw [through_cell r o v _ _ (le _), prod_eq_zero (mem_univ x), mul_zero, ite_self]
    exact (by decide : ∀ a b : Bit, a ≠ b → b + (1 + a) = 0) _ _ hx

variable (D)
theorem tabled_opened (o y) : (tabled D).opened o y = D.opened o y := by cases y <;> rfl
theorem tabled_entries (v) : (tabled D).entries v = D.entries v := rfl
theorem tabled_value (z y) : (tabled D).value z .bit y = D.value z .bit y := by cases y <;> rfl
theorem tabled_computes : (tabled D).Computes := fun (s : Start D.batch) ξ v _ _ => by
  have E : Early (⟨s, ξ, D.entries v⟩ : Run D.batch) (plainRun D s.r (kept s.r false v)) :=
    early rfl fun x a b => if_pos ⟨.inr a, b⟩
  have L : Late (⟨s, ξ, D.entries v⟩ : Run D.batch) (plainRun D s.r (kept s.r true v)) := late rfl fun x b => if_pos ⟨.inl rfl, b⟩
  simp only [tabled_opened, tabled_entries, tabled_value]
  refine ⟨fun y => (eval_table (D := D) s.r _ v _ _ _ _ ?_ ?_).trans ?_,
    fun y => (eval_table (D := D) s.r _ v _ _ _ _ ?_ (Nat.lt_succ_self _)).trans (L.value y)⟩
  · cases y <;> simp only [Times.opens, schedule, lateAt, if_true, Bool.false_eq_true, if_false] <;> omega
  · cases y <;> simp only [Times.opens, schedule] <;> omega
  · cases y
    case top l e => exact E.opened l e
    all_goals exact L.opened _
  · simp [schedule]
theorem tabled_round (x : (tabled D).Node) : 1 ≤ (tabled D).round x ∧ (tabled D).round x ≤ (tabled D).times.depth := by
  have := round_le x
  change 1 ≤ Cell.round x ∧ Cell.round x ≤ 2 * _ + 72
  split_ifs at this <;> omega
end Table

open Table in
/-- A straight-line program that computes the forms exists for each design. -/
theorem exists' : Design.Exists := fun _ D => ⟨_, _, inferInstance, _, _, _, _, _, (schedule_ok _).1, (schedule_ok _).2,
  tabled_round D, tabled_computes D⟩
end ExactSeeds.Prep.Proof
