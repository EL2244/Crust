import Cost.Statement.Circuit
/-! # Controls: the budgets of a reduction are met exactly

A claim on cost says that programs exist within a budget, so no proof fails if a budget is looser than its words. Each control
here names small programs that meet a budget at one number and fail it below. -/
noncomputable section
namespace Cost.Budgets
open Classical Common Val Circuit Shape
open Data (code)

/-- Code that returns its input after `2 k + 1` steps. As a circuit it takes as many units. -/
def wait : ℕ → Code | 0 => .id | k + 1 => .comp .id (wait k)
/-- One call below. -/
def ping : Code := .comp .ask (.num 0)
/-- Each distribution is a uniform bit at the fee 0, and each call pays `ζ`. -/
def coins (ζ : ℕ) : Library := ⟨fun _ _ => (unif (Fin 2)).map fun i : Fin 2 => num i.val, fun _ _ => pure (num 0), fun _ _ => 0, fun _ => ζ⟩
abbrev Bit (_ : Unit) := Bool
abbrev Whole (_ : Bool) := ℕ

/-- **The worst path pays.** Code that waits if a reply, a draw or a private value is 1 pays for the wait, and each call pays its toll.
A reply of more than `ρ` bits is outside the count. -/
def Worst : Prop := ∀ ζ k u n, let pays (ρ : ℕ) (c : Code) := Pays Bit (coins ζ) ρ (.ite c (wait k) .id) (num 0) u n fun _ _ => True
  (pays 2 ping ↔ u + 2 * k + ζ + 5 ≤ n) ∧ (pays 1 ping ↔ u + ζ + 5 ≤ n) ∧
  (pays 2 (.draw 0) ↔ u + 2 * k + 3 ≤ n) ∧ (pays 2 (.keep 0) ↔ u + 2 * k + ζ + 4 ≤ n)
/-- **The library's fees are charged,** for a draw, a private value and a subroutine. -/
def Fees : Prop := ∀ (E : Library) ρ j v u n, let pays (c : Code) := Pays Bit E ρ c v u n fun _ _ => True
  (pays (.draw j) ↔ u + E.fee j v + 1 ≤ n) ∧ (pays (.keep j) ↔ u + E.fee j v + 2 * v.size + E.toll (.inr (j, v)) ≤ n) ∧
  ∀ w, E.box j v = pure w → (pays (.box j) ↔ u + E.fee j v + 1 ≤ n)
/-- An adversary that sends a message (`false`), makes a query (`true`), and sends a second message on one of its paths. -/
def caller (_ : ℕ) : Prog Bool Whole Unit := .draw (unif Bool) fun z => .ask false fun _ => .ask true fun r =>
  if z ∧ r = 1 then .ask false fun _ => .ret () else .ret ()
/-- Four programs that wait. They hand over the constants `u`, `v` and `w`, and the state moves from 0 to 1 at a message. -/
def slow (a e b c u v w : ℕ) : Reduction := ⟨.comp (.pair (.num u) (.num 0)) (wait a), .comp (.num v) (.comp ping (wait e)),
  .comp (.pair (.num v) (.num 1)) (.comp ping (wait b)), .comp (.num w) (wait c)⟩
/-- **Each part of a reduction pays.** One budget holds the first step, both messages with their calls, the last step, the bits
received and the bits of the output. A query has its own price. Values for the adversary fit `β`, and each state meets `ok`. -/
def Parts : Prop := ∀ ζ a e b c u v w β, let M := slow a e b c u v w
  (∀ T ok, M.Costs Unit ℕ Bit (coins ζ) id 2 β caller 1 T ok ↔
    2 * a + u.size + 2 * (2 * b + v.size + ζ) + 2 * (c + w.size) + 33 ≤ T ∧ u.size < β ∧ v.size < β ∧ ok (num 0) ∧ ok (num 1)) ∧
  ∀ τ s, M.Quick Whole Bit (coins ζ) id 2 β τ s ↔ 2 * e + v.size + ζ + 9 ≤ τ true ∧ v.size < β
/-- **Values are codes.** A reduction that hands over a pair in place of a number meets no budget. -/
def Junk : Prop := ∀ ζ β T, let M := slow 0 0 0 0 0 0 0; let costs (M : Reduction) := M.Costs Unit ℕ Bit (coins ζ) id 2 β caller 1 T fun _ => True
  let two : Code := .pair (.num 0) (.num 0)
  ¬ costs { M with first := .pair two two } ∧ ¬ costs { M with host := .pair two two } ∧ ¬ costs { M with last := two } ∧
  ∀ τ s, ¬ Reduction.Quick Whole Bit (coins ζ) { M with ans := two } id 2 β τ s

/-- A reduction with the routine `c` for queries and `h` for messages. -/
def answering (c : Code) (h : Code := .id) : Reduction := ⟨.id, c, h, .id⟩
/-- **The circuit pays both passes.** A routine that waits and passes its query on takes the units of the wait and the price of the
call. A loop is no circuit at any price, and a table must fit its slots. -/
def Units : Prop := ∀ (L : Lent) a g t n s,
  (∀ k, ∀ x ∈ called L g none t, Wired L a g (answering (.comp .ask (.comp .fst (wait k)))) (known (num 0)) t n s ↔
    ∀ d, 2 * k + 5 + (x.back d).1 ≤ n d) ∧
  (∀ φ b, ¬ Wired L a g (answering (.loop b)) φ t n s) ∧
  ∀ M T, ¬ Wired L a g M (table T (known (num 0))) t n (pair (pair (num 1) (num 0)) (num 0))
/-- The keys in `C` have at most 32,768 bits, and the tables differ at each of them. -/
def Differ (C : Finset Val) (s s' : Val) : Prop := ∀ k ∈ C, k.size ≤ keyBits ∧ s.get k.path ≠ s'.get k.path
/-- **Copies of tables pay for each cell,** over all tables of a form: for the cells that a state holds, and for those that an answer changes. -/
def Cells : Prop := ∀ ζ D (n : Bool → ℕ) M T u T' u' X s (C C' : Finset Val),
  Stays Bit (coins ζ) 2 D n M (node (table T u) (table T' u')) X s →
    (Differ C (num 0) s.fst → Differ C' (num 0) s.snd → C.card * u.whole + C'.card * u'.whole < D) ∧
    ∀ x ∈ X, ∀ r m, run (coins ζ) M.host (pair (code x) s) = pure (r, m) → Differ C s.fst r.snd.fst → Differ C' s.snd r.snd.snd →
      C.card * u.whole + C'.card * u'.whole < n x
/-- A host that writes one cell of one bit into an empty table meets the bound at 11 bits and not below. -/
def OneCell : Prop := ∀ ζ D n, Stays Bit (coins ζ) 2 D (fun _ : Bool => n)
  (answering .id (.pair (.num 0) (.comp (.op .put) (.pair .snd (.pair (.num 0) (.num 1)))))) (table (num 0) (bits 1)) {false} (num 0) ↔ 11 ≤ n
end Cost.Budgets
