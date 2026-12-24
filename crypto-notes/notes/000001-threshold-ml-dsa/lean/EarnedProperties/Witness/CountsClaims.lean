import EarnedProperties.Statement.Copies
import EarnedProperties.Statement.Ledger
import RimeEarned.Witness.Claims
/-! # Witnesses and controls for copies and for the ledger

Copies are played for one signer set, in a toy that does not meet the premises of the theorems on forgeries. The ledger is filled on the books alone. -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Relation Common RimeCapped Row RimeEarned
open RimeCapped.Wit (Lead Steady Unledgered)

/-! ## Copies -/
section
open CopiesFixed
variable {ρ : Row} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)
/-- The process true takes one session through Sign. Its state is copied into the process false, and its credit too if forks is set. Then the first process is asked for
the response j and the second one for j'. -/
def copier (forks : Bool) (gid : Dig) (msg : Bytes) (e : Fin ρ.J) (j j' : Fin ρ.K) :
    Prog (Move ρ Bool Unit) (Move.Reply D) (Answer (Vec 5 ℤ) × Answer (Vec 5 ℤ)) := do
  Prog.via (fun m => call (Move.ask (.base (true, ()) m))) (show Lead D Unit from do
    discard (call (RimeCapped.Move.deal 0)); call (RimeCapped.Move.name gid); discard (RimeEarned.Wit.signed D i gid 0 msg e).run)
  call (Move.plant 0 false)
  if forks then call (Move.fork true false)
  let r ← call (Move.ask (.respond (true, ()) 0 [j]))
  pure (r, ← call (Move.ask (.respond (false, ()) 1 [j'])))
/-- The chance that the caller's result and the last state meet E. -/
def seen {α : Type} (B : Prog (Move ρ Bool Unit) (Move.Reply D) α) (E : α × World ρ (Bool × Unit) → Prop) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (← sample (D.search 64)).elim (pure False) fun (x, _) => E <$> B.serve (answer pr D i a x) ⟨(start (U := Bool × Unit)).1, start.2, [], ⟨0, 0, ∅⟩⟩
end
/-- **Copies are played.** Let no draw or test fail, and let one session earn one response. With the fork both processes answer after K attempts, on two pairs or twice on one
pair, and one credit is counted. With the copied state alone the second process waits. At the toy with K = D = C = 9 two pairs reach ⌊(9 + 1 · 9)/9⌋ and pass ⌊9/9⌋, so the bound is
reached, and it fails if copied credits are not counted. -/
def Copied : Prop := (∀ (ρ : Row) (pr : Price) (D : Draws ρ) i k gid msg e j j', Steady D k → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
    1 ≤ pr.cap → 1 ≤ pr.D → pr.D ≤ min pr.C ρ.K →
    seen pr D i (copier D i true gid msg e j j') (fun (r, w) => (∃ z z', r = (.sent [z], .sent [z'])) ∧ w.state.books.att = ρ.K ∧ w.state.books.res = 2 ∧
      w.tale.credits = 1 ∧ w.tale.states = 1 ∧ #w.tale.pairs = if j = j' then 1 else 2) = 1 ∧
    seen pr D i (copier D i false gid msg e j j') (fun (r, w) => r.2 = .wait ∧ w.tale.credits = 0 ∧ #w.tale.pairs = 1) = 1) ∧
  (∃ D : Draws RimeEarned.Wit.toy, Steady D 0 ∧ ∀ A x keys e, (places (ρ := RimeEarned.Wit.toy) A x keys e).isSome) ∧
  ∀ t : Tale 9, #t.pairs = 2 → t.states = 1 → (t.credits = 1 → t.Within ⟨9, 9, 4⟩ 9 2) ∧ (t.credits = 0 → ¬ t.Within ⟨9, 9, 4⟩ 9 2)

/-! ## The ledger -/
/-- Row 1 of specs/rime-capped-any.md: 3 of 5, with a ledger and Q = 1,129,000. -/
def one : Any.Ints := Any.rows[0]'(by decide)
/-- **The premises can be met at a written row and its Q.** Some books hold Q charges on challenges of weight 49 within the ledger, and there r₁ and r₂ are under 0.91, so the claim has
content. These challenges spread evenly, and not all of them pass the filter. Books that come by their steps on one challenge that passes it reach 30,000 responses, where r is at least 1
(no clause says so) and the claim needs no ledger. -/
def Filled : Prop := let ρ := one.row (Any.Wit.widest one)
  ρ.Ledgered ∧ 0 < ρ.υ1 ∧ 0 < ρ.υ2 ∧ (∃ b : Books ρ, b.Holds 0 ∧ ρ.Q ≤ b.charged.length ∧ ∀ y ∈ b.charged, y.2 ∈ Ball ∧ (49 : ℝ) ≤ ∑ k, (y.2 k : ℝ) ^ 2) ∧
    ρ.V1 / (3 * ρ.Q * 49 * kept √(one.variance one.X1) (3 * ρ.pool1)) < 0.91 ∧ ρ.VA / (3 * ρ.Q * 49 * kept √(one.variance one.X2) (3 * ρ.pool2)) < 0.91 ∧
    ∃ b : Books ρ, ReflTransGen Books.Step .empty b ∧ b.res = 30000
/-- **The ledger is needed.** At the same row with both budgets at zero, steps with no test of the ledger reach Q responses on a challenge of weight 49, and the conclusion fails. -/
def Unkept : Prop := let ρ : Row := { one.row (Any.Wit.widest one) with pool1 := 0, pool2 := 0 }
  ρ.Ledgered ∧ ∃ b : Books ρ, ReflTransGen Unledgered .empty b ∧ b.charged.length = ρ.Q ∧ (∀ y ∈ b.charged, (49 : ℝ) ≤ ∑ k, (y.2 k : ℝ) ^ 2) ∧
    ¬ Slight ρ.υ1 √(one.variance one.X1) ρ.pool1 ρ.V1 3 ρ.Q 49
end EarnedProperties.Wit
