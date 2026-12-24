import RobustTables.Statement.Counts

/-! # Robust signers: the count of attempts, when cheaters see what each attempt is worth

Cheaters know their own noise and see the sums of each attempt, so they may end the batches and lists whose attempts would sign more often than the mean. In this process each
attempt gets a *worth* when its batch has been audited: its chance to pass and to be accepted, given all that the cheaters know. The mean worth of a clean attempt is at least
`p_t p_f`, and no worth exceeds `p_t`, which says that cheaters learn nothing on the verdict ahead of the test. So `p_t` is an upper bound and `p_t p_f` a lower one. The audit is
uniform, and the attempts that are not clean are chosen before the worths are drawn. Stock is tested in order, and one event may end a list and the newest batch
together, but an audit that meets an attempt that is not clean ends its batch alone. No
claim shows that the protocol is such a process. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
open scoped ENNReal NNReal

/-- `batch` audits `a` of the attempts `A`, of which `U` are not clean, and `w` is the law of their worths. `test` tests the oldest attempt. `strike` is an event. It may drop what is left of
the newest batch, spends up to `lost` of the oldest attempts, and may take back the last signature. -/
inductive Choice | batch (A U : Finset ℕ) (a : ℕ) (w : PMF (ℕ → ℝ≥0)) | test (o : PMF (Bool × Bool)) | strike (drop : Bool) (lost : ℕ) (undo : Bool)
abbrev Choice.Reply : Choice → Type | batch .. => Finset ℕ × (ℕ → ℝ≥0) | test _ => Bool × Bool | strike .. => Unit
/-- Signatures, events, spent attempts, the stock (clean or not, with its worth), and the size of the newest batch. -/
structure Shelf where
  (signed events spent : ℕ := 0)
  stock : List (Bool × ℝ≥0) := []
  fresh : ℕ := 0
/-- One move, where a batch gives at most `β` attempts and is made only while at most `spare` are in stock. A move outside the rules changes nothing. -/
def Rates.choice (r : Rates) (β spare : ℕ) : (x : Choice) → Shelf → PMF (x.Reply × Shelf)
  | .batch A U a w, s => if U ⊆ A ∧ 1 ≤ a ∧ a ≤ #A ∧ (#A - a : ℝ) ≤ r.ρ * a ∧ #A ≤ a + β ∧ (U = ∅ ∨ s.events < r.f) ∧ s.stock.length ≤ spare ∧
        (∀ i ∈ A \ U, .ofReal (r.pass * r.accept) ≤ mean w (· i)) ∧ ∀ y ∈ w.support, ∀ i, (y i : ℝ) ≤ r.pass then do
      let K ← subsets A a; let y ← w
      pure ((K, y), if Disjoint K U then { s with stock := s.stock ++ (A \ K).toList.map fun i => (decide (i ∉ U), y i), fresh := #(A \ K) }
        else { s with events := s.events + 1, fresh := 0 })
    else pure ((∅, 0), s)
  | .test o, s => match s.stock with
    | x :: rest => if s.signed < r.n ∧ (x.1 → (x.2 : ℝ≥0∞) ≤ o (true, true)) then
        (fun y => (y, { s with signed := s.signed + if y.1 ∧ y.2 then 1 else 0, spent := s.spent + 1, stock := rest })) <$> o
      else pure ((false, false), s)
    | [] => pure ((false, false), s)
  | .strike drop lost undo, s => let kept := if drop then s.stock.take (s.stock.length - s.fresh) else s.stock
    pure ((), if lost ≤ r.longest ∧ s.events < r.f then { s with
      signed := s.signed - if undo then 1 else 0, events := s.events + 1, spent := s.spent + min lost kept.length, stock := kept.drop lost
      fresh := if drop then 0 else s.fresh } else s)
/-- **The count with the cheaters' choice** (Theorem 4 (e), for this process). It has the form of the bound in proofs/frazil-robust.md, with `f n₁/p_f` for
struck lists, since cheaters choose these too,
and with the spare stock among the attempts that are left over. It counts listed attempts, which are the tested and the struck ones, and neither audited attempts nor dropped batches.
The process has one `p_t`, no stock at the start and no idle stock. -/
def Chosen : Prop := ∀ (r : Rates) (β spare : ℕ) (A : Prog Choice Choice.Reply Unit), 0 ≤ r.ρ → 0 < r.pass → 0 < r.accept → r.accept ≤ 1 →
  mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ .ofReal ((r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept) + r.f * r.longest / r.accept +
    ((r.f + 1) * β + spare) * (1 - r.accept) / r.accept)

end RobustTables
