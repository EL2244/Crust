import LowerBounds.Copies.Proof.Collapse
/-! # A witness and controls for the collapse

Three parties answer each request with an acknowledgement, and a signature counts if its maker got two of them. The third
party falls silent, and the other two are blocks of their own. The toy shows progress and the part that approvals play. It
is not unforgeable. -/
noncomputable section
namespace LowerBounds.Copies.Collapse.Witness
open Classical Common Function

/-- An input approves a bit. A value holds the bit and two acknowledgements. -/
abbrev acks : Protocol Empty (fun _ => Unit) (Fin 3) Unit (Bool × Option Unit × Option Unit) where
  St := Unit
  In := Bool
  Out := Unit
  setup := pure ((), fun _ => ())
  step _ _ _ := pure ((), ())
  valid _ x := pure (x.2.1.isSome ∧ x.2.2.isSome)
  approves m x := m = x.1
  excused _ _ := False

/-- Parties 0 and 1 are blocks, and party 2 is silent. -/
def block : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]

/-- Ask the parties `i` and `j` to approve the bit `true`. -/
def ask (i j : Fin 3) : acks.Network (Bool × Option Unit × Option Unit) := do
  let a ← call (R := acks.Reply) (.inr (i, true))
  let b ← call (R := acks.Reply) (.inr (j, true))
  pure (true, a, b)

theorem pr_ret (p : Prop) : Env.closed.Pr (.ret p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [Env.Pr, Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_map, PMF.pure_apply, h]

theorem late_eq (i j : Fin 3) : acks.signsLate (fun _ => pure ()) block Env.closed (fun _ => ask i j) =
    if block i ≠ none ∧ block j ≠ none then 1 else 0 := by
  by_cases hi : block i = none <;> by_cases hj : block j = none <;>
    simp [Protocol.signsLate, ask, call, Prog.serve, Protocol.answer, hi, hj, Bind.bind, Prog.bind, Pure.pure, Functor.map,
      pr_ret]

/-- **Witness.** The two live parties sign beside the silent one, so the two blocks sign for certain. A network that needs the
silent party gets nothing. -/
theorem blocks_sign : 1 ≤ (acks.blocks (fun _ => pure ()) block).signs Env.closed
      (fun _ => (ask 0 1).via (acks.toBlock (fun _ => pure ()) block)) ∧
    acks.signsLate (fun _ => pure ()) block Env.closed (fun _ => ask 0 2) = 0 :=
  ⟨le_trans (by rw [late_eq, if_pos (by decide)]) (acks.signs_le _ block _ fun _ => ask 0 1),
    by rw [late_eq, if_neg (by decide)]⟩

/-- The early run has parties 1 and 2 approve the bit, and records their acknowledgements. -/
def early : Unit → acks.Network (Bool × Option Unit × Option Unit) := fun _ => ask 1 2

/-- The attacker that holds block 0 and puts out the early record. -/
def replay : (acks.blocks early block).Attacker := fun p _ => pure p.2.1

/-- **Control.** A message that was approved early must stay approved. If the blocks forget it, a replay of the early record
forges for certain, while the reduction never forges. -/
theorem early_approval_counts :
    { acks.blocks early block with excused := fun _ _ => False }.forges Env.closed {0} replay = 1 ∧
    acks.forges Env.closed (Protocol.held block {0}) (acks.reduce early block {0} replay) = 0 := by
  have h1 : (1 : Fin 3) ∉ Protocol.held block {0} := Protocol.not_held block (b := 1) (by simp) rfl
  have h2 : (2 : Fin 3) ∉ Protocol.held block {0} := fun ⟨_, _, e⟩ => by cases e
  constructor
  · simp [Protocol.forges, early, replay, ask, call, Prog.serve, Protocol.answer, Bind.bind, Prog.bind, Pure.pure,
      Functor.map, pr_ret]
  · simp [Protocol.forges, early, replay, ask, call, Prog.serve, Prog.via, Protocol.answer, Protocol.reduce,
      Protocol.follow, h1, h2, Bind.bind, Prog.bind, Pure.pure, Functor.map, pr_ret]

/-- **The count.** With 17 live parties there are 17 blocks against 16 corrupt parties, two against 9, and one against 8, where
nothing follows. -/
theorem counts : 17 / (17 - 16) = 17 ∧ 17 / (17 - 9) = 2 ∧ 17 / (17 - 8) = 1 := by decide
end LowerBounds.Copies.Collapse.Witness
