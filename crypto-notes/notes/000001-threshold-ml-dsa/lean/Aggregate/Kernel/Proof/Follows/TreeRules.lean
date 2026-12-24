import Aggregate.Kernel.Proof.Fast.TreeRules
import Aggregate.Kernel.Proof.Follows.Gadgets
import Aggregate.Kernel.Proof.Follows.Outer

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R} {α β : Type}

theorem look_cut (l : List (Lc R)) (k : Nat) : Fast.Rules.look (Fast.Rules.cut l) k = l.getD k [] := by
  show ((blocks 64 (len l / 64 + 1) l).getD (k / 64) []).getD (k % 64) [] = _
  rw [len_eq, blocks_eq]
  by_cases h : k / 64 < l.length / 64 + 1
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some,
      List.getElem?_take_of_lt (Nat.mod_lt k (by decide : 64 > 0)), List.getElem?_drop, Nat.div_add_mod]
  · rw [List.getD_eq_getElem?_getD (i := k / 64), List.getElem?_eq_none (by simpa using h),
      List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_none (by omega)]
    rfl

theorem sim_Rules_or {a b} :
    Sim (Fidelity.or O a b)
      (Fast.Rules.or O a b) := by
  unfold Fidelity.or Fast.Rules.or
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_and

theorem sim_Rules_union {l v} : Sim (Fidelity.union O l v) (Fast.Rules.union O l v) := by
  induction l generalizing v with
  | nil => exact Sim.pure _
  | cons x l ih => exact Sim.bind sim_Rules_or fun _ => ih

theorem eq_Rules_side : Fast.Rules.side O = Fidelity.side O := by
  delta Fast.Rules.side Fidelity.side
  simp only [eq_add]

theorem sim_Rules_own {u ds l p} : Sim (Fidelity.own O u ds l p) (Fast.Rules.own O u ds l p) := by
  induction ds generalizing l p with
  | nil => exact Sim.pure _
  | cons d ds ih =>
    unfold Fidelity.own Fast.Rules.own
    simp only [eq_Rules_side]
    exact Sim.bind sim_mulKK fun _ => ih

theorem sim_Rules_placed {ds bits u} : Sim (Fidelity.placed O ds bits u) (Fast.Rules.placed O ds bits u) := by
  unfold Fidelity.placed Fast.Rules.placed
  cases ds with
  | nil => exact Sim.pure _
  | cons d r =>
    simp only [eq_Rules_side]
    exact Sim.bind sim_Rules_own fun _ => Sim.seq (fun _ => sim_mulKK) _

theorem sim_Rules_andWires {a b} :
    Sim (Fidelity.andWires O a b)
      (Fast.Rules.andWires O a b) := by
  unfold Fidelity.andWires Fast.Rules.andWires
  simp only [eq_var, eq_andCol]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_andSlot
     | with_reducible apply sim_eqK

theorem sim_Rules_assertMasked {a mask want} :
    Sim (Fidelity.assertMasked O a mask want)
      (Fast.Rules.assertMasked O a mask want) := by
  unfold Fidelity.assertMasked Fast.Rules.assertMasked
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_and
     | with_reducible apply sim_eqK

theorem eq_Rules_mine : Fast.Rules.mine O = Aggregate.Tree.Rec.mine O := by
  delta Fast.Rules.mine Aggregate.Tree.Rec.mine
  simp only [eq_var, eq_stmt]

theorem sim_Rules_claim {i v} :
    Sim (Aggregate.Tree.Rec.claim O i v)
      (Fast.Rules.claim O i v) := by
  unfold Aggregate.Tree.Rec.claim Fast.Rules.claim
  simp only [eq_Rules_mine]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_eqK

theorem sim_Rules_ripple {l carry} : Sim (Aggregate.Tree.Rec.ripple O l carry) (Fast.Rules.ripple O l carry) := by
  induction l generalizing carry with
  | nil => exact Sim.pure _
  | cons x l ih =>
    unfold Aggregate.Tree.Rec.ripple Fast.Rules.ripple
    simp only [eq_add]
    exact Sim.bind sim_Rules_andWires fun _ => Sim.bind ih fun _ => Sim.pure _

theorem sim_Rules_weighted {low top weight} :
    Sim (Aggregate.Tree.Rec.weighted O low top weight)
      (Fast.Rules.weighted O low top weight) := by
  unfold Aggregate.Tree.Rec.weighted Fast.Rules.weighted
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply sim_Rules_ripple

theorem sim_Rules_plus {x y} :
    Sim (Aggregate.Tree.Rec.plus O x y)
      (Fast.Rules.plus O x y) := by
  unfold Aggregate.Tree.Rec.plus Fast.Rules.plus
  simp only [eq_scale, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_hintK
     | with_reducible apply sim_Rules_assertMasked | with_reducible apply sim_and | with_reducible apply sim_eqK

theorem sim_Rules_atMost {low high} :
    Sim (Aggregate.Tree.Rec.atMost O low high)
      (Fast.Rules.atMost O low high) := by
  unfold Aggregate.Tree.Rec.atMost Fast.Rules.atMost
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_hintK
     | with_reducible apply sim_Rules_plus | with_reducible apply sim_eqK

theorem sim_Rules_below {a b} :
    Sim (Aggregate.Tree.Rec.below O a b)
      (Fast.Rules.below O a b) := by
  unfold Aggregate.Tree.Rec.below Fast.Rules.below
  simp only [eq_add, eq_scale, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_hintK
     | with_reducible apply sim_Rules_assertMasked | with_reducible apply sim_and | with_reducible apply sim_eqK

theorem sim_Rules_middleLevel {a} :
    Sim (Aggregate.Tree.Rec.middleLevel O a)
      (Fast.Rules.middleLevel O a) := by
  unfold Aggregate.Tree.Rec.middleLevel Fast.Rules.middleLevel
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rules_assertMasked

theorem sim_Rules_plane {clear start column e} :
    Sim (Aggregate.Tree.Rec.plane O clear start column e)
      (Fast.Rules.plane O (Fast.Rules.cut clear) start column e) := by
  unfold Aggregate.Tree.Rec.plane Fast.Rules.plane
  simp only [look_cut, eq_scale, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_and

theorem sim_Rules_columns {clear} :
    Sim (Aggregate.Tree.Rec.columns O clear)
      (Fast.Rules.columns O (Fast.Rules.cut clear)) := by
  unfold Aggregate.Tree.Rec.columns Fast.Rules.columns
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_each | with_reducible apply sim_Rules_plane
     | with_reducible apply sim_Rules_weighted

theorem sim_Rules_wrapRules {c digits bits clear count} :
    Sim (Aggregate.Tree.Rec.wrapRules O c digits bits clear count)
      (Fast.Rules.wrapRules O c digits bits clear count) := by
  unfold Aggregate.Tree.Rec.wrapRules Fast.Rules.wrapRules
  simp only [eq_one, eq_Rules_mine]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_each | with_reducible apply sim_Rules_placed | with_reducible apply sim_Rules_claim
     | with_reducible apply sim_Rules_columns | with_reducible apply sim_Rules_plus | with_reducible apply sim_eqK
     | with_reducible apply sim_Rules_atMost

theorem sim_Rules_wrapCircuit {c pre coms verify verify' clear count fold fold'}
    (hverify : ∀ a₀ b₀ c₀, Sim (verify a₀ b₀ c₀) (verify' a₀ b₀ c₀)) (hfold : ∀ a₀ b₀ c₀, Sim (fold a₀ b₀ c₀) (fold' a₀ b₀ c₀)) :
    Sim (Aggregate.Tree.Rec.wrapCircuit (α := α) (β := β) O c pre coms verify clear count fold)
      (Fast.Rules.wrapCircuit O c pre coms verify' clear count fold') := by
  unfold Aggregate.Tree.Rec.wrapCircuit Fast.Rules.wrapCircuit
  simp only [eq_salt, eq_Rules_mine]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Rules_claim | with_reducible apply sim_hashIn | with_reducible apply sim_hintK
     | with_reducible apply sim_assertBits | with_reducible apply sim_climb
     | with_reducible apply sim_Rules_wrapRules | with_reducible apply sim_flush | with_reducible apply hverify
     | with_reducible apply hfold

theorem eq_Rules_claims : @Fast.Rules.claims R _ _ O β = @Aggregate.Tree.Rec.Child.claims R _ _ O β := by
  delta Fast.Rules.claims Aggregate.Tree.Rec.Child.claims
  simp only [eq_joinAt]

theorem sim_Rules_copied {src dst n first others} :
    Sim (Aggregate.Tree.Rec.copied O src dst n first others)
      (Fast.Rules.copied O src dst n first others) := by
  unfold Aggregate.Tree.Rec.copied Fast.Rules.copied
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_each | with_reducible apply sim_Rules_claim | with_reducible apply sim_eqK

theorem sim_Rules_sameSalt {xs} :
    Sim (Aggregate.Tree.Rec.sameSalt O xs)
      (Fast.Rules.sameSalt O xs) := by
  unfold Aggregate.Tree.Rec.sameSalt Fast.Rules.sameSalt
  simp only [eq_Rules_mine]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_each | with_reducible apply sim_eqK

theorem sim_Rules_ordered {sw y₀ y₁} :
    Sim (Aggregate.Tree.Rec.ordered O sw y₀ y₁)
      (Fast.Rules.ordered O sw y₀ y₁) := by
  unfold Aggregate.Tree.Rec.ordered Fast.Rules.ordered
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply sim_mulKK

theorem sim_Rules_counts {sw x y place most} :
    Sim (Aggregate.Tree.Rec.counts O sw x y place most)
      (Fast.Rules.counts O sw x y place most) := by
  unfold Aggregate.Tree.Rec.counts Fast.Rules.counts
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Rules_ordered | with_reducible apply sim_Rules_plus
     | with_reducible apply sim_Rules_atMost | with_reducible apply sim_Rules_claim

theorem sim_Rules_exact {n l} :
    Sim (Aggregate.Tree.Rec.exact O n l)
      (Fast.Rules.exact O n l) := by
  unfold Aggregate.Tree.Rec.exact Fast.Rules.exact
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rules_ripple | with_reducible apply sim_eqK

theorem sim_Rules_column {c sw x y j} :
    Sim (Aggregate.Tree.Rec.column O c sw x y j)
      (Fast.Rules.column O c sw (Fast.Rules.cut x) (Fast.Rules.cut y) j) := by
  unfold Aggregate.Tree.Rec.column Fast.Rules.column
  simp only [look_cut, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Rules_ordered | with_reducible apply sim_Rules_exact

theorem sim_Rules_joinRules {c x y} :
    Sim (Aggregate.Tree.Rec.joinRules O c x y)
      (Fast.Rules.joinRules O c (Fast.Rules.cut x) (Fast.Rules.cut y) x y) := by
  unfold Aggregate.Tree.Rec.joinRules Fast.Rules.joinRules
  simp only [eq_Rules_mine, look_cut, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Rules_middleLevel | with_reducible apply sim_Rules_below
     | with_reducible apply sim_Rules_copied | with_reducible apply sim_Rules_sameSalt
     | with_reducible apply sim_hintK | with_reducible apply sim_assertBits | with_reducible apply sim_each
     | with_reducible apply sim_Rules_ordered | with_reducible apply sim_and | with_reducible apply sim_eqK
     | with_reducible apply sim_Rules_claim | with_reducible apply sim_Rules_counts
     | with_reducible apply sim_Rules_column

theorem sim_Rules_joinCircuit {c core core' fold fold'}
    (hcore : ∀ a₀, Sim (core a₀) (core' a₀)) (hfold : ∀ a₀ b₀ c₀, Sim (fold a₀ b₀ c₀) (fold' a₀ b₀ c₀)) :
    Sim (Aggregate.Tree.Rec.joinCircuit (α := α) (β := β) O c core fold)
      (Fast.Rules.joinCircuit O c core' fold') := by
  unfold Aggregate.Tree.Rec.joinCircuit Fast.Rules.joinCircuit
  simp only [eq_stmt, eq_Rules_mine, eq_Rules_claims]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_each
     | with_reducible apply sim_Rules_joinRules | with_reducible apply sim_flush | with_reducible apply hcore
     | with_reducible apply hfold

theorem sim_Rules_outerRules {c x ys} :
    Sim (Aggregate.Tree.Rec.outerRules O c x ys)
      (Fast.Rules.outerRules O c (Fast.Rules.cut x) (ys.map Fast.Rules.cut) x ys) := by
  unfold Aggregate.Tree.Rec.outerRules Fast.Rules.outerRules
  simp only [eq_add, eq_Rules_mine, eq_one, look_cut, List.flatMap_map]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_each
     | with_reducible apply sim_Rules_middleLevel | with_reducible apply sim_Rules_below
     | with_reducible apply sim_Rules_copied | with_reducible apply sim_Rules_sameSalt
     | with_reducible apply sim_Rules_union | with_reducible apply sim_Rules_claim

theorem sim_Rules_outerCircuit {c k core core' fold fold'}
    (hcore : ∀ a₀, Sim (core a₀) (core' a₀)) (hfold : ∀ a₀ b₀ c₀, Sim (fold a₀ b₀ c₀) (fold' a₀ b₀ c₀)) :
    Sim (Aggregate.Tree.Rec.outerCircuit (α := α) (β := β) O c k core fold)
      (Fast.Rules.outerCircuit O c k core' fold') := by
  unfold Aggregate.Tree.Rec.outerCircuit Fast.Rules.outerCircuit
  simp only [eq_stmt, eq_Rules_mine, eq_Rules_claims]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rules_claim | with_reducible apply sim_each
     | with_reducible apply sim_Rules_outerRules | with_reducible apply sim_flush | with_reducible apply hcore
     | with_reducible apply hfold

end Aggregate.Iop.Fidelity.Kernel
