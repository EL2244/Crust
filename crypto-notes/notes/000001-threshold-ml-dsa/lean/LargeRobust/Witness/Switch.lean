import LargeRobust.Statement.Claims

/-! # The code of holders with one rule dropped

The code of Book.act is written once more, with a switch for eight rules of the disputes. With no rule dropped it is the code of the statement. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly Finset Function Classical
open LargeTables (Profile)
variable {p : Profile} {W : Wires p}

/-- The rules: N - f votes for (D2), one burn for an item, the votes of members and the own point in (E1), the value 1 and the own point in (E3), the votes in (Z2),
and no Release on a burnt list. -/
inductive Rule | quorum | once | members | point | value | bit | helpers | burnt
variable (r : Option Rule) (C C' : Finset p.Party) (Q : ℕ) (B : Book W)
/-- The rule x is dropped. -/
abbrev Off (x : Rule) : Prop := r = some x

/-- Book.act with the rule r dropped. -/
def actBy (k : Public) : (x : Call W) → Code W (x.Reply × Book W)
  | .release j n P => (B.lists j n).elim (pure (none, B)) fun v => v.chal.elim (pure (none, B)) fun c =>
      if v.poly = none ∧ (B.Holds j v ∨ Off r .burnt) ∧ (v ∈ B.opened ∨ ∃ r ∈ B.records n, ∃ y ∈ r.numbered, y.1 = v ∧ v.toss = some r.toss) then
        (fun ok => if ok then (some {}, B.send j { v with poly := some P }) else (none, B)) <$> Book.meets C' j v c P
      else pure (none, B)
  | .burn j v G => if v.toss ≠ none ∧ B.Holds j v ∨
        v.poly = none ∧ B.Witness j v ∧ (B.All j v.list .free ∨ Off r .once ∧ ∃ u, B.All j v.list (.burnt u)) then pure (B.burning j v) else
      v.chal.elim (pure (none, B)) fun c => v.poly.elim (pure (none, B)) fun P =>
        if (B.Holds j v.second ∨ B.Witness j v ∧ B.All j v.list .free) ∧ (Off r .members ∨ G ⊆ v.list.signers ∧ B.Counts C G (p.f + 1) (.burn v)) then
          (fun ok => if ok ∨ Off r .point then B.burning j v else (none, B)) <$> Book.meets C' j v c P
        else pure (none, B)
  | .dispute j v G => if Off r .quorum ∧ v.poly = none ∧ B.All j v.list (.burnt v) ∧ B.Counts C G (p.f + 1) (.burn v) then do
        let κ : p.Toss ← vault (.toss v.list.coin)
        let y : Option W.F ← v.chal.elim (pure none) fun c => some <$> vault (.number v.attempt v.kit c false)
        pure (some { toss := some κ, value := y }, { B with opened := insert v B.opened })
      else B.act C C' Q k (.dispute j v G)
  | .pass j v R => if v ∈ B.told j ∧ B.All j v.list (.burnt v) ∧ (∀ R', .pass v R' ∉ B.votes j) ∧ R.natDegree ≤ p.f ∧ (R.eval W.slotE = 1 ∨ Off r .value) then
      (fun ok => if ok ∨ Off r .bit then (some {}, B.vote j (.pass v R)) else (none, B)) <$>
        vault (.onB j v.attempt v.kit v.number C' R)
    else pure (none, B)
  | .help j v G => if B.Witness j v ∧ v.poly ≠ none ∧ (Off r .helpers ∨ G ⊆ v.list.signers ∧ B.Counts C G (p.f + 1) (.unlock v)) ∧
        (B.mark j (.attempt v.attempt) = some .free ∨ B.mark j (.attempt v.attempt) = some (.burnt v)) then
      (fun z => (some { response := some z }, { B.setMarks j (update (B.mark j) (.attempt v.attempt) (some .spent)) with released := insert v B.released })) <$>
        vault (.response v.attempt (v.chal.getD 0))
    else pure (none, B)
  | x => B.act C C' Q k x
def stepBy (x : Call W) (B : Book W) : Code W (x.Reply × Book W) := match B.key with
  | some k => actBy r C C' Q B k x
  | none => Book.step C C' Q x B
/-- The adversary with the changed book around it. -/
def aroundBy {α : Type} (A : Adversary W α) : Code W (α × Book W) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun o => (o, o.2)) <$> stepBy r C C' Q x B) {}

theorem actBy_none (k : Public) (x : Call W) : actBy none C C' Q B k x = B.act C C' Q k x := by
  cases x <;> simp only [actBy, Book.act, Off, reduceCtorEq, or_false, false_and, false_or, if_false, and_assoc]
/-- **With no rule dropped, the code is that of the statement.** -/
theorem aroundBy_none {α : Type} (A : Adversary W α) : aroundBy none C C' Q A = around C C' Q A := by
  unfold aroundBy around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x =>
    refine congrArg (_ <$> ·) ?_
    unfold stepBy
    split
    · next k e => rw [actBy_none]; simp only [Book.step, e]
    · rfl

end LargeRobust.Witness
