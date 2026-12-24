import OutsideTables.Statement.Claims

/-! # The code of the signers with one rule dropped

The code of `Book.act` and `Book.Lets` is written once more, with a switch for each rule. With no rule dropped it is the code of the statement. -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position)
variable {p : Profile}

/-- The rules: `S` has `T` members, Take needs a live batch, salts are fresh after a restart, all items of a list have one `S`, the seeds are tested, Mask waits for
them, a kit is marked masked, an Answer waits for a showing of 0, Respond waits for the Answer, a showing is tested, *spent* is final, and closing spends. -/
inductive Rule | size | live | salts | oneSet | seedTest | seedsFirst | masked | order | respond | showing | final | closing
variable (r : Option Rule) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (B : Book p)
/-- The rule `x` is kept. -/
abbrev On (x : Rule) : Prop := r ≠ some x

/-- `Book.act` with the rule `r` dropped. -/
def actBy (gate : Prop) (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .join j b => pure (if ∃ x ∈ B.orders b, (On r .size → x.Fits) ∧ j ∈ x.signers ∧ B.newest j = some (x.salt j) then
      (True, { B with newest := update B.newest j none, live := update B.live j (insert b (B.live j)) }) else (False, B))
  | .take j b w s => pure (if On r .live → b ∈ B.live j then
      let B := { B with live := update B.live j (B.live j \ {b}) }
      if gate then (True, { B.setMarks j fun y => if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y with
        took := update B.took j fun a => if a.unpair.1 = b then w a.unpair.2 else B.took j a, kept := update B.kept j (update (B.kept j) b s) })
      else (False, B)
    else (False, B))
  | .list j n msg pairs named => let l := B.listing j n msg pairs
      if pairs ≠ [] ∧ pairs.length ≤ 16 ∧ l.items.Nodup ∧ B.mark j (.coin n) = .free ∧
          ∀ y ∈ l.items, B.mark j y = .free ∧ (On r .oneSet → B.setOf y = B.setOf (.coin n)) then
        let B := ((B.setMarks j fun y => if y = .coin n then .spent else if y ∈ l.items then .listed n else B.mark j y).put j n { list := l }).calls j (.list l)
        if B.Agreed Cs l (.list l) then (fun e => (some (some e),
            { B.note n { list := l, seeds := e, named := named.isSome } with signed := msg :: B.signed })) <$> vault (.complete l C named)
        else pure (some none, B)
      else pure (none, B)
  | .mask j n i => (B.lists j n).elim (pure (none, B)) fun o => match (if On r .seedsFirst then o.seeds else some (o.seeds.getD 0)) with
    | some e => if i = o.picks.length ∧ i < o.list.positions.length then do
        match ← pick k o.list e i with
        | none => pure (none, B.close j n)
        | some π =>
          let x := o.list.at i; let v := View.mask o.list i π
          let B := ((B.setMarks j (update (B.mark j) (.kit x.kit) (if On r .masked then .masked n else .listed n))).put j n
            { o with picks := o.picks ++ [π] }).calls j v
          (B.records n).elim (pure (some none, B)) fun r => if B.Agreed Cs o.list v then
              (fun d => (some (some d), B.note n { r with masks := update r.masks i (some (π, d)) })) <$> vault (.mask x.attempt x.kit π.chal)
            else pure (some none, B)
      else pure (none, B.close j n)
    | none => pure (none, B.close j n)
  | .answer j n i => pure (B.onList j n fun o => match o.picks[i]?, o.told i with
    | some π, some v => if i ∉ o.answered ∧ (On r .order → i = 0 ∨ i - 1 ∈ o.refused) then let x := o.list.at i
        some (((B.setMarks j fun y => if y = .attempt x.attempt ∨ y = .kit x.kit then .spent else B.mark j y).put j n
          { o with answered := insert i o.answered }).calls j (.answer o.list i π v))
      else none
    | _, _ => none)
  | .respond j n i => pure (B.onList j n fun o => if (if On r .respond then i ∈ o.answered else o.told i ≠ none) then some B else none)
  | .show j n i b => pure (B.onList j n fun o => if i ∈ o.answered ∧ i ∉ o.refused ∧ gate then some (if b then
        let B' := B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ o.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
        if On r .final then B' else B'.setMarks j (update (B'.mark j) (.attempt (o.list.at i).attempt) .free)
      else B.put j n { o with refused := insert i o.refused }) else none)
  | .close j n => pure (True, B.leave j n fun _ => ¬ On r .closing)
  | .restart j => pure (True, { B.setMarks j fun _ => .spent with
      newest := update B.newest j none, live := update B.live j ∅, lists := update B.lists j fun _ => none
      salts := if On r .salts then B.salts else update B.salts j 0 })
  | x => B.act C Cs Q gate k x
/-- `Book.Lets` with the rule `r` dropped. -/
def letsBy : Call p → Prop
  | .seeds j n e => On r .seedTest → B.Lets (.seeds j n e)
  | .show j n i b => On r .showing → B.Lets (.show j n i b)
  | x => B.Lets x
def stepBy (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => actBy r C Cs Q B (letsBy r B x) k x
  | none => Book.step C Cs Q (B.Lets x) x B
/-- The adversary with the changed book around it. -/
def aroundBy {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => stepBy r C Cs Q x B) {}

theorem actBy_none (gate : Prop) (k : Public) (x : Call p) : actBy none C Cs Q B gate k x = B.act C Cs Q gate k x := by
  cases x <;> simp [actBy, Book.act, Book.close] <;> rfl
theorem letsBy_none (x : Call p) : letsBy none B x = B.Lets x := by cases x <;> simp [letsBy]
/-- With no rule dropped, the code is that of the statement. -/
theorem aroundBy_none {α : Type} (A : Adversary p α) : aroundBy none C Cs Q A = around C Cs Q A := by
  unfold aroundBy around
  congr 1
  funext x B
  cases x with
  | inl x => rfl
  | inr x =>
    show stepBy none C Cs Q x B = Book.step C Cs Q (B.Lets x) x B
    unfold stepBy
    split
    · next k e => rw [actBy_none, letsBy_none]; simp only [Book.step, e]
    · rfl

end OutsideTables.Controls
