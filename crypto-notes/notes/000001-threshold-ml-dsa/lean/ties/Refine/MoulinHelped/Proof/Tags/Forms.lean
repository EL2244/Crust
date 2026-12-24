import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Proof.Channel.Base
import Refine.MoulinHelped.Proof.Engine.Ext
import Rust.MoulinHelped.Types
open MoulinMajority MoulinMajority.Check MoulinHelped
/-! # tags.rs: how the tag test is read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped
open Refine.Helped.Ext (ExtIs)
variable {G : Setup}

/-- The parties that store the share, in order. -/
def testersOf (t : MoulinHelped.Task G) : List (Party G) := if t.receivers = ∅ then t.partyList else t.receiverList
/-- The form of a list with c elements, the names of the lists, and their counts of elements. -/
def formOf (c : ℕ) : Form := (List.replicate c [(false, 8), (true, 16)]).flatten
def nameOf : ℕ → String | 1 => "coin" | 2 => "tag key" | 3 => "tag gap" | _ => "tag test"
def countOf (t : MoulinHelped.Task G) (i : ℕ) : ℕ := if i = 2 then if t.receivers = ∅ then 2 else 3 else 1
/-- A party's entry in list i (1 to 4), from its record x, the test's values, the sums s of the triples, the further entry
more of list 2, and the values z that the lists before it opened. -/
def entryOf (n : ℕ) (x test s : Vals) (more : Kp × Kq → Vals) (i : ℕ) (z : List Vals) : Vals :=
  let e := element test; let r := wide (z.getD 0 0)
  match i with
  | 1 => narrow (e n)
  | 2 => cat (8, 16) (narrow (tagKey x - e 0)) (cat (8, 16) (narrow (combineBy r (shareBlock x) - e 1)) (more r))
  | 3 => let l := element (z.getD 1 0); narrow (l 0 * (l 1 + e 1) + l 1 * e 0 + (e 2 + element s 0) - combineBy r (tagAt x) - e 4)
  | _ => narrow (wide (z.getD 2 0) * e 3 + (e 5 + element s 1))
abbrev Pair := alloc.vec.Vec field.Fp × alloc.vec.Vec field.Fq
/-- The pair holds the first m values of v in the two fields. -/
def PairIs (d : Pair) (m : ℕ × ℕ) (v : Vals) : Prop := HoldsP d.1.val m.1 v ∧ HoldsQ d.2.val m.2 v
/-- Key generation deals nothing. In resharing, more is the random sum of the dealt values. -/
def Dealt (t : MoulinHelped.Task G) (d : Pair) (more : Kp × Kq → Vals) : Prop :=
  if t.receivers = ∅ then d.1.val = [] ∧ d.2.val = [] else ∃ m y, PairIs d (m.1 + 8, m.2 + 16) y ∧ ∀ r, more r = fitSum m r y
/-- What a party brings to the test: the record x, the n + 1 elements of the test's values, the sums, and the dealt values. -/
structure Brings (t : MoulinHelped.Task G) (held test' sums dealt : Pair) (n : ℕ) (x test s : Vals) (more : Kp × Kq → Vals) : Prop where
  (held : PairIs held (5912, 2608) x) (test : PairIs test' (8 * (n + 1), 16 * (n + 1)) test) (sums : PairIs sums (16, 32) s)
  (dealt : Dealt t dealt more) (size : 6 ≤ n ∧ n ≤ 63)
/-- The test has sent i lists, and those before the last opened z. The dealt values are held up to list 2. The coordinator's follower is no party. -/
structure TagIs (t : MoulinHelped.Task G) (party : Prop) (tt : tags.TagTest) (n : ℕ) (x test s : Vals) (more : Kp × Kq → Vals) (i : ℕ) (z : List Vals) : Prop where
  brings : party → ∃ d, Brings t (tt.p.held, tt.q.held) (tt.p.test, tt.q.test) (tt.p.sums, tt.q.sums) d n x test s more ∧
    (i < 2 → d = (tt.p.dealt, tt.q.dealt))
  step : tt.step.val = i
  opened : z.length + 1 = max i 1
  coin : party → 2 ≤ i → KIs tt.p.coin (wide (z.getD 0 0)).1 ∧ KqIs tt.q.coin (wide (z.getD 0 0)).2
/-- The message of list i, with the entry y at a party. -/
def Sends (l : Link G) (i : ℕ) (party : Prop) (y : Vals) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  ∃ c entry, m.1.val = [c] ∧ m.2.val = [entry] ∧ FieldIs l c (.echo (nameOf i) (testersOf l.task) (testersOf l.task) (formOf (countOf l.task i)) []) ∧
    (party → bytes entry.val = MoulinHelped.pack (formOf (countOf l.task i)) y)

end Refine.Helped.Tags
