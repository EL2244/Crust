import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathOpen
open Aggregate.Iop.KeyLists Refine.Aggregate

namespace Aggregate.Reader.Mod
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call)
open Aggregate.Iop.KeyLists (saltOf)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

theorem _root_.Refine.Aggregate.kind_of_serves {b : Cls} {n : ℕ} (h : Serves b n) : (kindOf own b).isSome = true := by
  have all : ∀ b : Cls, table.lookup b.val ≠ none → (kindOf own b).isSome = true := by decide +kernel
  exact all b h.1
/-- The parts of an aggregate's bytes: the class byte, the entries, and the tail after them. -/
def _root_.Refine.Aggregate.clsOf (o : Mod.Scheme.Given Nw) : Cls := o.bytes.headD 0
@[inherit_doc clsOf]
def _root_.Refine.Aggregate.entriesOf (o : Mod.Scheme.Given Nw) : ℕ → Entry := fun c =>
  entryOf ((o.bytes.drop (1 + c * entryLen (listSize o.com))).take (entryLen (listSize o.com)))
@[inherit_doc clsOf]
def _root_.Refine.Aggregate.tailOf (o : Mod.Scheme.Given Nw) : Bytes := o.bytes.drop (1 + innerCount (clsOf o) * entryLen (listSize o.com))

def _root_.Refine.Aggregate.Shaped (o : Mod.Scheme.Given Nw) : Prop :=
  let n := listSize o.com
  let b := clsOf o
  Serves b n ∧ 1 + innerCount b * entryLen n ≤ o.bytes.length ∧ o.bytes.length ≤ maxLen n ∧
    8 ∣ (tailOf o).length ∧ 32 * (Mod.Scheme.cz b + 24) ≤ (tailOf o).length ∧
    Steps (classOf n) n (innerCount b) o.call (entriesOf o)

variable (F : Mod.Scheme.Fixed Nw)

noncomputable def _root_.Refine.Aggregate.stmtFrom (o : Mod.Scheme.Given Nw) : List Word :=
  Mod.Scheme.statement F o.com (clsOf o) (names (classOf (listSize o.com)) o.call (entriesOf o)) (pt (wordsOf (tailOf o)))

def _root_.Refine.Aggregate.AccOk (o : Mod.Scheme.Given Nw) : Prop :=
  Mod.Scheme.AccTrue F (clsOf o) (stmtFrom F o) (names (classOf (listSize o.com)) o.call (entriesOf o))

noncomputable def _root_.Refine.Aggregate.coreOf (o : Mod.Scheme.Given Nw) (kd : Kind) (id : List Word) : Calls (Option Tx) :=
  outerCheck (clsOf o) (Mod.Scheme.sysOf F (clsOf o) (stmtFrom F o)) kd (pinOf own (clsOf o)).cols id (stmtFrom F o)
    ((wordsOf (tailOf o)).drop (4 * (Mod.Scheme.cz (clsOf o) + 24)))

noncomputable def _root_.Refine.Aggregate.nameOf (id : Val) (o : Mod.Scheme.Given Nw) : List Word :=
  List.ofFn (cv id) ++ 0 :: (Mod.Scheme.statement F o.com (clsOf o) (names (classOf (listSize o.com)) o.call (entriesOf o))
    (pt (wordsOf (tailOf o)))).tail

theorem _root_.Refine.Aggregate.parse_on (g : Cell Srt → Val) (id : Val) (o : Mod.Scheme.Given Nw) :
    (parse F id o).on g =
      if (cv (g (.keys o.com)) = cv id ∧ Opens o.com) ∧ Shaped o ∧ AccOk F o then
        (kindOf own (clsOf o)).bind fun kd =>
          ((coreOf F o kd (List.ofFn (cv (g (.keys o.com))))).on g).bind fun t =>
            t.link.past.map fun ch => (entriesOf o, pt (wordsOf (tailOf o)), ⟨ch, cut [], o.com, t.rows, t.nodes⟩)
      else none := by
  rw [parse, Calls.on, apply_ite (Calls.on g)]
  refine if_congr ?_ ?_ rfl
  · simp only [Shaped, AccOk, and_assoc]
    rfl
  · show ((kindOf own (clsOf o)).elim _ _ : Calls _).on g = _
    cases kindOf own (clsOf o) with
    | none => rfl
    | some kd => exact Calls.on_bind g _ _

end Aggregate.Reader.Mod
