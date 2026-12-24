import Refine.SeedEngineFirm.Statement.SheetCalls
import Refine.SeedEngineFirm.Proof.Sheet.Shelf
import Refine.SeedEngineFirm.Proof.Mirror
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Vectors.Bytes
/-! # The setting of the rows of a run -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)

/-- B is the plan of a mirror of a firm run. -/
def Online (B : Plan) : Prop := ∃ P b, FirmOk P ∧ Rowed P ∧ P.run = true ∧ B = bent P b
/-- The scene lies on such a plan, on the sheet p and on the store st, in which all wires that the rows read are there. -/
structure Staged (c : Scene) (p : Page) (st : store.Store) (lines : List ℕ) (last : ℕ) : Prop where
  plan : Online c.P
  sheet : c.P.terms = p.terms ∧ c.j = p.j ∧ c.j ∈ members (preparers c.P) ∧ (c.word.isSome ↔ p.owner.isSome)
  store : Stands c.P st c.x
  there : ∀ w ∈ c.wanted lines last, (c.x.points w).There
  check : (∀ n ∈ c.check, n < (tallies c.P).length) ∧ c.commit ≤ last ∧ last ≤ rounds c.P ∧ last < c.views.val.length
  lines : ∀ i ∈ lines, i < c.P.lines.val.length
/-- The dots that have inputs, whose lanes and grids the book holds. -/
def IsInner (v : alloc.vec.Vec (Dot × Usize)) (w : Making) : Prop := v.val.map (fun a => (a.1, a.2.val)) = w.inner ∧
  (∀ a ∈ w.inner, a.2 + a.1.rows.val * a.1.cols.val * a.1.outer.val ≤ w.book.shorts) ∧ w.inner.length ≤ w.book.grids.length
/-- The sheet s and the vectors left stand for the state w. -/
structure Holding (c : Scene) (p : Page) (s : Sheet) (left : Left) (w : Making) : Prop where
  sheet : IsSheet s { p with book := w.book }
  rest : left.rest.val.length = c.P.steps.val.length ∧ ∀ q (h : q < left.rest.val.length),
    IsVec (deg c.P) 1 (step c.P q).ring (step c.P q).count.val left.rest.val[q] (w.rest q)
  inner : IsInner left.inner w
  ends : List.Forall₂ (fun d a => IsVec (deg c.P) 1 a.1 1 d a.2 ∧ a.2.There) left.ends.val ((c.tests.map (·.ring)).zip w.ends) ∧
    w.ends.length ≤ c.tests.length
/-- A step never takes entries from the book. -/
def Grows {α : Type} (m : Rowing α) : Prop := ∀ w y, m w = some y → entries w.book ≤ entries y.2.book
/-- The rows of a vector on bits or residues, from its linear part. -/
def laneRows (c : Scene) (l : Load) (lin : Vec) : Rowing Unit := match l.ring with
  | .Bit => modify fun w => { w with book.k := c.bitRows l lin.ks w.book.k }
  | .Residue => modify fun w => { w with book.f := rowsOn w.book.f (lin.qs.map inF) }
  | _ => c.shortRows l lin.ss

variable {B : Plan}
theorem Online.laid (h : Online B) : Laid B := by
  obtain ⟨P, b, F, -, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  refine ⟨Mirror.bent_framed (firmMirrored_holds P F) fun _ w U c => ?_, ?_, ?_⟩
  · by_cases k : w < P.nodes.val.length
    · exact (O.wires _ (by rw [node, getElem!_pos P.nodes.val _ k]; exact List.getElem_mem k)).2.1 U c
    · rw [node, getElem!_neg P.nodes.val _ k] at c; cases c
  · cases b <;> exact F.laid.span
  · cases b <;> exact F.laid.tallies
/-- What a mirror leaves of the plan. -/
theorem bent_same (P : Plan) (b : Bool) : (bent P b).steps = P.steps ∧ (bent P b).terms = P.terms ∧ (bent P b).parties = P.parties ∧
    (bent P b).firm = P.firm ∧ (bent P b).lines = P.lines ∧ (bent P b).run = P.run ∧ (bent P b).rounds = P.rounds ∧
    (∀ r, loads (bent P b) r = loads P r) ∧ (∀ r, asks (bent P b) r = asks P r) ∧ ∀ p, step (bent P b) p = step P p := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
