import Refine.SeedEngineFirm.Statement.Mirror
import Refine.SeedEngineFirm.Statement.Pour
import Refine.SeedEngineFirm.Statement.Program
/-! # Audits

Section 4 of specs/exact-robust.md. The program of an audit holds copies of the rows of closed attempts, on given copies of all that they read.
The claims name the calls of the builder, of Run and of Relay on which these calls rest. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Build (word vec snoc)
open Builder (importLine)
open seed_engine.firm.audit (Draft Audit)

/-- g_a, from the name, index and last digest of each of one to five attempts, of which no two share name and index. -/
def auditName (kid : Bytes) (l : List (Bytes × ℕ × Bytes)) : Option Bytes :=
  if l ≠ [] ∧ l.length ≤ 5 ∧ (l.map fun a => (a.1, a.2.1)).Nodup then
    some (digest "seed-engine/firm-audit" (kid ++ le 1 l.length ++ l.flatMap fun a => a.1 ++ le 2 a.2.1 ++ a.2.2)) else none

/-- The draft after take. A line with a star is refused, after the lines before it. -/
def taking (d : Draft) (P : Plan) (r attempt : ℕ) : Bool × Draft :=
  let lines := audited P r attempt
  if d.refused = false ∧ d.taken.val.length < 5 ∧ P.terms = d.terms ∧ P.parties.preparers = d.online ∧ ¬ IsAudit P ∧ P.run ∧ lines ≠ [] then
    let plain := lines.takeWhile fun i => (line P i).form.star = none
    let y := (plain.forM (importLine P) (d.program, ⟨vec [], vec []⟩)).2
    if plain = lines then (true, { d with program := y.1, taken := snoc d.taken y.2 }) else (false, { d with program := y.1, refused := true })
  else (false, { d with refused := true })
/-- Sets entry b of a list to entry a of another, or to nothing, for each pair in turn. -/
def poured (good : Prop) (pairs : List (ℕ × ℕ)) (src into : List store.Data) : List store.Data :=
  pairs.foldl (fun l a => l.set a.2 (if good then src.getD a.1 .None else .None)) into
/-- The store s' is s filled from the store u of attempt i if all is there, and else with the attempt left empty. With no attempt i, or if s has another count
of points or too few public vectors, the result is Order and s' is s. -/
def Filled (A : Audit) (i : ℕ) (s u : store.Store) (r : core.result.Result Unit Abort) (s' : store.Store) : Prop :=
  match A.taken.val[i]?.filter fun _ => s.points.val.length = A.plan.nodes.val.length ∧ A.plan.publics.val.length ≤ s.publics.val.length with
  | none => r = .Err .Order ∧ s' = s
  | some t =>
    let wires := t.wires.val.map fun x => (x.1.val, x.2.val); let shown := t.publics.val.map fun x => (x.1.val, x.2.val)
    let good : Prop := (∀ a ∈ wires, u.points.val.getD a.1 .None ≠ .None) ∧ ∀ a ∈ shown, u.publics.val.getD a.1 .None ≠ .None
    r = (@ite _ good (propDecidable _) (.Ok ()) (.Err .Order)) ∧
      s' = { s with points := vec (poured good wires u.points.val s.points.val), publics := vec (poured good shown u.publics.val s.publics.val) }
/-- The copies exist in the plan of the audit, and the store u holds no vector over P. -/
def Fillable (A : Audit) (u : store.Store) : Prop := (∀ t ∈ A.taken.val, (∀ a ∈ t.wires.val, a.2.val < A.plan.nodes.val.length) ∧
  ∀ a ∈ t.publics.val, a.2.val < A.plan.publics.val.length) ∧ ∀ d ∈ u.points.val ++ u.publics.val, ∀ l, d ≠ .Six l
/-- u is a firm run, no audit, and closed. -/
def ClosedRun (u : run.Run) : Prop := u.plan.run ∧ ¬ IsAudit u.plan ∧ u.stage ≠ .Stopped ∧ ∃ s ∈ u.firm, s.phase = .Closed
/-- The size of the copies that take makes, as the builder counts it. -/
def copying (c : Program) (P : Plan) (r attempt : ℕ) : ℕ :=
  ((audited P r attempt).map fun i => (Builder.Call.copy P (word i) ⟨vec [], vec []⟩).cost c).sum
/-- P keeps the rules on firm plans, and the program has room for the copies. -/
def Importable (c : Program) (P : Plan) (r attempt : ℕ) : Prop := FirmOk P ∧
  ∀ k ∈ [c.plan.nodes.val.length, c.plan.publics.val.length, c.plan.lines.val.length], k + copying c P r attempt < cap
/-- The drafts that new and take give with no refusal, the plans of their attempts, and a bound on their size under 2^31, in which copies count seven times. -/
inductive Drafted : Draft → List Plan → ℕ → Prop
  | new t U position n : Valid t → 4 * position.val + 4 ≤ n → n < 2 ^ 31 →
      Drafted ⟨t, U, Full.named 0#usize position (Builder.audit t U), vec [], false⟩ [] n
  | take {d l n m} P r attempt : Drafted d l n → FirmOk P → (taking d P r attempt).1 = true → n + 7 * copying d.program P r attempt ≤ m →
      m < 2 ^ 31 → Drafted (taking d P r attempt).2 (l ++ [P]) m

/-- The name of an audit. -/
def NamesAudit : Prop := Words64 → ∀ (kid : Array U8 64#usize) (l : Slice (Array U8 64#usize × U16 × Array U8 64#usize)),
  firm.audit.name kid l ⦃ r => Matches (fun a b => bytes a.val = b) r
    (orElse .Order (auditName (bytes kid.val) (l.val.map fun a => (bytes a.1.val, a.2.1.val, bytes a.2.2.val)))) ⦄

/-- **The draft** starts on a firm audit with one name, takes closed attempts and ends with one tally on all lines. -/
def Drafts : Prop := Words64 →
  (∀ (P : Plan) position c c', program.firm.Program.firm_audit P.terms P.parties.preparers = .ok c →
    program.runs.Program.named c 0#usize position = .ok c' →
    firm.audit.Draft.new P position = .ok ⟨P.terms, P.parties.preparers, c', vec [], false⟩) ∧ ∀ d : Draft,
  (∀ P (r attempt : Usize), Importable d.program P r.val attempt.val → r.val < cap → let y := taking d P r.val attempt.val
    firm.audit.Draft.take d P r attempt = .ok (if y.1 then .Ok () else .Err .Order, y.2)) ∧
  if d.refused ∨ d.taken.val = [] then firm.audit.Draft.finish d = .ok (.Err .Order) else
    ∀ check c r c', program.runs.Program.tally d.program 0#usize 0#usize = .ok (check, c) → program.runs.Program.grow c = .ok (r, c') →
      firm.audit.Draft.finish d = .ok (match r with | .Ok P => .Ok ⟨P, check, d.taken⟩ | .Err e => .Err e)

/-- **A finished draft** keeps the rules on firm plans, and its copies read as their originals. -/
def Finished : Prop := Words64 →
  (∀ (P : Plan) (position : Usize) n, Valid P.terms → 4 * position.val + 4 ≤ n → n < 2 ^ 31 →
    firm.audit.Draft.new P position ⦃ d => Drafted d [] n ∧ d.terms = P.terms ∧ d.online = P.parties.preparers ⦄) ∧
  ∀ d l n, Drafted d l n → (∀ P r attempt, FirmOk P → n + copying d.program P r attempt < cap → Importable d.program P r attempt) ∧
    let c := Builder.tally 0#usize 0#usize d.program; let y := (Builder.grow c.2).1
    (l ≠ [] → n + 2 ^ 19 + (Builder.Call.old .grow).cost c.2 < 2 ^ 31 →
      firm.audit.Draft.finish d = .ok (y.elim (.Err .Order) fun P => .Ok ⟨P, c.1, d.taken⟩) ∧ ∀ P ∈ y, FirmOk P ∧ IsAudit P ∧
        P.terms = d.terms ∧ P.parties.preparers = d.online ∧ List.Forall₂ (fun Q t => Alike Q P t) l d.taken.val)

/-- **The parts of an audit** open on its plan, and are filled attempt by attempt, from closed runs on the same set-up and from mirrors of the same
kind. A refusal stops the run of a party. -/
def Audits : Prop := Words64 → ∀ (X : Ext) (A : Audit),
  (∀ k nm first coins, firm.audit.Audit.open A k (nm, first) coins = run.firm.Run.open_firm k nm (Array.make 1#usize [first]).to_slice A.plan coins) ∧
  (∀ nm, firm.audit.Audit.relay A nm = relay.Relay.open A.plan nm) ∧
  (∀ (i : Usize) (r u : run.Run), Fillable A u.store → firm.audit.Audit.pour A i r u ⦃ x r' =>
    if (r.stage = .Ready ∨ r.stage = .Prepared) ∧ r.done.val = 0 ∧ IsAudit r.plan ∧ r.me = u.me ∧ r.setup = u.setup ∧ ClosedRun u then
      ∃ s, Filled A i.val r.store u.store x s ∧ if x = .Ok () then r' = { r with store := s } else run.Run.stop { r with store := s } = .ok r'
    else x = .Err .Order ∧ run.Run.stop r = .ok r' ⦄) ∧
  ∀ (i : Usize) (M u : firm.mirror.Mirror), Fillable A u.store →
    firm.audit.Audit.fill A i M u ⦃ x M' => if M.shadow = u.shadow then ∃ s, M' = { M with store := s } ∧ Filled A i.val M.store u.store x s
      else x = .Err .Order ∧ M' = M ⦄

end Refine.SeedEngineFirm
