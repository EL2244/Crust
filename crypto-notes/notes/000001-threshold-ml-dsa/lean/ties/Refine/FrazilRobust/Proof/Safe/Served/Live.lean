import Refine.FrazilRobust.Proof.Safe.Served.Base
import Refine.FrazilRobust.Proof.Safe.Plans
import Refine.SeedEngineFirm.Statement.Disputes
import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Defs
import Refine.FrazilRobust.Proof.Safe.Served.Desk
/-! # What the engine's states keep while a coordinator serves -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open Refine.SeedEngineFirm.Dispute (View Tested IsSearch IsOuter Full SearchesOn BoundsOn)

/-! ## Sheets -/
/-- A sheet on prover j, with at most n entries and bytes of names. -/
def Sheeted (t : Terms) (j n : ℕ) (s : Sheet) : Prop :=
  ∃ p, IsSheet s p ∧ p.terms = t ∧ p.j = j ∧ entries p.book ≤ n ∧ p.named.length ≤ n
/-- A sheet on which an account can be summed up. -/
def Shadowed (t : Terms) (j : ℕ) (s : Sheet) : Prop := ∃ p, IsSheet s p ∧ p.Room 0 ∧ p.j = j ∧ p.terms = t
/-- A case with such a sheet. -/
def Cased (t : Terms) (j : ℕ) (y : Bytes × Sheet) : Prop := y.1.length < 2 ^ 20 ∧ Shadowed t j y.2

variable [X : Ext]
/-- The mirror and the record of a run for u whose check has failed, after the rows of n provers. -/
def Checking (n : ℕ) (R : case.Rows) : Prop := ∀ aes, Sheets.Checking aes none True n R
/-- The sheets of a call for accounts. -/
def LiveInquiry (I : Inquiry) : Prop := match I.run with
  | none => ∃ t l, List.Forall₂ (Shadowed t) l I.shadows.val ∧ l.Sublist (rising I.provers.val)
  | some x => Checking 0 x.2
/-- A search in one ring. -/
def Seeking (G : Plan) (s : Search) (aid : dead.Aid) : Prop := ∃ (R T : Type) (_ : CommRing R) (D : ℕ → Dead R T) (mk : _) (v : View R) (W : _) (n : ℕ),
  SearchesOn D mk ∧ BoundsOn D ∧ (∀ m y d, (D m).Holds d [y] → ∃ z, AreRows m (D m).whole 1 d z) ∧ v.P = G ∧ Dispute.Rules v.toSeen s.views.val.length ∧
  Dispute.Shown v.toSeen ∧ Tested (D (deg G)) v ∧ Full G s.log ∧ IsOuter dead.Aid.Insts.Seed_engineFirmDisputeOuter aid v.toSeen ∧
  IsSearch (D (deg G)) mk s v W n
/-- The engine's part of a batch in work. -/
def LiveWatch (g : Group) (w : Watch) : Prop := match w.stage with
  | .Batch r L locked => ∃ x, BatchPlan w.terms w.source L r.plan ∧ SeedEngineFirm.Keeps r.plan r x ∧ Filled r.plan x ∧ (locked → Batch.rounds r.plan < x.views.length)
  | .Run r O => ∃ x, RunPlan w.terms w.source O r.plan ∧ Opening.new w.terms w.source = .ok (.Ok (O, r.plan)) ∧
      SeedEngineFirm.Keeps r.plan r x ∧ Filled r.plan x
  | .Dead s aid U => U.val < 2 ^ g.profile.n.val ∧ ∃ L, BatchPlan w.terms w.source L s.plan ∧ Seeking s.plan s aid
  | _ => True
def LiveWork (g : Group) : Work → Prop
  | .batch w => LiveWatch g w
  | .trial I none _ _ => LiveInquiry I
  | _ => True
/-- What a round of the batch w gives, with the state y after it. -/
def Followed (g : Group) (w : Watch) (next : Next) (y : Watch) : Prop := let U := crew w.source
  y.source = w.source ∧ y.terms = w.terms ∧ match next with
  | .Send kind V l => Asks g kind V.val l ∧ LiveWatch g y
  | .After before kind V l => (Asks g kind V.val l ∧ Leads U before.val ∧ (kind.val = 21 → 147 ≤ (owned l.val)[0]!.length)) ∧ LiveWatch g y
  | .Accounts before I => (Leads U before.val ∧ I.provers.val = U ∧ ∀ x ∈ [I.ask, I.case, I.beside], x.val.length < 2 ^ 24) ∧ LiveInquiry I
  | .End named late => named.val ||| late.val < 2 ^ g.profile.n.val
  | .Done x c => (y.digest = w.digest ∧ (w.stage = .Passed ∨ ∃ v, w.stage = .Sums v)) ∧ (x.digest, x.source) = (y.digest, y.source) ∧
      c.val.length < 2 ^ 36

end Refine.FrazilRobust.Proof.Served
