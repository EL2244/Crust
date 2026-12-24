import RobustTables.Proof.Sworn.Plan
import RobustTools.Proof.Accounts

/-! # Masks and veils go out of the real game -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

namespace Unmask
section General
variable {Q Z α σ : Type} {A : Q → Type} {V : Z → Type}
/-- Code for the first family passes a host that hands its calls on. -/
theorem lift_serve {Q' : Type} {A' : Q' → Type} {k : (x : Q ⊕ Z) → σ → Prog Q' A' (Two A V x × σ)} {f : (x : Q) → Prog Q' A' (A x)}
    (h : ∀ z s, k (.inl z) s = (·, s) <$> f z) (x : Prog Q A α) (s : σ) : (lift x).serve k s = (·, s) <$> x.via f := by
  rw [lift, serve_via, ← serve_still]
  exact congrArg (fun k => x.serve k s) (funext₂ fun z s => (serve_call k (.inl z) s).trans (h z s))
/-- The service beside an environment, as code in this environment. -/
theorem beside_mean (E : Env Q A) (c : Prog (Q ⊕ Y.Γ.Call p.N) (Two A (Scheme.Call.Reply Y.Γ p.N)) α) (φ : α → ℝ≥0∞) :
    mean ((Y.Γ.beside p.N True E).law c) φ = mean (E.law (do let b ← sample (Y.Γ.start p.N); Prod.fst <$> c.serve logged b)) φ := by
  have e : (Y.Γ.beside p.N True E).answer = under E.answer (logged (Y := Y)) := by
    funext x u
    rcases x with z | x
    · simp only [under, logged, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · rfl
  rw [Env.law_sample_seq, mean_bind, Env.mean_law, e]
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
  refine (mean_map _ _ _).trans ?_
  rw [Env.mean_law]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]
  rfl
end General

variable (C' : Finset p.Party) (Q : ℕ) (key : Key) {α : Type} (A : Y.Player C α) (test : X.Look α)
/-- The adversary, all honest code but the steps of accounts, and the test. -/
def caller : Y.Over C (Y.Oracle C) Oracle.Val Prop := do
  let r ← A.serve (host C' Q key) (({}, {}, {}), {})
  port (routed (test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2))
theorem tested_eq : tested C' Q key A test = sample (unif (Y.Streams C)) >>= fun t =>
    (caller C' Q key A test).via (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2) := by
  refine congrArg (sample _ >>= ·) (funext fun t => ?_)
  rw [caller, via_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  simp only [port, lift, via_via, via_call, Accounting.real]
theorem realRun_eq : realRun C' Q key A test = (fun r => r.2.foul ∨ r.1) <$> (do
    let b ← sample (Y.Γ.start p.N); Prod.fst <$> ((caller C' Q key A test).serve (feignedActs extra) .start).serve logged b) := by
  have e {α : Type} (x : Y.Code C α) (L : Log Y C) (b : Keys Y) :
      ((port x : Y.Over C _ _ α).serve (feignedActs extra) L).serve logged b = (fun a => ((a, L), b)) <$> x := by
    rw [port, lift_serve (f := call) (fun _ _ => rfl), via_self, serve_map, lift_serve (f := call) (fun _ _ => rfl), via_self, Functor.map_map]
  simp only [realRun, lowered, caller, serve_seq, _root_.map_bind, e, Functor.map_map]
end Unmask
open Unmask

theorem real : Real := fun p X Y C C' Q ν key α A test ok => by
  have h := RobustTools.Proof.accounts p.Party p.f (Y.accounting C) ok.fine _ _ (Y.Γ.beside p.N True (Y.oraclesBy C ν.1 ν.2))
    (fun r g e => lift (extra (.inl (.step r g e)))) _ (caller C' Q key A test) (fun a => ind a) fun _ => ind_le_one _
  rw [tested_eq, Env.law_sample_seq, ← mean_ind_true]
  refine h.trans (le_of_eq ?_)
  rw [add_zero, beside_mean, drawn, ← Env.law_random, ← oracles_eq, realRun_eq, Env.law_map, ← mean_ind_true, mean_map]
  refine congrArg _ (funext fun r => ?_)
  by_cases f : r.2.foul <;> simp [f]

end RobustTables.Sworn
