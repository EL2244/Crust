import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Real

/-! # Masks and veils go out of the real game, on each pair of streams of the run -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Sworn.Unmask (lift_serve beside_mean)

namespace Unmask
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) {α : Type} (A : J.Player C α) (test : X.Test α)
/-- The adversary, all honest code but the steps of accounts, and the test. -/
def caller : J.Over C (J.Oracle C) Oracle.Val Prop := do
  let r ← A.serve (host U w.1 w.2 Q key) (first J C, fun _ _ => none, {})
  port ((· ∨ r.2.1.1.2.2) <$> hashing (test r.1 r.2.1.1.1.2.1.toCore r.2.1.1.1.2.2))
theorem tested_eq : tested U Q key A test = sample (wordStreams (J.R.words C)) >>= fun w₁ => sample (tallyStreams (J.R.tallying C)) >>= fun w₂ =>
    sample (unif (J.Streams C)) >>= fun k =>
      (caller U (w₁, w₂) Q key A test).via (Groups.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2) := by
  refine congrArg (sample _ >>= ·) (funext fun w₁ => congrArg (sample _ >>= ·) (funext fun w₂ => congrArg (sample _ >>= ·) (funext fun k => ?_)))
  rw [caller, via_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  simp only [port, hashing, lift, via_map, via_via, via_call, Groups.real]
theorem realRun_eq : realRun U w Q key A test = (fun r => r.2.foul ∨ r.1) <$> (do
    let b ← sample (J.Y.Γ.start p.N); Prod.fst <$> ((caller U w Q key A test).serve (feignedActs extra) .start).serve logged b) := by
  have e {α : Type} (x : J.Code C α) (L : Log J C) (b : Keys J.Y) :
      ((port x : J.Over C _ _ α).serve (feignedActs extra) L).serve logged b = (fun a => ((a, L), b)) <$> x := by
    rw [port, lift_serve (f := call) (fun _ _ => rfl), via_self, serve_map, lift_serve (f := call) (fun _ _ => rfl), via_self, Functor.map_map]
  simp only [realRun, lowered, caller, serve_seq, _root_.map_bind, e, Functor.map_map]
end Unmask
open Unmask

theorem real_of (view : JoinedAccounts) : Real := fun p X J _ _ C U Q ν key α A test ok => by
  rw [tested_eq, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun w₁ _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun w₂ _ => ?_
  have h := view p.Party p.f (J.accounting C) (fine_of ok) _ _ (J.Y.Γ.beside p.N True (J.oracles C ν.1 ν.2))
    (fun r g e => lift (extra (.inl (.step r g e)))) _ (caller U (w₁, w₂) Q key A test) (fun a => ind a) fun _ => ind_le_one _
  rw [Env.law_sample_seq]
  refine h.trans (le_of_eq ?_)
  rw [add_zero, beside_mean, drawn, ← Env.law_random, ← oracles_eq, realRun_eq, Env.law_map, ← mean_ind_true, mean_map]
  refine congrArg _ (funext fun r => ?_)
  by_cases f : r.2.foul <;> simp [f]

end RobustTables.Knitting
