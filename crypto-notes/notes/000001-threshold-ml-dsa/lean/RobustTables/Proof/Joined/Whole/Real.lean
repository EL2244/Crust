import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.Real
import RobustTables.Proof.Joined.View

/-! # Masks and veils go out of the real game, on each key and each choice of streams -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Unmask (lift_serve beside_mean)

namespace Unmask
variable (Z : Setup E J) (e : Hid E) (A : Player E J (Bytes × Sig))
/-- The adversary, all honest code but the steps of accounts, and the last test. -/
def caller : Over J C (Oracle E J) Oracle.Val Prop := do
  let r ← A.serve (host Z.X Z.N Z.many Z.code Z.key Z.υ Z.w Z.t) (first J e, {}, {})
  port ((· ∨ r.2.1.1.1.split) <$> hashing (forged Z.key r.2.1.1.1.home.held.desk.book r.1))
theorem whole_eq (X : Rules F C C') (N many : ℕ) (code : F.Dg → Bytes) (A : KeyShown → Player E J (Bytes × Sig)) : whole X N many code A =
    sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun v => sample (unif (F.Dg → Finset p.Party → F.Rounds)) >>= fun υ =>
    sample (wordStreams (J.R.words C)) >>= fun w => sample (tallyStreams (J.R.tallying C)) >>= fun t => sample (batchStreams E) >>= fun e =>
    sample (unif (Streams J.toJoint C)) >>= fun k =>
      (caller ⟨X, N, many, code, key, υ, w, t⟩ e (A v)).via (Groups.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2) := by
  refine congrArg (sample _ >>= ·) (funext fun key => congrArg (sample _ >>= ·) (funext fun v => congrArg (sample _ >>= ·) (funext fun υ => ?_)))
  refine congrArg (sample _ >>= ·) (funext fun w => congrArg (sample _ >>= ·) (funext fun t => congrArg (sample _ >>= ·) (funext fun e => ?_)))
  refine congrArg (sample _ >>= ·) (funext fun k => ?_)
  rw [caller, via_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  simp only [port, hashing, lift, via_map, via_via, via_call, Groups.real, routed]
theorem realRun_eq : realRun Z e A = (fun r => r.2.foul ∨ r.1) <$> (do
    let b ← sample (J.Y.Γ.start p.N); Prod.fst <$> ((caller Z e A).serve (feignedActs extra) .start).serve logged b) := by
  have e {α : Type} (x : Code E J α) (L : Acts C J) (b : Keys J.Y) :
      ((port x : Over J C _ _ α).serve (feignedActs extra) L).serve logged b = (fun a => ((a, L), b)) <$> x := by
    rw [port, lift_serve (f := call) (fun _ _ => rfl), via_self, serve_map, lift_serve (f := call) (fun _ _ => rfl), via_self, Functor.map_map]
  simp only [realRun, lowered, caller, serve_seq, _root_.map_bind, e, Functor.map_map]
end Unmask
open Unmask

theorem real : Real := fun p F Y C C' E J _ _ X code N many ε _ ok ν A => by
  rw [whole_eq, overAll, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun key _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun v _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun υ _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun t _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun e _ => ?_
  have h := joinedAccounts p.Party p.f (accounting J.toJoint C) (fine_of ok) _ _ (J.Y.Γ.beside p.N True (oracles E J ν))
    (fun r g e => lift (extra (.inl (.step r g e)))) _ (caller ⟨X, N, many, code, key, υ, w, t⟩ e (A v)) (fun a => ind a) fun _ => ind_le_one _
  rw [Env.law_sample_seq]
  refine h.trans (le_of_eq ?_)
  rw [add_zero, beside_mean, drawn, ← Env.law_random, ← oracles_eq, realRun_eq, Env.law_map, ← mean_ind_true, mean_map]
  refine congrArg _ (funext fun r => ?_)
  by_cases f : r.2.foul <;> simp [f]

end RobustTables.Whole.Knit.Hop
