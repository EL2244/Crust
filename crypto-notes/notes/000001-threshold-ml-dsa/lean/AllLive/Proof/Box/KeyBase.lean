import AllLive.Proof.Box.Lazy
import AllLive.Proof.Box.Split
/-! # The simulator's runs as values of its first state -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
open scoped ENNReal
variable {α β : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem answer_lost (h : Bytes → P Out) (x : Call r) (s : Inner.State r) (hs : s.lost = true) :
    Leaves (fun y => y.2.lost = true) (Inner.answer C qs h x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => hs
  | start mu => exact hs
  | bind m i off =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c
    · exact hs
    · dsimp only; rw [if_neg (by simp [hs])]; exact hs
  | flag m i streams =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c
    · exact hs
    · dsimp only; split_ifs
      · exact leaves_map _ fun _ => hs
      · exact hs
  | respond m i want =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c
    · exact hs
    · dsimp only; split_ifs <;> exact hs
theorem ending_lost (h : Bytes → P Out) (o : Bytes × Sig) (s : Inner.State r) (hs : s.lost = true) :
    Leaves (· = false) (Inner.ending h o s) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by
    show decide _ = false; simp [hs]
theorem run_lost (h : Bytes → P Out) (p : Prog (Call r) Call.Reply (Bytes × Sig)) (s : Inner.State r) (hs : s.lost = true) :
    Leaves (· = false) (innerRun C qs h p s) := by
  induction p generalizing s with
  | ret a => exact ending_lost h a s hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih =>
    have e : innerRun C qs h (.ask x k) s = Inner.answer C qs h x s >>= fun y => innerRun C qs h (k y.1) y.2 :=
      Law.bind_assoc ..
    rw [e]; exact leaves_bind (answer_lost C qs h x s hs) fun y hy => ih y.1 y.2 hy
theorem lazy_false {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Bool} (hp : Leaves (· = false) p)
    (T : Tab V) : lazy ν p T true = 0 := by
  rw [lazy_eq_map, PMF.map_apply]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ (lazyT ν p T).support
  · rw [if_neg]; intro e; have := leaves_of_path (ν := ν) hp r hr; rw [← e] at this; exact Bool.noConfusion this
  · rw [(PMF.apply_eq_zero_iff _ _).2 hr]; simp

/-- The chance of a win from a first state. -/
def value (y : Inner.Shown r × Inner.State r) : ℝ≥0∞ :=
  lazy (fun _ => unif Out) (innerRun C qs call (B y.1) y.2) (fun _ => none) true
theorem value_lost (y : Inner.Shown r × Inner.State r) (hy : y.2.lost = true) : value C qs B y = 0 :=
  lazy_false _ (run_lost C qs call (B y.1) y.2 hy) _
theorem ofReal_lazyLoop (σ : PMF (Start r)) :
    ENNReal.ofReal ((lazyLoop C qs S σ).chance B) = avg σ fun k => value C qs B (k.shown C, k.inner C S) := by
  rw [lazyLoop_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), PMF.bind_apply]; rfl
/-- The start of `startOnce` with the game never lost at the start. -/
def startFree : PMF (Start r) := do
  let a ← unif (Rho × Mat); let x ← each r.N fun i => if i ∈ S then some <$> r.pieceLaw i else r.dealtLaw i 32
  pure ⟨a, fun i => (x i).getD 0, false⟩
theorem lazyLoop_free (guard : Bool) :
    (lazyLoop C qs S (startOnce S guard)).chance B ≤ (lazyLoop C qs S (startFree S)).chance B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), ofReal_lazyLoop, ofReal_lazyLoop]
  have e : startFree S = (startOnce S guard).map fun k => { k with lost := false } := by
    unfold startFree startOnce
    erw [PMF.map_bind]; refine congrArg _ (funext fun a => ?_)
    erw [PMF.map_bind]; refine congrArg _ (funext fun x => ?_)
    erw [PMF.pure_map]; rfl
  rw [e, avg_map]
  refine avg_le_avg fun k _ => ?_
  by_cases hk : k.lost = true
  · rw [value_lost C qs B _ hk]; exact zero_le
  · have : { k with lost := false } = k := by cases k; simp_all
    rw [Function.comp_apply, this]
end AllLive.Proof.Steps
