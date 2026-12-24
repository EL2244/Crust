import Glaze.Game.Proof.RimeKeys.SinglePlan
import Glaze.Game.Proof.Generated.ShiftSessions
/-! # Sessions: the real run with its watch -/
noncomputable section
namespace Glaze.Game.Generated.Waiting.On
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Sess Generated.On
variable {Γ : Setting} {σ : Type} (δ : PMF (Deal Γ.ρ)) (U : PieceSet Γ.ρ)
variable (n : Numbers) (pass : Deal Γ.ρ → Prop) (A : Shifter (scheme Γ) (Forgery (types Γ))) (j : Party Γ.ρ)

def across' (go : Then Γ) : OnHashes Γ (Ending Γ) := do
  let x ← sample (drawing δ)
  phase (noting U x.2.2) none (fun w B t => (fun r => some ((r.1, r.2, (keyOf (shift x.2.1 w) x.1).pub), pass x.2.1)) <$>
    go (keyOf (shift x.2.1 w) x.1).pub (shift x.2.1 w) x.2.2 B t) (A (early U.1 x)) (watch₀ U x.2.2)
theorem mean_across' (go : Then Γ) (h : (x : Bytes ⊕ Ora Γ) → σ → PMF (Hashes Γ x × σ)) (φ : Ending Γ × σ → ℝ≥0∞)
    (h0 : ∀ t, φ (none, t) = 0) (t : σ) : mean (lawWith h (across' δ U pass A go) t) φ = mean (drawing δ) fun x =>
      prize (Common.under h (noting U x.2.2)) (fun w B u => mean (lawWith h (go (keyOf (shift x.2.1 w) x.1).pub (shift x.2.1 w) x.2.2 B u.1) u.2)
        fun r => φ (some ((r.1.1, r.1.2, (keyOf (shift x.2.1 w) x.1).pub), pass x.2.1), r.2)) (A (early U.1 x)) (watch₀ U x.2.2, t) := by
  rw [across', mean_lawWith_sample_seq]
  refine mean_congr _ fun x _ => (mean_phase h φ h0 ..).trans ?_
  simp only [mean_lawWith_map]
def cleanLate' : ℝ := (world Γ).Pr (across' δ U pass A (watchedFrom U n) >>= judged Sess.verdict : OnHashes Γ Prop)
def stoppedLate' (c : Cause Γ) : ℝ := (world Γ).Pr (Met (·.2.1.stop = some c) <$> across' δ U pass A (watchedFrom U n) : OnHashes Γ Prop)

theorem game_below' : (lateOn δ (model Γ n.Qa n.Qs) U.1 begun₁ plainWin pass A).Below (across' δ U pass A (watchedFrom U n) >>= judged signed) := by
  intro σ h s
  rw [mean_lawWith_seq, mean_across' δ U pass A _ h _ fun t => (mean_lawWith_pure _ _ False t).trans ind_false, lateOn, mean_lawWith_sample_seq]
  refine le_of_eq (mean_congr _ fun x _ => ?_)
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine mean_host _ (fun u : Watch Γ × σ => (none, u.2)) _ (fun _ u => (mean_lawWith_pure _ _ False u.2).trans ind_false) (fun z u => ?_)
    (fun u => ⟨fun _ _ _ => PMF.pure_map .., fun _ => PMF.pure_map .., fun _ _ => PMF.pure_map ..⟩) (fun w k u => ?_) _ (watch₀ U x.2.2, s)
  · refine Eq.trans ?_ ((congrArg (PMF.map fun r : _ × σ => (r.1, none, r.2)) (under_snd U h x.2.2 z u)).symm.trans (PMF.map_comp ..))
    simp only [Common.under, shifting, idle, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  have e := same_outer U n.Qa n.Qs (keyOf (shift x.2.1 w) x.1).pub (rest k) (shift x.2.1 w) x.2.2 σ h u.2
  rw [show real₀ _ (shift x.2.1 w) x.2.2 = (real₀ (keyOf (shift x.2.1 w) x.1).pub (shift x.2.1 w) x.2.2, u.1).1 from rfl,
    ← serve_watched U] at e
  refine (mean_map ..).trans ((mean_pure ..).trans ?_)
  refine (congrArg (mean · _) (law_after _ (Common.under h (model Γ n.Qa n.Qs).answer) (fun u => (some u.1, u.2))
    (fun y c => ?_) (fun _ _ => PMF.pure_map ..) _ (_, u.2))).trans ((mean_map ..).trans ?_)
  · simp only [Common.under, shifting, lawWith_map, PMF.map_comp]; rfl
  refine (mean_lawWith_serve h (model Γ n.Qa n.Qs).answer (rest k (given₀ U _ (shift x.2.1 w) x.2.2)) _ u.2 fun r =>
    mean (lawWith h (plainWin r.1.1 r.1.2 >>= fun ok => pure (ok ∧ pass x.2.1)) r.2) fun r => ind r.1).symm.trans ?_
  refine (congrArg (mean · _) e.symm).trans ?_
  simp only [watchedFrom, mean_lawWith_map]; rfl
theorem runs_across' : Runs (fun _ => True) (fun o => ∀ r ∈ o, r.1.1.2.1.pub.1 = r.1.2.2 ∧ ∀ l, r.1.2.1.stop = some (.fail l) → l ∉ U.1)
    (across' δ U pass A (watchedFrom U n)) := by
  refine Runs.sample_bind fun x => runs_phase (J := Idle) nofun (runs_noting U x.2.2) (fun w B t ht => Runs.map (Runs.map ?_)) _ (idle_start U _)
  refine (Runs.serve (J := fun s : Sess.Real Γ × Watch Γ => ∀ l, s.2.stop = some (.fail l) → l ∉ U.1) (fun y s hy hs => ?_)
    (runs_outer U n.Qa n.Qs _ B _ _) fun l h => ?_).mono (fun _ => id) fun r h => ?_
  · refine Runs.map ((Runs.all _).mono (fun _ => id) fun r _ l h => ?_)
    rcases note_fail U _ _ _ _ _ h with h | ⟨x, rfl⟩
    exacts [hs l h, hy]
  · rcases ht.2.2 _ h with e | e <;> cases e
  · rintro _ ⟨⟩; exact ⟨h.1.1, h.2⟩
theorem split_late' : onPlain δ pass U.1 n A ≤ cleanLate' δ U n pass A + stoppedLate' δ U n pass A .coll + stoppedLate' δ U n pass A .long +
    stoppedLate' δ U n pass A .hit + ∑ l ∈ U.1ᶜ, stoppedLate' δ U n pass A (.fail l) := by
  have e : ∑ c ∈ insert .coll (insert .long (insert .hit (U.1ᶜ.map ⟨Cause.fail, fun _ _ h => Cause.fail.inj h⟩))), stoppedLate' δ U n pass A c =
      stoppedLate' δ U n pass A .coll + stoppedLate' δ U n pass A .long + stoppedLate' δ U n pass A .hit + ∑ l ∈ U.1ᶜ, stoppedLate' δ U n pass A (.fail l) := by
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_map, add_assoc, add_assoc]; rfl
  have below : onPlain δ pass U.1 n A ≤ _ := (game_below' δ U n pass A).pr (world Γ).env
  refine below.trans (le_trans ?_ (le_of_eq ((congrArg (cleanLate' δ U n pass A + ·) e).trans (by ring))))
  refine pr_split (Q := Bytes ⊕ Ora Γ) (R := Hashes Γ) (f := judged signed) (f' := judged Sess.verdict) (world Γ).env (runs_across' δ U n pass A) _
    (fun c => Met (·.2.1.stop = some c)) fun o h b => ?_
  rcases o with _ | r
  · exact Prog.Below.refl (pure False)
  obtain ⟨h1, h2⟩ := h r rfl
  intro σ h s
  simp only [judged, Option.elim_some, signed, Sess.verdict, h1, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure]
  refine mean_mono _ fun _ _ => ind_mono fun w => ⟨⟨w.1.1, w.1.2, ?_⟩, w.2⟩
  rcases e : r.1.2.1.stop with _ | c
  · rfl
  · refine absurd ⟨r, rfl, e, w.2⟩ (b c ?_)
    rcases c with _ | _ | _ | l
    any_goals simp
    exact ⟨l, h2 l e, rfl⟩

/-- The chance of an event of the real run, under the function `g`. -/
def leftLate' (g : Bytes → Out) (E : Public → Result Γ × LeftSt Γ → Prop) : ℝ≥0∞ := mean (drawing δ) fun x =>
  prize (Common.under (tabled g) (noting U x.2.2)) (fun w B u => mean (leftFrom U n j g B (shift x.2.1 w) x.1 x.2.2 u)
    fun r => ind (E (keyOf (shift x.2.1 w) x.1).pub r ∧ pass x.2.1)) (A (early U.1 x)) (watch₀ U x.2.2, fun _ => none)
theorem fixed_across' (G : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) :
    fixed G (across' δ U pass A (watchedFrom U n)) = fixed G (across' δ U pass A (readingFrom U n j)) := by
  simp only [across', fixed_bind]
  refine congrArg _ (funext fun x => fixed_phase G (fun w B t => ?_) ..)
  simp only [watchedFrom, readingFrom, fixed_map]
  rw [← fixed_reading U _ j G _ (_, ∅), PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
variable {p : P Prop} {e : ℝ} (he : 0 ≤ e)
include he
theorem clean_le' (h : ∀ g, leftLate' δ U n pass A j g (LeftWin g) ≤ fixed (V := fun _ => Out) g p True + .ofReal e) :
    cleanLate' δ U n pass A ≤ Pr p + e := by
  refine pr_le (p' := across' δ U pass A (readingFrom U n j) >>= judged Sess.verdict)
    (fun G => by rw [fixed_bind, fixed_bind, fixed_across' δ U n pass A j]) he fun g => le_trans (le_of_eq ?_) (h g)
  rw [mean_lawWith_seq, mean_across' δ U pass A _ _ _ fun t => (mean_lawWith_pure _ _ False t).trans ind_false]
  refine mean_congr _ fun x _ => congrArg (prize _ · _ _) (funext₃ fun w B u => ?_)
  simp only [readingFrom, mean_lawWith_map, mean_lawWith_serve, judged, Option.elim_some, Sess.verdict, mean_lawWith_seq, tabled_accepts,
    mean_pure, mean_lawWith_pure]
  rfl
theorem stopped_le' (c) (h : ∀ g, leftLate' δ U n pass A j g (fun _ r => r.2.1.1.2.stop = some c) ≤
    fixed (V := fun _ => Out) g p True + .ofReal e) : stoppedLate' δ U n pass A c ≤ Pr p + e := by
  refine pr_le (p' := Met (·.2.1.stop = some c) <$> across' δ U pass A (readingFrom U n j))
    (fun G => by rw [fixed_map, fixed_map, fixed_across' δ U n pass A j]) he fun g => le_trans (le_of_eq ?_) (h g)
  rw [mean_lawWith_map, mean_across' δ U pass A _ _ _ fun t => ind_neg (by simp [Met])]
  refine mean_congr _ fun x _ => congrArg (prize _ · _ _) (funext₃ fun w B u => ?_)
  simp only [readingFrom, mean_lawWith_map, mean_lawWith_serve, Met, Option.mem_def, Option.some.injEq, exists_eq_left']
  rfl
/-- A bound under the random oracles, for each draw. -/
theorem stopped_rare' (c) (h : ∀ x : Drawn Γ.ρ, prize (Common.under (ro (Sess.laws Γ)) (noting U x.2.2)) (fun w B u =>
    mean (lawWith (watchHost U (keyOf (shift x.2.1 w) x.1).pub) (Sess.outer U n.Qa n.Qs (keyOf (shift x.2.1 w) x.1).pub B (shift x.2.1 w) x.2.2)
      ((real₀ (keyOf (shift x.2.1 w) x.1).pub (shift x.2.1 w) x.2.2, u.1), u.2)) fun r => ind (r.2.1.2.stop = some c ∧ pass x.2.1))
      (A (early U.1 x)) (watch₀ U x.2.2, fun _ => none) ≤ .ofReal e) : stoppedLate' δ U n pass A c ≤ e := by
  have env : (world Γ).env = Env.random (Sess.laws Γ) := congrArg Env.random (funext fun x => by cases x <;> rfl)
  have eq (p : OnHashes Γ Prop) : (world Γ).Pr p = (Env.random (Sess.laws Γ)).Pr p := congrArg (fun E : Env _ (Hashes Γ) => E.Pr p) env
  refine (eq _).trans_le (Env.pr_le_ofReal _ he ?_)
  refine (Env.law_true ..).trans_le ((mean_pure ..).trans_le ?_)
  refine (mean_lawWith_map (ro (Sess.laws Γ)) (fun r : Prop × Tab (Hashes Γ) => ind r.1) _ _ fun _ => none).trans_le ?_
  rw [mean_across' δ U pass A _ _ _ fun t => ind_neg (by simp [Met])]
  refine mean_le _ fun x _ => le_trans (le_of_eq (congrArg (prize _ · _ _) (funext₃ fun w B u => ?_))) (h x)
  simp only [watchedFrom, mean_lawWith_map, mean_lawWith_serve, Met, Option.mem_def, Option.some.injEq, exists_eq_left']
  rfl

end Glaze.Game.Generated.Waiting.On
