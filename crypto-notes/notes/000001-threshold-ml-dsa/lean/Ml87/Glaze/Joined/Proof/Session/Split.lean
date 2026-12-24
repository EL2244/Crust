import Ml87.Glaze.Joined.Proof.Session.StepsOuter
-- A copy of `Glaze.Joined.Proof.Session.Split` at the constants of ML-DSA-87.
/-! # Sessions: a win comes with no stop, or after one of the causes -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

/-- The union bound over events of the first part of a run. -/
theorem pr_split {Q α ι : Type} {R : Q → Type} (E : Env Q R) {W : Prog Q R α} {ok : Q → Prop} {P : α → Prop} (hW : Runs ok P W)
    {f f' : α → Prog Q R Prop} (s : Finset ι) (bad : ι → α → Prop) (h : ∀ a, P a → (∀ i ∈ s, ¬ bad i a) → (f a).Below (f' a)) :
    E.Pr (W >>= f) ≤ E.Pr (W >>= f') + ∑ i ∈ s, E.Pr (bad i <$> W) := by
  unfold Env.Pr
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) ?_
  simp only [Env.law_true, mean_lawWith_seq, mean_lawWith_map, ← mean_sum, ← mean_add]
  refine mean_mono _ fun t _ => mean_mono _ fun r hr => ?_
  by_cases b : ∃ i ∈ s, bad i r.1
  · exact (mean_ind_le_one _ _).trans ((ind_pos b).ge.trans ((ind_exists_mem_le s _).trans le_add_self))
  · exact (h r.1 (hW.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial r hr).1 (fun i hi c => b ⟨i, hi, c⟩) _ _ _).trans
      le_self_add

variable {Γ : Setting} (n : Numbers) (U : PieceSet Γ.ρ) (B : Adversary (scheme Γ) (Forgery (types Γ)))
/-- Only the party that acts can fail. -/
theorem note_fail (w : Watch Γ) (s s' : Real Γ) (y : Inner Γ) (v : y.Ans) {l} (h : (w.note U s s' y v).stop = some (.fail l)) :
    w.stop = some (.fail l) ∨ ∃ x, y = .act l x := by
  have asked (z : Ora Γ) (v : z.Ans) (h : (w.asked U s z v).stop = some (.fail l)) : w.stop = some (.fail l) := by
    simp only [Watch.asked, Watch.halt, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact h
    · split_ifs at h <;> cases h
  rcases y with _ | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact .inl h
  · exact .inl (asked z v h)
  · cases x with
    | toss =>
      simp only [Watch.note, Watch.halt, Option.or_eq_some_iff] at h
      rcases h with h | ⟨-, h⟩
      · exact .inl h
      · split_ifs at h <;> cases h
    | _ => exact .inl h
  · cases x with
    | ora z => exact .inl (asked z v h)
    | commit | prove =>
      simp only [Watch.note, Watch.halt, Option.or_eq_some_iff] at h
      rcases h with h | ⟨-, h⟩
      · exact .inl h
      · split_ifs at h <;> cases h; all_goals exact .inr ⟨_, rfl⟩
    | _ => exact .inl h
/-- At the end of the real run the log names the key, and a party that failed is hidden. -/
theorem runs_watchedRun : Runs (fun _ => True) (fun r => r.1.2.1.pub.1 = r.2.2 ∧ ∀ l, r.2.1.stop = some (.fail l) → l ∉ U.1)
    (watchedRun n U B) := by
  intro a d K
  refine (Runs.serve (J := fun s : Real Γ × Watch Γ => ∀ l, s.2.stop = some (.fail l) → l ∉ U.1) (fun y s hy hs => ?_)
    (runs_outer U n.Qa n.Qs _ B d K) fun l h => ?_).bind fun r h => ⟨h.1.1, h.2⟩
  · refine Runs.map ((Runs.all _).mono (fun _ => id) fun r _ l h => ?_)
    rcases note_fail U _ _ _ _ _ h with h | ⟨x, rfl⟩
    exacts [hs l h, hy]
  · simp only [watch₀] at h; split_ifs at h <;> cases h
/-- The game is the watched run, followed by the verifier. -/
theorem same_game : ((model Γ n.Qa n.Qs).game U.1 plainWin B).Same (do
    let r ← watchedRun n U B
    pure ((← accepts (world Γ).hash 75 r.1.2.1.pub.1.pk r.1.1.msg r.1.1.sig) ∧ Unsigned r.1.2.1.pub.1 r.1)) := by
  simp only [Model.game, Model.play, watchedRun, dealing, map_bind, map_pure, bind_assoc, pure_bind]
  refine .right _ fun a => .right _ fun d => .right _ fun K => ?_
  refine ((same_outer U n.Qa n.Qs (keyOf d a).pub B d K).symm.left _).trans (.of_eq ?_)
  rw [show real₀ (keyOf d a).pub d K = (real₀ (keyOf d a).pub d K, watch₀ U K).1 from rfl, ← serve_watched U]
  simp only [bind_map_left]; rfl

theorem split : Split := by
  intro Γ n U B _
  have e : ∑ c ∈ insert .coll (insert .off (insert .hit (U.1ᶜ.map ⟨Cause.fail, fun _ _ h => Cause.fail.inj h⟩))), stopped n U B c =
      stopped n U B .coll + stopped n U B .off + stopped n U B .hit + ∑ l ∈ U.1ᶜ, stopped n U B (.fail l) := by
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_map, add_assoc, add_assoc]; rfl
  refine (le_of_eq ((same_game n U B).pr _)).trans (le_trans ?_ (le_of_eq ((congrArg (cleanWin n U B + ·) e).trans (by ring))))
  refine pr_split _ (runs_watchedRun n U B) _ (fun c r => r.2.1.stop = some c) fun r h b => ?_
  rw [h.1]
  refine .right _ fun ok => .pure fun w => ⟨w.1, w.2, ?_⟩
  rcases e : r.2.1.stop with _ | c
  · rfl
  · refine absurd e (b c ?_)
    rcases c with _ | _ | _ | l
    any_goals simp
    exact ⟨l, h.2 l e, rfl⟩

end Glaze.Game.Joined.Sess
