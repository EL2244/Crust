import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Centred.Game.Proof.Seeded.Deal
import Ml87.Glaze.Joined.Statement.Played
-- A copy of `Glaze.Joined.Proof.Runs.Dealt` at the constants of ML-DSA-87.
/-! # The honest network signs beside the dealer that reads seeds -/
noncomputable section
namespace Glaze.Game.Joined.Seeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Prog JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {B : Begins 𝒮} {oneKey : Bool} {D : ℕ}
  (M : Model 𝒮) (E : Env O RO) (C : Finset (Party Γ.ρ)) (win : Goal 𝒮 α) (A : Adversary 𝒮 α)

/-- The game with the seeded dealer, for a goal that reads no seed. -/
theorem game_after {win' : Goal (B.seeded oneKey D) α} (h : ∀ a g, win' a g = onOracles (win a (sameState g))) (A : Adversary (B.seeded oneKey D) α) :
    E.law (aside Ora₄.law ((sameModel M).game C win' A)) True = mean (lawWith (ro Ora₄.law) (B.dealer oneKey D) fun _ => none) fun r =>
      Seeding.after M Ora₄.law E C win A (r.1.1, fun i => (r.1.2.1 i).1, r.1.2.2) (fun i => (r.1.2.1 i).2) r.2 := by
  simp only [Seeding.after, Env.law_true]
  rw [mean_comm]
  refine congrArg _ (funext fun s => ?_)
  simp only [aside, Model.game, Model.play, LawfulMonad.bind_assoc, serve_seq, _root_.map_bind, h, keeps_left, Functor.map_map]
  rw [mean_lawWith_seq, keeps_right]
  refine congrArg _ (funext fun r => ?_)
  have e : (⟨⟨r.1.1, C.toList.map .corrupt⟩, fun i => (r.1.2.1 i).1, r.1.2.2⟩ : Config 𝒮) =
      sameState (setup := B.dealer oneKey D) ⟨⟨r.1.1, C.toList.map .corrupt⟩, r.1.2.1, r.1.2.2⟩ := by
    simp only [sameState, sameLog, List.map_map]; rfl
  simp only [e, ← run_eq, _root_.bind_map_left, id_map']
/-- The chance of a win after a set-up. -/
def started (x : (types Γ).Pub × (Party Γ.ρ → 𝒮.State) × 𝒮.Shared) : ℝ≥0∞ := E.law (do
  let r ← (A (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)).serve M.answer ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩
  win r.1 r.2) True
/-- A network that reads no seed wins as it does beside the ideal dealer. -/
theorem after_seeding (static : M.corruptible = fun _ _ => False) (x s T) :
    Seeding.after M Ora₄.law E C win (seeding (B := B) (oneKey := oneKey) (d := D) A) x s T = started M E C win A x := by
  have run {f : (y : Move 𝒮) → Prog (Move (B.seeded oneKey D)) Move.Reply y.Reply}
      (h : ∀ y c, ((f y).serve (Game.passing Ora₄.law) T).serve M.answer c = (fun r => ((r.1, T), r.2)) <$> M.answer y c) (p : Prog (Move 𝒮) Move.Reply α) (c) :
      ((p.via f).serve (Game.passing Ora₄.law) T).serve M.answer c = (fun r => ((r.1, T), r.2)) <$> p.serve M.answer c := by
    induction p using Prog.induction_do generalizing c with
    | hp a => rfl
    | hs _ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, _root_.bind_map_left, _root_.map_bind, ih]
    | hc y k ih => simp only [via_bind, via_call, serve_seq, serve_call, h, _root_.bind_map_left, _root_.map_bind, ih]
  simp only [Seeding.after, started, seeding]
  rw [run, _root_.bind_map_left, show (fun i => (if i ∈ C then some (x.2.1 i, s i) else none).map (·.1)) = fun i => if i ∈ C then some (x.2.1 i) else none from
    funext fun i => by split <;> rfl]
  rintro (y | ⟨i, n, y⟩ | i | ⟨c, y⟩) c
  case corrupt => simp only [Model.answer, static, false_and, if_false]; rfl
  all_goals simp only [serve_call, Game.passing, serve_map]
/-- The chance after the deal `d`. -/
def dealtTo (B : Begins 𝒮) (d : Deal Γ.ρ) : ℝ≥0∞ := mean (Common.unif (Rest Γ.ρ)) fun r => mean (Common.unif Mat) fun a => mean B.first fun z =>
  started M E C win A ((((r.1, a), image a d.secret), d.estimate ∅), fun i => B.load (dealt ((r.1, a), image a d.secret) d r.2 i), z)
theorem ideal_dealt : E.law (M.game C win A) True = mean (given (deal Γ.ρ) Γ.Δ.pass) (dealtTo M E C win A B) := by
  have draw {β : Type} (l : PMF β) (f) : E.law (sample l >>= f) True = mean l fun b => E.law (f b) True := by
    rw [Env.law_sample_seq, PMF.bind_apply, mean]
  simp only [Model.game, Model.play, B.setup, Joined.dealing, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw]
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [dealtTo, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (funext fun rho => mean_comm ..)
/-- The first deal passes, and then it has the distribution of the ideal deal. -/
theorem first_le {win' : Goal (B.seeded oneKey (D + 1)) α} (h : ∀ a g, win' a g = onOracles (win a (sameState g))) (static : M.corruptible = fun _ _ => False) :
    (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} * E.law (M.game C win A) True ≤ E.law (aside Ora₄.law ((sameModel M).game C win' (seeding A))) True := by
  rw [ideal_dealt (B := B), mul_mean_given, game_after M E C win h]
  simp only [after_seeding M E C win A static]
  rw [Begins.dealer, mean_lawWith_seq, firstSome_succ, mean_lawWith_seq, mean_lawWith_map, mean_dealing]
  refine mean_mono _ fun d _ => ?_
  split_ifs with c
  swap; · exact zero_le
  simp only [Option.elim_some, mean_lawWith_pure, Option.getD_some]
  refine mean_mono _ fun r _ => le_mean _ fun a _ => le_of_eq ?_
  rw [mean_lawWith_seq, mean_new _ rfl]
  simp only [mean_lawWith_seq, mean_lawWith_pure, lawWith_sample, mean_map]
  rfl
omit M E C win A in
theorem _root_.Glaze.Game.Joined.signsDealt_of (h : SignsNamed) : SignsDealt := by
  intro Γ oneKey d Qa Qs C kept J last R pos row spec sound len fits blocks mem good P M
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have pass : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} ≠ 0 := fun z => by simpa [z] using sound.rate
  refine ENNReal.toReal_pos (fun z => ?_) (PMF.apply_ne_top _ _)
  have := first_le (B := begins Γ (early Γ)) (oneKey := oneKey) (D := d) (model₇ P Qa Qs) (.random (laws₇ P)) C (returns J.M fun ok _ => ok) (installing J kept last)
    (win' := returns J.M fun ok _ => ok) (fun a g => by cases a; exacts [rfl, (via_map ..).symm]) rfl
  exact mul_ne_zero pass (ENNReal.toReal_pos_iff.1 (h Γ Qa Qs C kept J last R row spec sound len fits blocks mem good)).1.ne' (le_zero_iff.1 (this.trans_eq z))

end Glaze.Game.Joined.Seeded
