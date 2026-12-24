import Ml87.Glaze.Groups.Proof.Session.Runs
import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.JointTest.Proof.FailsHidden
-- A copy of `Ml87.Glaze.Joined.Proof.Session.PlainCore` for keys on small groups.
/-! # Sessions: the low layer on plain draws is the game on blocks -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)

/-- The calls of the middle layer as calls of the hash and of the game on blocks. -/
def lower : (x : Low U Z) → OnCore U Z x.Ans
  | .hash x => call (R := Two (fun _ => Out) Test.Call.Reply) (.inl x)
  | .core _ _ x => core x
  | .list .. | .grow .. | .arm _ => pure ()
  | .seed _ => sample (Common.unif B32)
  | .deal .. => sample (Common.unif _)
  | .hide .. => sample (Common.unif Score)
/-- How the game answers the signer under the function `g`. -/
def answerAt (y : KeyOnly.Ask (Latent Γ × Pair)) (l : List Bytes) : PMF (y.Ans × List Bytes) :=
  fixed (V := fun _ => Out) g (answerAll ⟨N.a, 1024, 0⟩ (keyOf d a).pub.pk y l)
/-- The game on blocks under the function `g`. -/
def coreAt (x : Bytes ⊕ (Γ.test U Z).Call) (c : Core U Z) : PMF (Two (fun _ => Out) Test.Call.Reply x × Core U Z) :=
  fixed (V := fun _ => Out) g (hostAll ((Γ.test U Z).signer d ((Γ.test U Z).seen d) N (pure (keyOf d a))) ⟨N.a, 1024, 0⟩ (keyOf d a) x c)
theorem coreAt_hash (x c) : coreAt U Z g N d a (.inl x) c = .pure (g x, c) := by rw [coreAt, hostAll, fixed_map, fixed_call, PMF.pure_map]
theorem coreAt_call (x c) : coreAt U Z g N d a (.inr x) c = (lawWith (answerAt g N d a) ((Γ.test U Z).route (F := id) N (keyOf d a).pub (·.toShot) id
    (fun A _ => (·, fun _ => {}) <$> sample ((Γ.test U Z).toss A)) ((Γ.test U Z).act d (keyOf d a)) x c.1) c.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [coreAt, hostAll, fixed_map, fixed_lawWith]; rfl

theorem answerAt_ball (ct l) : answerAt g N d a (.ball ct) l = .pure (g (List.ofFn ct), l) := by
  simp only [answerAt, answerAll, fixed_map, fixed_call, PMF.pure_map]
theorem answerAt_attempt (msg p l) : answerAt g N d a (.attempt msg p) l = if l.length < N.a then
    p.map fun z => (some ((z.1.take 1024).map fun w => (w, g (muOf g (keyOf d a).pub.pk msg ++ w1Encode w)), z.2), msg :: l)
    else .pure (none, l) := by
  unfold answerAt; split_ifs with lt
  · simp only [answerAll, if_pos lt, fixed_bind, fixed_digest (fixed_call g), fixed_sample, fixed_looks, fixed_pure, PMF.pure_bind]
    rfl
  · simp only [answerAll, if_neg lt, fixed_pure]
theorem answerAt_challenges (y l) : lawWith (answerAt g N d a) (challenges (fun ct => call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball ct)) y) l =
    .pure (fun j => sampleInBall (g (List.ofFn (seedOf (y j)))), l) :=
  Proof.lawWith_each_hidden _ _ _ fun j => by rw [lawWith_map, lawWith_call, answerAt_ball, PMF.pure_map]

theorem look_at {α β : Type} {m : ℕ} (w : Fin m → α) (f : α → β) (b : β) (j : Fin m) :
    ((((List.ofFn w).take m).map fun x => (x, f x))[j.val]?.map (·.2)).getD b = f (w j) := by
  simp [List.take_of_length_le]

/-- One allowed call. -/
theorem act_plain (b n A) (x : (Γ.test U Z).Act) (z : (Γ.test U Z).Slot) (l : List Bytes) :
    lawWith (answerAt g N d a) ((Γ.test U Z).act d (keyOf d a) A x z) l =
      (lawWith void (actBy U Z g d a sample (fun A i w => sample ((Γ.test U Z).draw d (keyOf d a) A i w)) (fun A => sample A.order.line.coin)
        (l.length < N.a) A x z) ()).map fun r => (r.1, logged U Z (.act b n x) r.1.1 l) := by
  cases x with
  | draw i tw =>
    rw [Test.act, actBy, lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
    exact congrArg _ (funext fun _ => Eq.symm (PMF.pure_map _ _))
  | last i tw msg shift =>
    have e := answerAt_challenges g N d a
    obtain ⟨ch, h⟩ : ∃ ch, challenges (fun ct => call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := Latent Γ × Pair) ct)) = ch := ⟨_, rfl⟩
    rw [Test.act, actBy, lawWith_call_seq, answerAt_attempt]
    rw [h] at e ⊢
    split_ifs with lt
    · rw [PMF.map_comp, PMF.bind_map, lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      simp only [comp_def, lawWith_seq, e, PMF.pure_bind, lawWith_pure, PMF.pure_map, look_at]
      simp only [pickAt, Option.map_map, comp_def, ballOf, logged]
    · rw [PMF.pure_bind]; exact Eq.symm (PMF.pure_map _ _)
  | score i c =>
    rw [Test.act, actBy]
    cases z.drawn i with
    | none => exact Eq.symm (PMF.pure_map _ _)
    | some y =>
      dsimp only
      rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun n => ?_)
      split_ifs
      · rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
        refine congrArg _ (funext fun _ => ?_)
        rw [lawWith_pure, lawWith_pure, PMF.pure_map]; congr!
      · rw [lawWith_pure, lawWith_pure, PMF.pure_map]; congr!
  | release π => exact Eq.symm (PMF.pure_map _ _)
theorem logged_none (b n) (x : (Γ.test U Z).Act) (l) : logged U Z (.act b n x) none l = l := by cases x <;> rfl
theorem core_plain (id n) (x : (Γ.test U Z).Call) (c : Core U Z) :
    lawWith void (plain U Z g N d a (.core id n x) c) () = (coreAt U Z g N d a (.inr x) c).map (·, ()) := by
  rw [coreAt_call, plain, coreBy, lawWith_map, PMF.map_comp]
  rcases x with _ | ⟨b, A, e⟩ | ⟨b, m, x⟩
  · simp only [Test.route, lawWith_pure, PMF.pure_map]; rfl
  · rw [route_start, route_start]; split_ifs
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]; rfl
  rcases e : c.1.blocks b with _ | ⟨p, z⟩
  · rw [route_none e, route_none e, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    simp only [comp_def, _root_.id, logged_none]
  · rw [route_some e, route_some e]; split_ifs
    · rw [lawWith_map, lawWith_map, act_plain U Z g N d a b m, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
      simp only [comp_def, _root_.id, logged_none]
/-- Each call of the low layer. -/
theorem low_plain (x : Low U Z) (c : Core U Z × Unit) : (Common.under void (plain U Z g N d a) x c).map (fun r => (r.1, r.2.1)) =
    lawWith (coreAt U Z g N d a) (lower U Z x) c.1 := by
  rw [Common.under, PMF.map_comp]
  cases x with
  | hash x => rw [lower, lawWith_call, coreAt_hash]; exact PMF.pure_map _ _
  | core id n x => rw [core_plain, lower, core, lawWith_call, PMF.map_comp]; exact PMF.map_id _
  | list | grow | arm => exact PMF.pure_map _ _
  | seed | deal | hide => rw [plain, lower, lawWith_map, lawWith_sample, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
theorem law_plain {α : Type} (p : OnLow U Z α) (c : Core U Z × Unit) :
    (lawWith (Common.under void (plain U Z g N d a)) p c).map (fun r => (r.1, r.2.1)) = lawWith (coreAt U Z g N d a) (p.via (lower U Z)) c.1 := by
  rw [lawWith_via]
  exact lawWith_abs (·.1) (h' := fun x c => lawWith (coreAt U Z g N d a) (lower U Z x) c) (low_plain U Z g N d a) p c
end Glaze.Game.Joined.Sess
