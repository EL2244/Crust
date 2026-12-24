import Ml87.Glaze.Centred.Game.Proof.Sessions.Runs
import Ml87.Glaze.Centred.JointTest.Proof.FailsGame
-- A copy of `Glaze.Centred.Game.Proof.Sessions.PlainCore` at the constants of ML-DSA-87.
/-! # Sessions: the low layer on plain draws is the game on attempts -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)

/-- The calls of the middle layer as calls of the hash and of the game on attempts. -/
def lower : (x : Low U Z) → OnCore U Z x.Ans
  | .hash x => call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inl x)
  | .core _ _ n x => core n x
  | .list .. | .grow .. | .arm _ => pure ()
  | .seed _ => sample (Common.unif B32)
  | .deal .. => sample (Common.unif _)
  | .hide .. => sample (Common.unif Score)
/-- How the game answers the signer under the function `g`. -/
def answerAt (y : KeyOnly.Ask (Latent Γ × Pair)) (l : List Bytes) : PMF (y.Ans × List Bytes) :=
  fixed (V := fun _ => Out) g (answerAll ⟨N.a, 64, 0⟩ (keyOf d a).pub.pk y l)
/-- The game on attempts under the function `g`. -/
def coreAt : (x : Bytes ⊕ (Γ.test U Z).Call) → Core U Z → PMF (Two (fun _ => Out) (Γ.test U Z).Reply x × Core U Z) :=
  Proof.gameAt N d ((Γ.test U Z).seen d) (pure (keyOf d a)) (keyOf d a) g ⟨N.a, 64, 0⟩

theorem answerAt_ball (ct l) : answerAt g N d a (.ball ct) l = .pure (g (List.ofFn ct), l) := by
  simp only [answerAt, answerAll, fixed_map, fixed_call, PMF.pure_map]
theorem answerAt_attempt (msg p l) : answerAt g N d a (.attempt msg p) l = if l.length < N.a then
    p.map fun z => (some ((z.1.take 64).map fun w => (w, g (muOf g (keyOf d a).pub.pk msg ++ w1Encode w)), z.2), msg :: l)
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
theorem act_plain (x : (Γ.test U Z).Act) (z : (Γ.test U Z).Slot) (l : List Bytes) :
    lawWith (answerAt g N d a) ((Γ.test U Z).act d (keyOf d a) x z) l =
      (lawWith void (actBy U Z g d a sample (fun A i w => sample ((Γ.test U Z).draw d (keyOf d a) A i w)) (fun A => sample (Γ.row A.order.row).coin)
        (l.length < N.a) x z) ()).map fun r => (r.1, logged U Z x r.1.1 l) := by
  cases x with
  | start A => exact Eq.symm (PMF.pure_map _ _)
  | toss e =>
    rw [Test.act, actBy, lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
    exact congrArg _ (funext fun _ => Eq.symm (PMF.pure_map _ _))
  | draw i tw =>
    rw [Test.act, actBy, lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
    exact congrArg _ (funext fun _ => Eq.symm (PMF.pure_map _ _))
  | last i tw msg shift =>
    rw [Test.act, actBy, lawWith_call_seq, answerAt_attempt]
    split_ifs with lt
    · rw [PMF.map_comp, PMF.bind_map, lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      simp only [comp_def, lawWith_seq, answerAt_challenges, PMF.pure_bind, lawWith_pure, PMF.pure_map]
      refine congrArg (fun c : Fin 64 → Chal => PMF.pure ((some (image a.2 y.2), ({ z.opened a.2 i tw y with
        closed := some ((z.team.order.rules.pick (keyOf d a).pub (cellsAt z.team.order.rules.ten (image a.2 y.2) + shift) c).map c,
          z.Others i (z.images · ≠ none)) } :
          (Γ.test U Z).Slot)), msg :: l)) (funext fun j => ?_)
      rw [look_at]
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
theorem logged_refuse (x : (Γ.test U Z).Act) (l) : logged U Z x x.refuse l = l := by cases x <;> rfl
theorem core_plain (id n p) (x : (Γ.test U Z).Act) (c : Core U Z) :
    lawWith void (plain U Z g N d a (.core id n p x) c) () = (coreAt U Z g N d a (.inr (.inr (p, x))) c).map (·, ()) := by
  rw [coreAt, Proof.under_call, plain, coreBy, lawWith_map, PMF.map_comp]
  show _ = (lawWith (answerAt g N d a) ((Γ.test U Z).route (F := _root_.id) N (·.toSeen) (fun A => { team := A }) Test.Act.refuse
    ((Γ.test U Z).act d (keyOf d a)) p x c.1) c.2).map _
  rcases e : c.1.1 p with _ | z
  · by_cases hx : ∃ A, x = .start A
    · obtain ⟨A, rfl⟩ := hx
      rw [route_start e, route_start e, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; rfl
    · rw [route_none e fun A c => hx ⟨A, c⟩, route_none e fun A c => hx ⟨A, c⟩, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
      simp only [comp_def, logged_refuse]
  · rw [route_some e, route_some e]; split_ifs
    · rw [lawWith_map, lawWith_map, act_plain, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
      simp only [comp_def, logged_refuse]
/-- Each call of the low layer. -/
theorem low_plain (x : Low U Z) (c : Core U Z × Unit) : (Common.under void (plain U Z g N d a) x c).map (fun r => (r.1, r.2.1)) =
    lawWith (coreAt U Z g N d a) (lower U Z x) c.1 := by
  rw [Common.under, PMF.map_comp]
  cases x with
  | hash x => rw [lower, lawWith_call, coreAt, Proof.under_hash]; exact PMF.pure_map _ _
  | core id n p x => rw [core_plain, lower, core, lawWith_call, PMF.map_comp]; exact PMF.map_id _
  | list | grow | arm => exact PMF.pure_map _ _
  | seed | deal | hide => rw [plain, lower, lawWith_map, lawWith_sample, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
theorem law_plain {α : Type} (p : OnLow U Z α) (c : Core U Z × Unit) :
    (lawWith (Common.under void (plain U Z g N d a)) p c).map (fun r => (r.1, r.2.1)) = lawWith (coreAt U Z g N d a) (p.via (lower U Z)) c.1 := by
  rw [lawWith_via]
  exact lawWith_abs (·.1) (h' := fun x c => lawWith (coreAt U Z g N d a) (lower U Z x) c) (low_plain U Z g N d a) p c
end Glaze.Game.Sess
