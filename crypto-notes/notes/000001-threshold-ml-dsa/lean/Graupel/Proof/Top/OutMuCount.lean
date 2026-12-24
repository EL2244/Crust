import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Protocol
import Shared.Circuit.Base1Graupel
open Common.Hop
/-! # Graupel: counts of calls of the hash of FIPS 204 in a party's step -/
noncomputable section
namespace Graupel.Out.Mu
open Classical Finset Function Common

variable {E : Evaluator} {α β : Type}
/-- Marks the calls of the hash of FIPS 204. -/
def isH : Call E → Bool | .oracle (.H _) => true | _ => false
/-- The code makes no such call. -/
abbrev Quiet (p : Code E α) : Prop := Law.Calls isH p 0
theorem quiet_pure (a : α) : Quiet (pure a : Code E α) := calls_pure a
theorem quiet_sample (q : PMF α) : Quiet (sample q : Code E α) := calls_sample q
theorem quiet_bind {p : Code E α} {f : α → Code E β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  calls_add h h'
theorem quiet_map {p : Code E α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := Law.calls_map.2 h
theorem quiet_each {n : ℕ} {f : Fin n → Code E α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  simpa using calls_each (k := n) h
theorem quiet_ite {c : Prop} [Decidable c] {p p' : Code E α} (h : Quiet p) (h' : Quiet p') : Quiet (if c then p else p') :=
  calls_ite h h'
theorem quiet_call {x : Call E} (h : isH x = false) : Quiet (call x) := calls_call x (by simp [h])
theorem quiet_mapM {γ : Type} {f : γ → Code E α} (h : ∀ b, Quiet (f b)) : ∀ l : List γ, Quiet (l.mapM f)
  | [] => quiet_pure _
  | b :: l => by rw [List.mapM_cons]; exact quiet_bind (h b) fun _ => quiet_bind (quiet_mapM h l) fun _ => quiet_pure _
theorem calls_forEach {n m : ℕ} {L : Fin n → Option β} {f : Fin n → β → Code E α} (h : ∀ k v, Law.Calls isH (f k v) m) :
    Law.Calls isH (forEach L f) (n * m) :=
  calls_each fun k => by cases L k; exacts [Law.calls_mono (calls_pure (none : Option α)) (Nat.zero_le _), Law.calls_map.2 (h k _)]
theorem quiet_forEach {n : ℕ} {L : Fin n → Option β} {f : Fin n → β → Code E α} (h : ∀ k v, Quiet (f k v)) :
    Quiet (forEach L f) := by simpa using calls_forEach (m := 0) h
variable (p : Secrets) (S : Finset Party)
theorem quiet_pad (m x) : Quiet (pad (E := E) p S m x) :=
  quiet_map _ (quiet_each fun _ => quiet_ite (quiet_call rfl) (quiet_pure _))
theorem quiet_coins (string u x) : Quiet (coins (E := E) p string u x) := quiet_call rfl
theorem quiet_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Quiet (commit j o)) (L r) :
    Quiet (openAll S commit L r) := quiet_map _ (quiet_each fun _ => quiet_ite (quiet_map _ (h _ _)) (quiet_pure _))
theorem quiet_commitW (string rid a b) : Quiet (commitW (E := E) p S string rid a b) := by
  unfold commitW
  repeat' (first | exact quiet_pure _ | exact quiet_call rfl | exact quiet_coins .. | exact quiet_pad .. |
    refine quiet_forEach fun _ _ => ?_ | refine quiet_map _ ?_ | refine quiet_each fun _ => ?_ |
    refine quiet_bind ?_ fun _ => ?_)
theorem quiet_gated (view r) : Quiet (gated (E := E) p S view r) := by
  unfold gated
  repeat' (first | exact quiet_pure _ | exact quiet_call rfl | exact quiet_coins .. | exact quiet_pad .. |
    refine quiet_forEach fun _ _ => ?_ | refine quiet_map _ ?_ | refine quiet_each fun _ => ?_ |
    refine quiet_bind ?_ fun _ => ?_)
theorem quiet_shareValue (view a k) : Quiet (shareValue (E := E) p S view a k) := by
  unfold shareValue
  repeat' (first | exact quiet_pure _ | exact quiet_call rfl | exact quiet_coins .. | exact quiet_pad .. |
    refine quiet_forEach fun _ _ => ?_ | refine quiet_map _ ?_ | refine quiet_each fun _ => ?_ |
    refine quiet_bind ?_ fun _ => ?_)
theorem quiet_shareResponse (rid view a k) : Quiet (shareResponse (E := E) p S rid view a k) := by
  unfold shareResponse
  repeat' (first | exact quiet_pure _ | exact quiet_call rfl | exact quiet_coins .. | exact quiet_pad .. |
    refine quiet_forEach fun _ _ => ?_ | refine quiet_map _ ?_ | refine quiet_each fun _ => ?_ |
    refine quiet_bind ?_ fun _ => ?_)
theorem calls_pick (A μ w) : Law.Calls isH (pickChallenge (E := E) A μ w) 32 :=
  calls_add (n := 16 * 1) (m := 16 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
    calls_add (calls_each fun _ => Law.calls_map.2 (calls_one _)) fun _ => calls_pure _
theorem calls_digest (pk msg) : Law.Calls isH (digest (shake (E := E)) pk msg) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
/-- A step makes at most 56 × 32 calls of the hash, in W2. -/
theorem calls_step (s : State E) (r : ℕ) (x : Input) : Law.Calls isH (step s r x) 1792 := by
  unfold step
  split
  all_goals dsimp only
  case h_1 =>
    split_ifs
    all_goals try exact calls_pure _
    refine Law.calls_mono (n := 0) ?_ (Nat.zero_le _)
    exact quiet_bind (quiet_sample _) fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_coins ..) fun _ =>
      quiet_bind (quiet_call rfl) fun _ => quiet_pure _
  case h_2 => split_ifs <;> exact calls_pure _
  case h_3 =>
    split_ifs
    all_goals try exact calls_pure _
    refine Law.calls_mono (n := 0) ?_ (Nat.zero_le _)
    refine quiet_bind (quiet_openAll _ (fun _ _ => quiet_call rfl) _ _) fun x => ?_
    rcases x with _ | pieces
    · exact quiet_pure _
    · exact quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_each fun _ => quiet_bind (quiet_call rfl) fun _ =>
        quiet_call rfl) fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_mapM (f := fun b => hash (E := E) (.block b)) (fun _ => quiet_call rfl) _)
        fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_ite (quiet_bind (quiet_forEach fun _ _ => quiet_commitW ..)
        fun _ => quiet_pure _) (quiet_pure _)
  case h_4 =>
    split
    · split_ifs
      all_goals try exact calls_pure _
      exact Law.calls_mono (quiet_map _ (quiet_call rfl)) (Nat.zero_le _)
    · exact calls_pure _
  case h_5 =>
    split
    · split_ifs
      all_goals try exact calls_pure _
      exact calls_le (n := 2) (m := 0) (calls_digest ..) (fun _ => quiet_bind (quiet_call rfl) fun _ =>
        quiet_bind (quiet_gated ..) fun _ => quiet_pure _) (by norm_num)
    · exact calls_pure _
  case h_6 =>
    split_ifs
    all_goals try exact calls_pure _
    refine calls_le (n := 56 * 32) (m := 0) (calls_forEach fun a v => calls_le (n := 0) (m := 32)
      (quiet_openAll _ (fun _ _ => quiet_call rfl) _ _) (fun y => ?_) le_rfl) (fun c => ?_) le_rfl
    · rcases y with _ | y
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_pick ..)
    · exact quiet_ite (quiet_pure _) (quiet_bind (quiet_call rfl) fun _ => quiet_map _ (quiet_forEach fun _ _ =>
        quiet_shareValue ..))
  case h_7 =>
    split_ifs
    all_goals try exact calls_pure _
    exact Law.calls_mono (quiet_bind (quiet_call rfl) fun _ => quiet_map _ (quiet_forEach fun _ _ =>
      quiet_shareResponse ..)) (Nat.zero_le _)
  case h_8 => exact calls_pure _
end Graupel.Out.Mu
