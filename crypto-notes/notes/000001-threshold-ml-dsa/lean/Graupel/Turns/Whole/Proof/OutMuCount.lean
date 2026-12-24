import Graupel.Proof.Top.OutMuCount
import Graupel.Turns.Whole.Proof.Hosting
/-! # Graupel with tokens: counts of calls of the hash of FIPS 204 in a party's step -/
noncomputable section
namespace Graupel.Turns.Whole.Mu
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} {α β : Type} {n : ℕ}

/-- Marks the calls of the hash of FIPS 204. -/
def isH : Call E ⊕ Extra → Bool | .inl x => Out.Mu.isH x | .inr _ => false
theorem calls_old {p : Graupel.Code E α} (h : Law.Calls Out.Mu.isH p n) : Law.Calls isH (old p) n :=
  (one_mul n) ▸ calls_via h fun _ => calls_call _ (one_mul _).ge
def NotH : Call E ⊕ Extra → Prop | .inl (.oracle (.H _)) => False | _ => True
theorem NotH.unmarked {x : Call E ⊕ Extra} (h : NotH x) : isH x = false := by
  rcases x with (z | _ | _) | _ <;> try rfl
  cases z <;> first | rfl | exact h.elim
/-- Code whose calls are not marked makes none. -/
theorem calls_none {p : Code E α} (h : Only NotH p) : Law.Calls isH p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1.unmarked], fun r => ih r (h.2 r)⟩
variable (Z : Sizes) (p : Secrets) (S : Finset Party)
theorem quiet_commitW (string rid a b) : Out.Mu.Quiet (commitW (E := E) p S string rid a b) := by
  unfold commitW
  repeat' (first | exact Out.Mu.quiet_pure _ | exact Out.Mu.quiet_call rfl | exact Out.Mu.quiet_coins .. | exact Out.Mu.quiet_pad .. |
    refine Out.Mu.quiet_bind ?_ fun _ => ?_)
theorem quiet_padResponse (g x) : Only NotH (padResponse (E := E) p S g x) := only_padResponse fun _ _ => trivial
theorem quiet_shareLock (rid view a k) : Only NotH (shareLock (E := E) p S rid view a k) := by
  unfold shareLock
  repeat first
    | exact trivial
    | refine Only.bind (by first
        | exact only_old (only_call trivial) | exact only_old (only_pad fun _ _ => trivial)
        | exact only_old (only_each fun _ => only_call trivial) | exact only_new trivial) fun _ => ?_
theorem quiet_shareResponse (s1 view a k) : Only NotH (shareResponse (E := E) Z p S s1 view a k) := by
  unfold shareResponse
  exact Only.ite ((only_new trivial).bind fun _ => (quiet_padResponse ..).map)
    ((only_old (only_call trivial)).bind fun _ => (only_old (only_call trivial)).bind fun _ => (quiet_padResponse ..).map)
theorem quiet_maskKeys (x) : Only NotH (maskKeys (E := E) p x) :=
  (only_among fun _ _ => only_call trivial).bind fun _ => (only_among fun _ _ => only_new trivial).map
open Out.Mu (quiet_bind quiet_sample quiet_call quiet_coins quiet_pure quiet_openAll quiet_each quiet_mapM quiet_ite
  quiet_forEach quiet_map quiet_shareValue calls_forEach calls_pick calls_digest) in
/-- A step makes at most 56 × 32 calls of the hash, in R2. -/
theorem calls_step (s : State E) (r : ℕ) (x : Input) : Law.Calls isH (step Z s r x) 1792 := by
  unfold step
  dsimp only
  split
  case h_1 =>
    refine calls_ite (calls_old (Law.calls_mono (n := 0) ?_ (Nat.zero_le _))) (calls_pure _)
    exact quiet_bind (quiet_sample _) fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_coins ..) fun _ =>
      quiet_bind (quiet_call rfl) fun _ => quiet_pure _
  case h_2 => exact calls_ite (calls_pure _) (calls_pure _)
  case h_3 =>
    refine calls_ite (calls_pure _) (calls_le (n := 0) (m := 0) (calls_old (quiet_openAll _ (fun _ _ => quiet_call rfl) _ _))
      (fun x => ?_) (Nat.zero_le _))
    rcases x with _ | pieces
    · exact calls_pure _
    · exact calls_old (quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_each fun _ => quiet_bind (quiet_call rfl) fun _ =>
        quiet_call rfl) fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_bind
        (quiet_mapM (f := fun b => hash (E := E) (.block b)) (fun _ => quiet_call rfl) _)
        fun _ => quiet_bind (quiet_call rfl) fun _ => quiet_ite (quiet_bind (quiet_forEach fun _ _ => quiet_commitW ..)
        fun _ => quiet_pure _) (quiet_pure _))
  case h_4 =>
    split
    · exact calls_ite (calls_none (only_old (only_call trivial)).map) (calls_pure _)
    · exact calls_pure _
  case h_5 =>
    exact calls_ite (calls_le (n := 2) (m := 0) (calls_old (calls_digest ..))
      (fun _ => calls_none (only_among fun _ _ => only_new trivial).map) (by norm_num)) (calls_pure _)
  case h_6 =>
    split
    · refine calls_ite (calls_le (n := 2) (m := 0) (calls_old (calls_digest ..)) (fun _ => calls_none ((only_new trivial).bind fun _ =>
        (quiet_maskKeys ..).bind fun _ => (only_among fun _ _ => only_call trivial).bind fun _ =>
        Only.bind (only_each fun a => ?_) fun _ => trivial)) (by norm_num)) (calls_pure _)
      exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
    · exact calls_pure _
  case h_7 =>
    refine calls_ite (calls_pure _) (calls_ite (calls_pure _) (calls_old ?_))
    refine calls_le (n := 56 * 32) (m := 0) (calls_forEach fun a v => calls_le (n := 0) (m := 32)
      (quiet_openAll _ (fun _ _ => quiet_call rfl) _ _) (fun y => ?_) le_rfl) (fun c => ?_) le_rfl
    · rcases y with _ | y
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_pick ..)
    · exact quiet_ite (quiet_pure _) (quiet_bind (quiet_call rfl) fun _ => quiet_map _ (quiet_forEach fun _ _ =>
        quiet_shareValue ..))
  case h_8 =>
    exact calls_ite (calls_pure _) (calls_ite (calls_pure _) (calls_none ((only_old (only_call trivial)).bind fun _ =>
      (only_each fun _ => only_elim fun _ => quiet_shareLock ..).bind fun _ => trivial)))
  case h_9 =>
    refine calls_ite (calls_pure _) ?_
    split
    · exact calls_pure _
    · exact calls_ite (calls_ite (calls_none (quiet_shareResponse ..).map) (calls_pure _)) (calls_pure _)
  case h_10 => exact calls_pure _
end Graupel.Turns.Whole.Mu
