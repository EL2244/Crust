import Refine.MoulinMajorityFull.Proof.JoinPointsLocalServe
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β γ : Type} (X : Tables)

theorem sendHead_last_safe (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H : Here G) :
    SafeR (fun v _ => ∃ m, v = Last.last m) (Here.sendHead b echo lists spread step) H := by
  unfold Here.sendHead
  refine safeR_bind (safeR_get (P := fun a H' => a = H ∧ H' = H) ⟨rfl, rfl⟩) fun a H' hh => ?_
  obtain ⟨rfl, rfl⟩ := hh
  refine safeR_bind (safeR_lift (P := fun _ H'' => True) (message_safe _ b) fun _ _ => trivial) fun m H'' _ => ?_
  refine safeR_bind (safeR_set (P := fun _ _ => True) trivial) fun _ _ _ => ?_
  split_ifs
  all_goals first | exact safeR_pure ⟨m, rfl⟩ | exact safeR_trade _ _

theorem party_send_last_safe (K : Kem) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H : Here G) :
    SafeR (fun v _ => ∃ m, v = Last.last m) ((partyRole K).oneRound b echo lists spread step) H := by
  unfold Role.oneRound
  refine safeR_bind (sendHead_last_safe b echo lists spread step H) fun v H' hv => ?_
  obtain ⟨m, rfl⟩ := hv
  exact safeR_pure ⟨m, rfl⟩

theorem trade_past_nil (l : Line) (hl : l.past = []) (m : Option Bytes) : (l.trade m).2.past = [] := by
  unfold Line.trade
  rw [hl]
  split_ifs
  · exact hl
  · rfl
theorem leave_past_nil (l : Line) (hl : l.past = []) (m : Option Bytes) : (l.leave m).past = [] := by
  unfold Line.leave
  split_ifs <;> exact hl

theorem exec_past_nil (p : Prog Query Query.Ans α) : ∀ l : Line, l.past = [] → (exec X p l).2.past = [] := by
  induction p with
  | ret a => intro l hl; exact hl
  | draw p k ih => intro l hl; exact ih _ l hl
  | ask q k ih =>
    intro l hl
    cases q with
    | fn f => exact ih _ l hl
    | ora o => exact ih _ l hl
    | spent => exact hl
    | leave m => exact ih _ _ (leave_past_nil l hl m)
    | trade m =>
      have ht := trade_past_nil l hl m
      simp only [exec]
      rcases h : l.trade m with ⟨_ | r, l'⟩ <;> rw [h] at ht
      · exact ht
      · exact ih _ l' ht
    | fresh pu =>
      obtain ⟨past, host, made, out, left, stopped⟩ := l
      simp only at hl
      subst hl
      cases stopped <;> cases host <;> simp only [exec, Line.fresh, Line.onHost, Bool.false_eq_true, if_false, if_true] <;>
        (try split) <;> first | rfl | exact ih _ _ rfl
    | lacks a =>
      obtain ⟨past, host, made, out, left, stopped⟩ := l
      simp only at hl
      subst hl
      cases stopped <;> cases host <;> simp only [exec, Line.lacks, Line.onHost, Bool.false_eq_true, if_false, if_true] <;>
        (try split) <;> first | rfl | exact ih _ _ rfl
    | create a x =>
      obtain ⟨past, host, made, out, left, stopped⟩ := l
      simp only at hl
      subst hl
      cases stopped <;> cases host <;> simp only [exec, Line.create, Line.onHost, Bool.false_eq_true, if_false, if_true] <;>
        (try split) <;> first | rfl | exact ih _ _ rfl
    | filled e =>
      obtain ⟨past, host, made, out, left, stopped⟩ := l
      simp only at hl
      subst hl
      cases stopped <;> cases host <;> simp only [exec, Line.filled, Line.onHost, Bool.false_eq_true, if_false, if_true] <;>
        (try split) <;> first | rfl | exact ih _ _ rfl
    | dec c =>
      obtain ⟨past, host, made, out, left, stopped⟩ := l
      simp only at hl
      subst hl
      cases stopped <;> cases host <;> simp only [exec, Line.dec, Line.onHost, Bool.false_eq_true, if_false, if_true] <;>
        (try split) <;> first | rfl | exact ih _ _ rfl

def latePts (d : Duty G) (keep : OutputShares) : PostCommit G β → Here G → Line → List Point
  | .ask x k, H, l => servePts X d keep x H l ++ (match exec X (Run.prog (serve d keep x) H) l with
      | (.ok (.ok (y, H')), l') => latePts d keep (k y) H' l'
      | _ => [])
  | _, _, _ => []
theorem pointsIn_late (K : Kem) (d : Duty G) (keep : OutputShares) (f : PostCommit G β) :
    ∀ (H : Here G) (l : Line), l.past = [] →
      PointsIn X (Run.prog (late K keep (serve d keep) f) H) l (latePts X d keep f H l) := by
  induction f with
  | done b => intro H l _; exact pointsIn_of_allQ X (allR_pure _ _) l
  | fail => intro H l _; exact pointsIn_of_allQ X (allR_lift _ _ (allQ_halt _)) l
  | ask x k ih =>
    intro H l hl
    show PointsIn X (Run.prog (serve d keep x >>= fun y => late K keep (serve d keep) (k y)) H) l _
    refine pointsIn_run_bind X (pointsIn_mono X (fun z hz => ?_) (pointsIn_serve X d keep x H l)) fun y H' l' he => ?_
    · simp only [latePts, List.mem_append]; exact Or.inl hz
    · have hl' : l'.past = [] := by have := exec_past_nil X (Run.prog (serve d keep x) H) l hl; rw [he] at this; exact this
      refine pointsIn_mono X (fun z hz => ?_) (ih y H' l' hl')
      simp only [latePts, he, List.mem_append]; exact Or.inr hz
  | send s k ih =>
    intro H l hl
    refine SafeR.pointsIn X (P := fun v _ => ∃ m, v = Last.last m) ?_ l hl _
    simp only [late, lateP]
    refine safeR_bind (party_send_last_safe K _ _ _ _ _ H) fun v H' hv => ?_
    obtain ⟨m, rfl⟩ := hv
    exact safeR_pure ⟨m, rfl⟩
theorem pointsIn_early (K : Kem) (f : PreCommit G β) (H : Here G) (l : Line) (hl : l.past = []) (pts : List Point) :
    PointsIn X (Run.prog (early K f) H) l pts := by
  refine SafeR.pointsIn X (P := fun _ _ => True) ?_ l hl pts
  cases f with
  | done b => exact safeR_pure trivial
  | fail => exact safeR_lift (safeP_halt (P := fun _ => True) _) fun _ _ => trivial
  | send s k =>
    simp only [early, earlyP]
    refine safeR_bind (safeR_get (P := fun a H' => a = H ∧ H' = H) ⟨rfl, rfl⟩) fun a H' hh => ?_
    obtain ⟨rfl, rfl⟩ := hh
    refine safeR_bind (party_send_last_safe K _ _ _ _ _ _) fun v H' hv => ?_
    obtain ⟨m, rfl⟩ := hv
    exact safeR_pure trivial
  | ask x k => exact x.elim
end Refine.MoulinMajorityFull
