import Common.Threshold.Refused.Proof.Spoilt
import Graupel.Adaptive.Refused.Proof
import Graupel.Adaptive.Refused.Witness.Spec
import Graupel.Adaptive.Whole.Witness.Claims
/-! # Proof that the stricter adaptive game is won after refused commands -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {D : Finset Party} {msg : Bytes} {α : Type}
theorem serve_lifted (p : Prog Oracle Oracle.Ans α) (w) :
    (Control.lifted F T N (Graupel.Control.asks F T N p)).serve (host (model F T N) (refusal F T N)) w =
      (·, w) <$> Control.lifted F T N (Graupel.Control.asks F T N p) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Move.Reply) (Move.oracle (S := scheme F T N) (.inl x))) (funext ih)
theorem behind_spoiler : behind F T N (spoiler F T N D msg) =
    fun y => Control.lifted F T N (Graupel.Control.breaker F T N y.1.pk msg) := by
  funext y
  obtain ⟨w, e⟩ := told_sieved (M := model F T N) (no := Output.refused) D.toList ⟨y.1.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))
    ⟨y.1, (∅ : Finset Party).toList.map .corrupt⟩
  rw [behind, run_eq, spoiler, serve_seq]
  erw [e]
  rw [pure_bind, Graupel.Control.breaker, serve_lifted, Functor.map_map]
  exact id_map _
theorem origin (pk : PK) : Leaves (fun f => f.origin = ⟨pk, committee T N⟩)
    (Control.lifted F T N (Graupel.Control.breaker F T N pk msg)) :=
  via_leaves _ _ (via_leaves _ _ (Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ =>
    Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => rfl))
theorem allowed (h new aux) (l) (w : Log (scheme F T N)) (i) (u : Only ∅ l (.reshare h new aux) w) :
    (model F T N).allows w i 0 (.inl (.reshare h new aux)) := by
  refine ⟨le_of_eq_of_le (List.sum_eq_zero fun n m => ?_) (Nat.zero_le _), le_of_eq_of_le (congrArg Set.ncard
    (Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, I, ⟨o, n, m⟩, _⟩ => ?_)) (by simp)⟩
  · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
    rcases List.mem_cons.1 m' with rfl | m
    · rfl
    · rcases u e m with ⟨j, -, rfl⟩ | ⟨j, -, _, _, rfl⟩ <;> rfl
  · rcases List.mem_cons.1 m with m | m
    · cases m
    · rcases u _ m with ⟨j, -, b⟩ | ⟨j, -, _, _, b⟩ <;> cases b
theorem never_forged {P f} {g : Config (scheme F T N)} (h : ¬ (model F T N).Protects g.log true f.origin) :
    Leaves (fun v => ¬ v) ((model F T N).forged 4 P f g) :=
  Leaves.bind (P := fun v => ¬ v) (Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ a => h a.2) fun _ a b => a b.1
theorem lost_play (most : T ≤ #D) (inside : ∀ j ∈ D, j.val < N) (pub : Table) (state shared) :
    Leaves (fun r => ¬ (model F T N).Protects r.2.log true r.1.origin)
      ((spoiler F T N D msg (pub, fun _ => none)).serve (model F T N).answer ⟨⟨pub, []⟩, state, shared⟩) := by
  have start := told_start (S := scheme F T N) ∅ (.reshare ⟨pub.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))) pub
  simp only [toList_empty, List.map_nil] at start
  rw [spoiler, serve_seq]
  refine Leaves.bind (told_all (allowed _ _ _) D.toList [] D.nodup_toList (fun _ _ => ⟨notMem_empty _, nofun⟩)
    ⟨⟨pub, []⟩, state, shared⟩ start.1 start.2) fun r b => ?_
  exact (Witness.Idle.lv_serve _ _ Told.stays _ r.2 (origin pub.pk) b).mono fun r ⟨o, s⟩ => o ▸ s.lost (fun _ _ t => t) id (D := D) most
    fun c m => ⟨mem_filter.2 ⟨mem_univ _, inside c m⟩, c, rfl, .inl (List.mem_append_left _ (mem_toList.2 m))⟩
theorem won : Won := fun E F T N D msg one most inside => by
  have base := Control.won E F T N ∅ msg one
  simp only [toList_empty, Control.falls, pure_bind, notMem_empty, false_implies, implies_true, if_true, id_map'] at base
  refine ⟨fun moment => ⟨Witness.Idle.pr_zero _ _ ?_, (transfer _ _).trans ?_⟩, Witness.Idle.pr_zero _ _ ?_,
    (release_transfer _).trans (behind_spoiler ▸ base.2.2.2)⟩
  · refine Leaves.bind (P := fun r => ¬ (model F T N).Protects r.2.log true r.1.origin) ?_ fun r h => never_forged h
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    simpa only [toList_empty, List.map_nil, notMem_empty, if_false] using lost_play most inside d.1 d.2.1 d.2.2
  · rw [behind_spoiler]
    cases moment
    exacts [base.2.1, base.2.2.1]
  · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    refine Leaves.bind (P := fun r => ¬ (model F T N).Protects r.2.1.log true r.1.origin) ?_ fun r h => never_forged h
    have := lost_play (msg := msg) most inside d.1 d.2.1 d.2.2
    rw [← forget (entries F T N) _ _ []] at this
    exact Witness.leaves_of_map (P := fun r : Forgery types × Config (scheme F T N) => ¬ (model F T N).Protects r.2.log true r.1.origin)
      (fun r : Forgery types × Config (scheme F T N) × List Release.Entry => (r.1, r.2.1)) _ this
end Graupel.Adaptive.Refused
