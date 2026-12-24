import Graupel.Heeded.Proof.Stricter
import Graupel.Turns.Request.Witness.Claims
import Graupel.Turns.Request.Main
import Graupel.Turns.Request.Refused.Statement
/-! # Graupel on request with refused commands: the condition and the bounds -/
noncomputable section
namespace Graupel.OnRequest.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {qH M q d h : ℕ}

theorem never : (scheme F T N).NeverReshares (Sent.same .refused) := fun _ _ _ _ _ _ _ => rfl
theorem read_refused {y : Sent} : read y = .refused ↔ y = .same .refused := by cases y <;> simp [read]
theorem log_heeded (w : Log (scheme F T N)) :
    (rule F T N).log (w.heeded (Sent.same .refused)) = ((rule F T N).log w).heeded Output.refused := by
  obtain ⟨pub, l⟩ := w
  induction l with
  | nil => rfl
  | cons e l ih =>
    have one : (⟨pub, e :: l⟩ : Log (scheme F T N)) = Log.add ⟨pub, l⟩ e := rfl
    rw [one, heeded_add]
    rcases e with ⟨i, run, c | x | a, y, n⟩ | i
    · have two (v : Log (scheme F T N)) : (rule F T N).log (v.add (.step i run (.inl c) y n)) =
          ((rule F T N).log v).add (.step i run (.inl c) (read y) n) := rfl
      refine Eq.trans ?_ ((congrArg (Log.heeded · _) (two _)).trans (heeded_add _)).symm
      have same : Event.Refused (S := scheme F T N) (Sent.same .refused) (.step i run (.inl c) y n) ↔
          Event.Refused (S := Graupel.scheme F T N) Output.refused (.step i run (.inl c) (read y) n) := by
        cases c
        case reshare => exact and_congr_left' read_refused.symm
        all_goals exact Iff.rfl
      by_cases r : Event.Refused (S := scheme F T N) (Sent.same .refused) (.step i run (.inl c) y n)
      · rw [if_pos r, if_pos (same.1 r)]; exact ih
      · rw [if_neg r, if_neg (mt same.2 r), two, ih]
    · have two (v : Log (scheme F T N)) : (rule F T N).log (v.add (.step i run (.inr (.inl x)) y n)) =
          ((rule F T N).log v).add (.step i run (.inr x) (read y) n) := rfl
      refine Eq.trans ?_ ((congrArg (Log.heeded · _) (two _)).trans ((heeded_add _).trans (if_neg id))).symm
      rw [if_neg (show ¬ Event.Refused (S := scheme F T N) _ (.step i run (.inr (.inl x)) y n) from id), two, ih]
    · rw [if_neg (show ¬ Event.Refused (S := scheme F T N) _ (.step i run (.inr (.inr a)) y n) from id)]
      exact ih
    · have two (v : Log (scheme F T N)) : (rule F T N).log (v.add (.corrupt i)) = ((rule F T N).log v).add (.corrupt i) := rfl
      refine Eq.trans ?_ ((congrArg (Log.heeded · _) (two _)).trans ((heeded_add _).trans (if_neg id))).symm
      rw [if_neg (show ¬ Event.Refused (S := scheme F T N) _ (.corrupt i) from id), two, ih]
theorem foretoldAt (g : Config (scheme F T N)) : (model F T N).ForetoldAt (refusal F T N) g :=
  foretoldAt_of_never never g (fun i run _ a x m => (log_heeded g.log).symm ▸ Heeded.allows _ i run x (a x m)) fun _ => id
theorem foretold : (model F T N).Foretold (refusal F T N) C := fun g _ => foretoldAt g
theorem transfer (win : Goal (Graupel.scheme F T N) α) (A) :
    success F T N C win A = OnRequest.success F T N win C (behind F T N C A) :=
  Threshold.Refused.exact _ _ _ _ _ _ (refusal F T N) C foretold _ _ A
theorem quiet : Quiet fun g => entries F T N (seen F T N g) :=
  ⟨fun g w x r => record.state (by rfl) x r,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) | a <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem quiet_clear (κ) : Quiet fun g => clearEntries F T N κ (seen F T N g) :=
  ⟨fun g w x r => (clear_record κ).state (by rfl) x r,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) | a <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem with_transfer {ent} (u : ∀ κ, Quiet fun g => ent κ (seen F T N g)) (A) :
    forgeWith F T N C ent A = OnRequest.forgeWith F T N ent C (behind F T N C A) := by
  refine Prog.Same.pr (.right _ fun κ => ?_) _
  unfold dealing
  simp only [LawfulMonad.bind_assoc, pure_bind]
  exact .right _ fun _ => .right _ fun _ => recorded (M := model F T N) (R := refusal F T N) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) (u κ)
    (fun l => (rule F T N).goal (Release.goal F T N l)) A (κ.table, _) _ _ trivial
theorem pass_transfer (A) : forgePass F T N C A = OnRequest.forgePass F T N C (behind F T N C A) :=
  (with_transfer (fun _ => quiet) A).trans (pass_with C _).symm
theorem clear_transfer (A) : forgeClear F T N C A = OnRequest.forgeClear F T N C (behind F T N C A) := with_transfer quiet_clear A
theorem transfers_hold : Transfers := fun _ _ _ _ _ =>
  ⟨never, foretold, fun _ => transfer, fun A => ⟨pass_transfer A, clear_transfer A⟩, log_heeded⟩
theorem bounded {A : Player F T N α} (b : Bounded F T N A qH M) : Bounded F T N (behind F T N C A) qH M :=
  fun x => ⟨run_law (b x).1, run_law (b x).2⟩
theorem unforgeable_holds : Unforgeable := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (OnRequest.unforgeable E F T N C ε (behind F T N C A) qH M a b c e r (bounded u))
theorem atLocks_holds : UnforgeableAtLocks := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (OnRequest.unforgeable_at_locks E F T N C ε (behind F T N C A) qH M a b c e r (bounded u))
theorem oneMore_holds : OneMoreUnforgeable := fun E F T N C ε A qH M a b c e r u n l =>
  (transfer _ A).trans_le (OnRequest.one_more_unforgeable E F T N C ε (behind F T N C A) qH M a b c e r (bounded u) n
    fun x => run_leaves (l x))
theorem strong_holds : StronglyUnforgeable := fun E F T N C ε A qH M a b c e r u =>
  (transfer _ A).trans_le (OnRequest.strongly_unforgeable E F T N C ε (behind F T N C A) qH M a b c e r (bounded u))
section
variable {B : QuantumPlayer F T N α}
theorem quantum_transfer (u : B.Caps Move.isOracle 1 q d h) (win : Goal (Graupel.scheme F T N) α) :
    success F T N C win B.shadow = OnRequest.success F T N win C (quantumBehind F T N C B).shadow :=
  exact_inside (M := model F T N) (R := refusal F T N) foretold u _ _
theorem caps_behind (u : B.Caps Move.isOracle 1 q d h) : (quantumBehind F T N C B).Caps Move.isOracle 1 q d h :=
  inside_caps (M := model F T N) (R := refusal F T N) u
theorem alike_behind (u : B.Caps Move.isOracle 1 q d h) (x) :
    Alike (behind F T N C B.shadow x) ((quantumBehind F T N C B).shadow x) := inside_alike (M := model F T N) (R := refusal F T N) u x
theorem sends_behind (u : B.Caps Move.isOracle 1 q d h) {x} (m : Law.Calls (rule F T N).isMessage (B.shadow x) M) :
    Law.Calls (rule F T N).isMessage ((quantumBehind F T N C B).shadow x) M := inside_calls (M := model F T N) (R := refusal F T N) u m
theorem leaves_behind (u : B.Caps Move.isOracle 1 q d h) {P} (l : ∀ x, Leaves P (B.shadow x)) (x) :
    Leaves P ((quantumBehind F T N C B).shadow x) := inside_leaves (M := model F T N) (R := refusal F T N) u l x
end
theorem with_alike {B : QuantumPlayer F T N (Forgery types)} (u : B.Caps Move.isOracle 1 q d h) (ent) :
    OnRequest.forgeWith F T N ent C (behind F T N C B.shadow) = OnRequest.forgeWith F T N ent C (quantumBehind F T N C B).shadow :=
  Prog.Same.pr (.right _ fun _ => .right _ fun _ => .left (.serve (.of_alike (alike_behind u _)) _ _) _) _
theorem quantum_holds : QuantumUnforgeable := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (OnRequest.quantum_unforgeable E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem quantumAtLocks_holds : QuantumUnforgeableAtLocks := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (OnRequest.quantum_unforgeable_at_locks E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem quantumOneMore_holds : QuantumOneMoreUnforgeable := fun E F T N C ε B q d h M a b c e r u m n l =>
  (quantum_transfer u _).trans_le (OnRequest.quantum_one_more_unforgeable E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) (fun x => sends_behind u (m x)) n (leaves_behind u l))
theorem quantumStrong_holds : QuantumStronglyUnforgeable := fun E F T N C ε B q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (OnRequest.quantum_strongly_unforgeable E F T N C ε (quantumBehind F T N C B) q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem atPass_holds : AtPass := ⟨fun E F T N C ε A qH M a b c e r u =>
  ⟨(pass_transfer A).trans_le (at_pass.2.1 E F T N C ε (behind F T N C A) qH M a b c e r (bounded u)),
    (clear_transfer A).trans_le (at_pass_in_clear.2.1 E F T N C ε (behind F T N C A) qH M a b c e r (bounded u))⟩,
  fun E F T N C ε B q d h M a b c e r u m =>
  ⟨(((with_transfer (fun _ => quiet) _).trans (with_alike u _)).trans (pass_with C _).symm).trans_le
      (at_pass.2.2 E F T N C ε (quantumBehind F T N C B) q d h M a b c e r (caps_behind u) fun x => sends_behind u (m x)),
    ((clear_transfer _).trans (with_alike u _)).trans_le
      (at_pass_in_clear.2.2 E F T N C ε (quantumBehind F T N C B) q d h M a b c e r (caps_behind u) fun x => sends_behind u (m x))⟩⟩
theorem lift_le {win : Goal (Graupel.scheme F T N) α} (h : ∀ a g, (win a g).Le (win.heeded Output.refused a g)) (a g) :
    ((rule F T N).goal win a g).Le (((rule F T N).goal win).heeded (Sent.same .refused) a g) := by
  have := h a ⟨(rule F T N).log g.log, fun i => (g.state i).1, g.shared⟩
  unfold Goal.heeded Rule.goal at *
  dsimp only at *
  rw [log_heeded]
  exact this
theorem noLoss : NoLoss := fun _ F T N C =>
  ⟨fun m A => adv_le (M := model F T N) (lift_le (Heeded.goal_le m)) _ C A,
    fun A => adv_le (M := model F T N) (lift_le Heeded.oneMore_le) _ C A,
    fun A => adv_le (M := model F T N) (lift_le Heeded.marked_le) _ C A,
    fun _ _ => Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun r =>
      lift_le (fun a g => Heeded.release_le g r.2.2 a) _ _),
    fun _ A => plain_play (M := model F T N) never (fun _ _ t => t) A⟩
open Graupel.Control
theorem atOnce_asks (p : Prog Oracle Oracle.Ans α) (k) : (asks F T N p).serve ((askAll F T N).atOnce (α := α)).host k =
    (·, k) <$> p.via fun z => call (Move.oracle (S := scheme F T N) z) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Move.Reply) (Move.oracle (S := scheme F T N) x)) (funext ih)
theorem atOnce_eq (p : Table → Prog Oracle Oracle.Ans α) (y) : atOnce F T N (fun y => asks F T N (p y.1)) y =
    (p y.1).via fun z => call (Move.oracle (S := scheme F T N) z) := by
  show (asks F T N (p y.1)).serve ((askAll F T N).atOnce (α := α)).host _ >>= _ = _
  rw [atOnce_asks, bind_map_left]
  exact bind_pure _
theorem behind_spoiler (i msg) : behind F T N C (spoiler F T N i msg) = atOnce F T N fun y => breaker F T N y.1.pk msg := by
  funext y
  have e (w) : Prod.fst <$> (atOnce F T N (fun y => breaker F T N y.1.pk msg) y).serve (host (model F T N) (refusal F T N)) w =
      atOnce F T N (fun y => breaker F T N y.1.pk msg) y := by
    obtain ⟨p, hp⟩ : ∃ p : Table → Prog Oracle Oracle.Ans (Forgery types), (fun y : Table × _ => breaker F T N y.1.pk msg) =
        fun y : Table × (Party → Option (State E)) => asks F T N (p y.1) :=
      ⟨fun pub => do
        let H (x : Bytes) : Prog Oracle Oracle.Ans Out := call (Oracle.H x)
        let ct := take 48 (← H ((← digest H pub.pk msg) ++ w1Encode 0))
        pure ⟨⟨pub.pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pub.pk)), fun _ => false⟩⟩, rfl⟩
    have q : atOnce F T N (fun y => breaker F T N y.1.pk msg) y = (p y.1).via fun z => call (Move.oracle (S := scheme F T N) z) :=
      (congrArg (fun A => atOnce F T N A y) hp).trans (atOnce_eq p y)
    rw [q, serve_asks, Functor.map_map]
    exact id_map _
  rw [behind, run_eq, spoiler, serve_seq, serve_call]
  simp only [host, Model.sieve]
  split_ifs with a b
  · exact e _
  · exact (b trivial).elim
  · exact e _
theorem won_holds : Won := fun E F T N C i msg moment few => by
  unfold forge
  rw [transfer, behind_spoiler]
  exact (OnRequest.won E F T N C msg few).1.2 moment
end Graupel.OnRequest.Refused
