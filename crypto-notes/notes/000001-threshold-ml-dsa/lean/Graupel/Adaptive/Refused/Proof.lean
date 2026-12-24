import Common.Threshold.Refused.Main
import Common.Threshold.Refused.Proof.Recorded
import Graupel.Adaptive.Quantum.Main
import Graupel.Adaptive.Whole.Main
import Graupel.Adaptive.Refused.Statement
/-! # Graupel under adaptive corruption with refused commands: the condition and the bounds -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {qH M q d h : ℕ}

theorem never : (scheme F T N).NeverReshares Output.refused := fun _ _ _ _ _ _ _ => rfl
theorem allows (w : Log (scheme F T N)) (i run x) (a : (model F T N).allows w i run x) :
    (model F T N).allows (w.heeded Output.refused) i run x :=
  ⟨(sum_add_le _ _).trans a.1, le_of_eq_of_le (congrArg Set.ncard
    (Set.ext fun _ => exists₄_congr fun _ _ _ _ => and_congr_left' started_add_sign)) a.2⟩
theorem foretoldAt (g : Config (scheme F T N)) : (model F T N).ForetoldAt (refusal F T N) g :=
  foretoldAt_of_never never g (allows _) fun _ c =>
    lt_of_eq_of_lt (congrArg (fun P : Party → Prop => #{j | P j} + 1) (corrupt_heeded (w := g.log))) c
theorem foretold : (model F T N).Foretold (refusal F T N) ∅ := fun g _ => foretoldAt g
theorem transfer (moment A) : forge F T N moment A = Adaptive.forge F T N moment (behind F T N A) :=
  Threshold.Refused.exact _ _ _ _ _ _ (refusal F T N) ∅ foretold _ _ A
theorem finished_heeded (w : Log (scheme F T N)) : Finished F T N (w.heeded Output.refused) = Finished F T N w := by
  funext y c r
  exact propext (and_congr_right' (exists₃_congr fun _ _ _ => and_congr started_sign (and_congr
    (iff_of_eq (congrFun (congrFun (congrFun noted_heeded _) _) _)) (and_congr mem_message mem_message))))
theorem stricter (moment) (A : Adversary F T N) : Adaptive.forge F T N moment A ≤ forge F T N moment A := by
  refine forged_le (M := model F T N) (no := Output.refused) (P := Unsigned F T N moment) 4 (fun w f u => ?_) _ ∅ A
  cases moment
  · exact fun y => (congrFun released_heeded y).symm ▸ new_heeded (u y)
  · exact fun y => (congrFun (finished_heeded w) y).symm ▸ new_heeded (u y)
theorem quiet : Quiet (entries F T N) :=
  ⟨fun g w x r => by unfold entries; split <;> rfl,
    fun g i run x => by rcases x with c | (_ | _ | _ | _ | _ | _ | _) <;> rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem release_transfer (A) : forgeUnreleased F T N A = Adaptive.forgeUnreleased F T N (behind F T N A) := by
  refine Prog.Same.pr (.right _ fun d => ?_) _
  have := recorded (M := model F T N) (R := refusal F T N) (C := ∅) (I := fun _ => True)
    (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun g _ => foretoldAt g) quiet
    (fun l => (model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f) A
    (d.1, fun _ => none) d.2.1 d.2.2 trivial
  simp only [toList_empty, List.map_nil] at this
  exact this
theorem release_stricter (A) : Adaptive.forgeUnreleased F T N A ≤ forgeUnreleased F T N A := by
  refine Prog.Le.pr _ (Prog.Le.bind fun d => Prog.Le.bind fun r => ?_)
  simp only [Goal.heeded, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_heeded b⟩, fun y z => ?_⟩
  have : Released F T N r.2.2 (r.2.1.log.heeded Output.refused) y z = Released F T N r.2.2 r.2.1.log y z := by
    funext c q
    exact propext (and_congr (iff_of_eq (congrFun (congrFun (congrFun (finished_heeded _) y) c) q))
      (exists_congr fun _ => and_congr_left' started_sign))
  exact this.symm ▸ new_heeded (c y z)
theorem few (A : Adversary F T N) : Leaves (fun r => 1 ≤ T → #{j | r.2.log.Corrupt j} < T) ((model F T N).play ∅ A) := by
  refine leaves_play (I := fun g => 1 ≤ T → #{j | g.log.Corrupt j} < T) (Leaves.of_forall (fun d one => ?_) _) (fun x g h => ?_) A
  · simp [Log.Corrupt]; omega
  · rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> rw [Model.answer]
    · exact fun _ => h
    · split_ifs
      swap; · exact h
      intro c
      show Leaves _ ((((scheme F T N).step i run x c (g.state i)).serve ((scheme F T N).link g.log.Corrupt i) g.shared) >>= _)
      refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ one => lt_of_le_of_lt (card_le_card fun j m => ?_) (h one)
      exact mem_filter.2 ⟨mem_univ _, (List.mem_cons.1 (mem_filter.1 m).2).resolve_left nofun⟩
    · split_ifs with a
      · refine fun _ => lt_of_le_of_lt ((card_le_card fun j m => ?_).trans (card_insert_le i _)) a.1
        rcases List.mem_cons.1 (mem_filter.1 m).2 with e | e
        · cases e; exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e⟩)
      · exact h
    · exact x.elim
theorem noLoss : NoLoss := fun E F T N => by
  refine ⟨never, foretold, fun A => ⟨fun m => ⟨transfer m A, stricter m A⟩, ⟨release_transfer A, release_stricter A⟩,
    ((plain_play (M := model F T N) never (fun _ _ t => t) A).and (few A)).mono fun r ⟨a, b⟩ strict h =>
      ⟨(a strict h).1, (a strict h).2, fun one => (a strict _).1.2 ⟨.inl rfl, ?_⟩⟩⟩⟩
  refine (congrFun (fit_heeded (M := model F T N) (w := r.2.log) (no := Output.refused)) _).mpr ?_
  refine lt_of_le_of_lt (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, by_contra fun n =>
    (mem_filter.1 m).2 ⟨⟨j, rfl, trivial⟩, ?_⟩⟩) (b one)
  rintro ⟨_, rfl, c, -⟩
  exact n c
theorem bounded {A : Adversary F T N} (b : Bounded F T N A qH M) : Bounded F T N (behind F T N A) qH M :=
  fun x => ⟨run_law (b x).1, run_law (b x).2⟩
theorem unforgeable_holds : Unforgeable := fun E F T N A ε qH M a b c e r u =>
  (transfer _ A).trans_le (Adaptive.unforgeable E F T N (behind F T N A) ε qH M a b c e r (bounded u))
theorem atLastMessage_holds : UnforgeableAtLastMessage := fun E F T N A ε qH M a b c e r u =>
  (transfer _ A).trans_le (Adaptive.unforgeable_at_last_message E F T N (behind F T N A) ε qH M a b c e r (bounded u))
theorem atRelease_holds : UnforgeableAtRelease := fun E F T N A ε qH M a b c e r u =>
  (release_transfer A).trans_le (Adaptive.unforgeable_at_release E F T N (behind F T N A) ε qH M a b c e r (bounded u))
section
variable {B : QuantumAdversary F T N}
theorem quantum_transfer (u : B.Caps Move.isOracle 1 q d h) (moment) :
    forge F T N moment B.shadow = Adaptive.forge F T N moment (quantumBehind F T N B).shadow :=
  exact_inside (M := model F T N) (R := refusal F T N) foretold u _ _
theorem caps_behind (u : B.Caps Move.isOracle 1 q d h) : (quantumBehind F T N B).Caps Move.isOracle 1 q d h :=
  inside_caps (M := model F T N) (R := refusal F T N) u
theorem alike_behind (u : B.Caps Move.isOracle 1 q d h) (x) :
    Alike (behind F T N B.shadow x) ((quantumBehind F T N B).shadow x) := inside_alike (M := model F T N) (R := refusal F T N) u x
theorem sends_behind (u : B.Caps Move.isOracle 1 q d h) {x} (m : Law.Calls (!Move.isOracle ·) (B.shadow x) M) :
    Law.Calls (!Move.isOracle ·) ((quantumBehind F T N B).shadow x) M := inside_calls (M := model F T N) (R := refusal F T N) u m
theorem release_quantum (u : B.Caps Move.isOracle 1 q d h) :
    forgeUnreleased F T N B.shadow = Adaptive.forgeUnreleased F T N (quantumBehind F T N B).shadow :=
  (release_transfer _).trans (Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (alike_behind u _)) _ _) _) _)
end
theorem quantum_holds : QuantumUnforgeable := fun E F T N B ε q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (Adaptive.quantum_unforgeable E F T N (quantumBehind F T N B) ε q d h M a b c e r
    (caps_behind u) fun x => sends_behind u (m x))
theorem quantumAtLastMessage_holds : QuantumUnforgeableAtLastMessage := fun E F T N B ε q d h M a b c e r u m =>
  (quantum_transfer u _).trans_le (Adaptive.quantum_unforgeable_at_last_message E F T N (quantumBehind F T N B) ε q d h M
    a b c e r (caps_behind u) fun x => sends_behind u (m x))
theorem quantumAtRelease_holds : QuantumUnforgeableAtRelease := fun E F T N B ε q d h M a b c e r u m =>
  (release_quantum u).trans_le (Adaptive.quantum_unforgeable_at_release E F T N (quantumBehind F T N B) ε q d h M
    a b c e r (caps_behind u) fun x => sends_behind u (m x))
end Graupel.Adaptive.Refused
