import Graupel.Proof.Release.Clear
import Graupel.Turns.Crew.Proof.Pass.Base
import Graupel.Turns.Crew.Statement.Pass.Reading
/-! # Graupel by turns: the record of passes reads the rejection test and the inputs of the last round -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (via_leaves)
variable {E : Evaluator} {Z : Sizes} {p : Secrets} {s : State E}

theorem sound_step (h : Release.Sound p s) (r x) : Leaves (fun y => Release.Sound p y.2) (step Z s r x) := by
  have any {β γ : Type} {P : γ → Prop} (q : Code E β) {k : β → Code E γ} (u : ∀ b, Leaves P (k b)) : Leaves P (q >>= k) :=
    Hop.leaves_bind (Hop.leaves_true q) fun b _ => u b
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [step]
    split
    swap; · exact h
    next e =>
    have old := h.batch _ _ e
    split_ifs
    swap; · exact h
    refine any _ fun _ => any _ fun _ => any _ fun _ => any _ fun _ => any _ fun _ =>
      h.store ⟨old.1, fun a k m => old.2 a k ?_⟩ ⟨old.1, fun a k m => old.2 a k ?_⟩ <;>
      beta_reduce at m <;> split_ifs at m <;> first | exact m | cases m
  · rw [step]
    split_ifs
    exacts [any _ fun _ => Hop.leaves_map _ fun _ => h, h]
  · exact Proof.Text.leaves_then (via_leaves _ (h.step r x)) fun _ u => u
theorem Reached.sound (h : Reached Z p s) : Release.Sound p s := by
  induction h with
  | start => exact ⟨rfl, fun _ => trivial, nofun⟩
  | step _ out ih => exact out _ (sound_step ih ..)
theorem decrypts : Decrypts := fun E Z κ c p state dealt reach i run t rid view live told a k m => by
  have own (j) := (reach j).sound.secrets
  have now := (reach i).sound.run run
  rw [told] at now
  obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 a k m
  rw [(dealt i).2.2.1] at made
  refine ⟨passes, good, ⟨α₀, made⟩, fun α right block => ?_⟩
  have test := right.test α a.position k.2.2 i (block ▸ passes) good
  have sum := Release.phase_sum (T := Z.f + 1) (state := state) (c := c) (ok := κ.ok) (Nat.succ_pos _) ((dealt i).2.1 ▸ now.1)
    fun j _ => own j ▸ ⟨(dealt j).1, (dealt j).2.2.2⟩
  intro r v'
  unfold Release.Opens Release.plaintext
  rw [sum, sum, own, (dealt i).1, (dealt i).2.2.1, block]
  exact Release.reads_phase E κ test.1 (test.2 _)
theorem tied : Tied := fun E F Z keys state => by
  refine ⟨fun i r t rid view live v' => ?_, fun test x reply h => ?_⟩
  swap
  · unfold meeting at h
    split at h
    swap; · exact absurd rfl h
    split at h
    · next told => exact ⟨_, _, _, _, _, _, _, _, _, told, rfl⟩
    · exact absurd rfl h
  intro s view' run alive ok
  refine ⟨?_, fun test y n z => ?_⟩
  swap
  · simp only [meeting, show (state i).run r = _ from run, List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨a, k, hk, l, hl, o, e⟩ => ⟨a, k, l, hk, hl, o, e.symm⟩, fun ⟨a, k, l, hk, hl, o, e⟩ => ⟨a, k, hk, l, hl, o, e.symm⟩⟩
  have low {β : Type} (q : Graupel.Code E β) : (old q).via (primitives F keys) =
      (q.via (Graupel.primitives F.toPrimitives keys)).via fun z => call (Sum.inl z) :=
    (Proof.Text.via_twice ..).trans ((congrArg (Prog.via · q) (funext fun x => via_call (primitives F keys) (Sum.inl x))).trans (Proof.Text.via_twice ..).symm)
  have h (x : HashInput E) : (Graupel.hash x).via (Graupel.primitives F.toPrimitives keys) = pure (F.hash x) := rfl
  have one (a : Attempt) (k : (Kept E × Pick) × Fin P4) : (shareResponse s.secrets t.signers rid view' a k).via
      (Graupel.primitives F.toPrimitives keys) = (Release.written F.toPrimitives s.secrets t.signers rid view' a k.1 k.2).via
        (Graupel.primitives F.toPrimitives keys) := by
    obtain ⟨⟨kept, ct, c⟩, l⟩ := k
    unfold shareResponse Release.written Release.padInputs
    simp only [via_bind, via_each, h, each_pure, pure_bind]
  have whole : (Graupel.step s r (.values v')).via (Graupel.primitives F.toPrimitives keys) = ((fun y => (.responseShares y, s.put r .idle)) <$>
      forEach (fun a => do pure (← live a, ← v' a)) (shareResponse s.secrets t.signers rid view')).via
        (Graupel.primitives F.toPrimitives keys) := by
    unfold Graupel.step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]; rfl
  rw [step, Hop.via_map, Hop.via_map, low, low, whole, Hop.via_map, Hop.via_map, Proof.Text.map_twice]
  refine congrArg (_ <$> Prog.via _ ·) ?_
  simp only [forEach, via_each]
  refine congrArg _ (funext fun a => ?_)
  cases (do pure (← live a, ← v' a) : Option _) with
  | none => rfl
  | some k => exact (Hop.via_map ..).trans ((congrArg _ (one a k)).trans (Hop.via_map ..).symm)
end Graupel.Turns.Crew.Pass
