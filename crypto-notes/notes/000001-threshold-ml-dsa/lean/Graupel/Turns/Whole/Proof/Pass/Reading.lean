import Graupel.Proof.Release.Reading
import Graupel.Turns.Whole.Proof.Hosting
import Graupel.Turns.Whole.Statement.Pass.Reading
/-! # Graupel with tokens: a member keeps blocks that pass and good challenges alone -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common
open Graupel.Release (Made leaves_forEach leaves_pick leaves_some phase_sum reads_phase)
attribute [local irreducible] firstGood
variable {E : Evaluator} {Z : Sizes} {p : Secrets} {β γ : Type}
def Fine (p : Secrets) : Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. => p.T ≤ #t.signers
  | .opened t _ _ _ _ kept => p.T ≤ #t.signers ∧ ∀ a, ∀ k ∈ kept a, Made p k
  | .told t _ _ live => p.T ≤ #t.signers ∧ ∀ a, ∀ k ∈ live a, Made p k.1 ∧ GoodChallenge k.2.2
  | _ => True
structure Sound (p : Secrets) (s : State E) : Prop where
  (secrets : s.secrets = p) (run : ∀ r, Fine p (s.run r)) (batch : ∀ rid, ∀ b ∈ s.batch rid, Release.Batch.Sound p b)
variable {s : State E}
theorem Sound.put (h : Sound p s) {r u} (ok : Fine p u) : Sound p (s.put r u) := ⟨h.secrets, fun r' => by
  show Fine p (update s.run r u r')
  by_cases e : r' = r
  exacts [by rwa [e, update_self], by rw [update_of_ne e]; exact h.run r'], h.batch⟩
theorem Sound.store {r u rid b} (h : Sound p s) (ok : Fine p u) (ok' : Release.Batch.Sound p b) :
    Sound p ((s.put r u).store rid b) :=
  ⟨h.secrets, (h.put ok).run, fun rid' b' (m : b' ∈ update s.batch rid (some b) rid') => by
    by_cases e : rid' = rid
    · rw [e, update_self] at m; cases m; exact ok'
    · rw [update_of_ne e] at m; exact h.batch _ _ m⟩
theorem leaves_skip {Q : Type} {R : Q → Type} {P : γ → Prop} (q : Prog Q R β) {k : β → Prog Q R γ} (h : ∀ b, Leaves P (k b)) :
    Leaves P (q >>= k) := (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q).bind fun b _ => h b
theorem ite_leaves {Q : Type} {R : Q → Type} {P : γ → Prop} {c : Prop} {_ : Decidable c} {q q' : Prog Q R γ} (h : Leaves P q)
    (h' : Leaves P q') : Leaves P (ite c q q') := by split_ifs <;> assumption
theorem leaves_commit (q A string rid a b) : Leaves (fun v => v.1.block = b) (commitW (E := E) q A string rid a b) := by
  unfold commitW
  exact leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => rfl
attribute [local irreducible] pickChallenge commitW
theorem Sound.step (h : Sound p s) (r x) : Leaves (fun y => Sound p y.2) (step Z s r x) := by
  have now := h.run r
  have own := h.secrets
  unfold Whole.step
  dsimp only
  split
  case h_1 =>
    split_ifs with u
    exacts [leaves_old (leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ =>
      h.put (own ▸ u.2.1)), h]
  case h_2 e => rw [e] at now; split_ifs; exacts [h.put now, h.put trivial]
  case h_3 e =>
    rw [e] at now
    split_ifs
    swap; · exact h.put trivial
    refine leaves_skip _ fun y => ?_
    cases y
    · exact h.put trivial
    refine leaves_old (leaves_skip _ fun _ => leaves_skip _ fun α => leaves_skip _ fun _ => leaves_skip _ fun _ =>
      leaves_skip _ fun _ => ?_)
    split_ifs with u
    swap; · exact h.put trivial
    refine (leaves_forEach (P := fun _ b v => v.1.block = b) _ fun _ _ => leaves_commit _ _ _ _ _ _).bind fun y made =>
      h.store trivial ⟨now, fun a v m => ?_⟩
    obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨b, mb, e⟩ := made a z mz
    have mem := List.mem_of_getElem? mb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 mem
    exact ⟨α j, own ▸ e, e ▸ u.1 _ mem⟩
  case h_4 =>
    split
    · next e =>
      have old := h.batch _ _ e
      split_ifs
      · refine leaves_skip _ fun _ => h.store trivial ⟨old.1, fun a k m => ?_⟩
        obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 m
        exact old.2 a z mz
      · exact h.store trivial trivial
    · exact h
  case h_5 => split_ifs; exacts [leaves_skip _ fun _ => leaves_skip _ fun _ => h, h]
  case h_6 =>
    split
    · next e =>
      have old := h.batch _ _ e
      split_ifs
      swap; · exact h
      refine leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ => leaves_skip _ fun _ =>
        h.store ⟨old.1, fun a k m => old.2 a k ?_⟩ ⟨old.1, fun a k m => old.2 a k ?_⟩ <;>
        beta_reduce at m <;> split_ifs at m <;> first | exact m | cases m
    · exact h
  case h_7 e =>
    rw [e] at now
    split_ifs
    rotate_left
    · exact h.store trivial trivial
    · exact h
    refine leaves_old ((leaves_forEach (P := fun _ _ v => ∀ o ∈ v, ∀ k ∈ o, GoodChallenge k.2) _ fun _ _ =>
      leaves_skip _ fun y => ?_).bind fun c good => ?_)
    · cases y
      exacts [fun _ e => (nomatch e), leaves_some (leaves_pick _ _ _)]
    split_ifs
    · exact h.store trivial trivial
    refine leaves_skip _ fun _ => leaves_skip _ fun _ => h.put ⟨now.1, fun a k m => ?_⟩
    simp only [Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.pure_def,
      Option.some.injEq] at m
    obtain ⟨b, mb, o, mo, rfl⟩ := m
    obtain ⟨_, -, u⟩ := good a _ mo
    exact ⟨now.2 a b mb, u _ rfl _ rfl⟩
  case h_8 =>
    split_ifs
    exacts [leaves_skip _ fun _ => leaves_skip _ fun _ => h.put trivial, h.store trivial trivial, h]
  case h_9 =>
    refine ite_leaves h ?_
    split
    · exact h
    · exact ite_leaves (ite_leaves (leaves_skip _ fun _ => h.put trivial) (h.put trivial)) (h.store trivial trivial)
  case h_10 => exact h
theorem Reached.sound (h : Reached Z p s) : Sound p s := by
  induction h with
  | start => exact ⟨rfl, fun _ => trivial, nofun⟩
  | step _ out ih => exact out _ (ih.step ..)
/-- The phase shares of f + 1 or more parties add up to the phase under the dealer's key. -/
theorem crew_phase {f : ℕ} {ok} {c : Fin f → RQ} {state : Party → State E} {A : Finset Party} (room : f + 1 ≤ #A)
    (h : ∀ i ∈ A, (state i).secrets.id = i ∧
      (state i).secrets.share = ringElement ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) (ct : Ciphertext) :
    ∑ j ∈ A, phaseShare (state j).secrets A ct = phase ok ct :=
  phase_sum (E := E) (T := f + 1) (c := c) (state := fun j => ⟨(state j).secrets, fun _ => .idle, fun _ => none⟩)
    (Nat.succ_pos _) room h ct
theorem decrypts : Decrypts := fun E Z κ c p state dealt reach i run t rid view live told a k m => by
  have own (j) := (reach j).sound.secrets
  have now := (reach i).sound.run run
  rw [told] at now
  obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 a k m
  rw [(dealt i).2.2.1] at made
  refine ⟨passes, good, ⟨α₀, made⟩, fun α right block => ?_⟩
  have test := right.test α a.position k.2.2 i (block ▸ passes) good
  have sum := crew_phase (state := state) (c := c) (ok := κ.ok) ((dealt i).2.1 ▸ now.1)
    fun j _ => own j ▸ ⟨(dealt j).1, (dealt j).2.2.2⟩
  intro r v'
  unfold Opens plaintext
  rw [sum, sum, own, (dealt i).1, (dealt i).2.2.1, block]
  exact reads_phase E κ test.1 (test.2 _)
theorem tied : Tied := fun E F keys p A rid view a k v' => by
  obtain ⟨kept, ct, c⟩ := k
  have h (x : HashInput E) : (old (Graupel.hash x)).via (primitives F keys) = pure (F.hash (.inl x)) := rfl
  have e (f : Fin 5 → HashInput E) : (old (each 5 fun j => Graupel.hash (f j))).via (primitives F keys) =
      pure fun j => F.hash (.inl (f j)) := by
    rw [old, via_each, via_each]; exact each_pure ..
  unfold shareLock written lockInput
  simp only [via_bind, h, e, pure_bind]
end Graupel.Turns.Whole.Pass
