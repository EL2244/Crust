import Common.Threshold.Proof.Simulate
import Graupel.Proof.Release.Nearest
import Graupel.Statement.Release.Reading
/-! # Graupel: a party keeps blocks that pass and good challenges alone -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common
attribute [local irreducible] firstGood
variable {E : Evaluator} {p : Secrets} {β γ : Type}
def Made (p : Secrets) (k : Kept E) : Prop := ∃ α, k.block = E.eval p.table α ∧ E.passes k.block
def Batch.Sound (p : Secrets) : Batch E → Prop
  | .committed t kept => p.T ≤ #t.signers ∧ ∀ a, ∀ v ∈ kept a, Made p v.1
  | .ready t _ _ kept => p.T ≤ #t.signers ∧ ∀ a, ∀ k ∈ kept a, Made p k
  | .dropped => True
def Run.Sound (p : Secrets) : Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. => p.T ≤ #t.signers
  | .opened t _ _ _ _ kept => p.T ≤ #t.signers ∧ ∀ a, ∀ k ∈ kept a, Made p k
  | .told t _ _ live => p.T ≤ #t.signers ∧ ∀ a, ∀ k ∈ live a, Made p k.1 ∧ GoodChallenge k.2.2
  | _ => True
structure Sound (p : Secrets) (s : State E) : Prop where
  (secrets : s.secrets = p) (run : ∀ r, Run.Sound p (s.run r)) (batch : ∀ rid, ∀ b ∈ s.batch rid, Batch.Sound p b)
variable {s : State E}
theorem Sound.put (h : Sound p s) {r u} (ok : Run.Sound p u) : Sound p (s.put r u) := ⟨h.secrets, fun r' => by
  show Run.Sound p (update s.run r u r')
  by_cases e : r' = r
  exacts [by rwa [e, update_self], by rw [update_of_ne e]; exact h.run r'], h.batch⟩
theorem Sound.store {r u rid b} (h : Sound p s) (ok : Run.Sound p u) (ok' : Batch.Sound p b) : Sound p ((s.put r u).store rid b) :=
  ⟨h.secrets, (h.put ok).run, fun rid' b' (m : b' ∈ update s.batch rid (some b) rid') => by
    by_cases e : rid' = rid
    · rw [e, update_self] at m; cases m; exact ok'
    · rw [update_of_ne e] at m; exact h.batch _ _ m⟩
theorem leaves_any {P : γ → Prop} (q : Code E β) {k : β → Code E γ} (h : ∀ b, Leaves P (k b)) : Leaves P (q >>= k) :=
  (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q).bind fun b _ => h b
theorem leaves_each {n : ℕ} {f : Fin n → Code E β} {P : Fin n → β → Prop} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun y => ∀ i, P i (y i)) (each n f) := by
  induction n with
  | zero => exact (·.elim0)
  | succ n ih => exact (h 0).bind fun _ u => (ih fun i => h i.succ).bind fun _ v => Fin.cases u v
theorem leaves_forEach {n : ℕ} (L : Fin n → Option β) {f : Fin n → β → Code E γ} {P : Fin n → β → γ → Prop}
    (h : ∀ i b, Leaves (P i b) (f i b)) : Leaves (fun y => ∀ i, ∀ v ∈ y i, ∃ b ∈ L i, P i b v) (forEach L f) :=
  leaves_each (f := fun k => (L k).elim (pure none) fun v => some <$> f k v) (P := fun i y => ∀ v ∈ y, ∃ b ∈ L i, P i b v) fun i => by
    cases L i with
    | none => exact fun _ e => nomatch e
    | some b =>
      exact Leaves.map (P := fun y => ∀ v ∈ y, ∃ b' ∈ some b, P i b' v) some
        ((h i b).mono fun _ u _ e => ⟨b, rfl, Option.some.inj e ▸ u⟩)
theorem good_pick (c : Fin 16 → Challenge) (s : Fin 16 → Seed) : ∀ k ∈ (firstGood c).map fun j => (s j, c j), GoodChallenge k.2 :=
  fun k m => by obtain ⟨j, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact Proof.Sign.pick_ok e
theorem leaves_pick (A μ w) : Leaves (fun o => ∀ k ∈ o, GoodChallenge k.2) (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  with_reducible refine leaves_any _ fun o => leaves_any _ fun c => ?_
  exact good_pick c _
theorem leaves_commit (q S string rid a b) : Leaves (fun v => v.1.block = b) (commitW (E := E) q S string rid a b) := by
  unfold commitW
  exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => rfl
attribute [local irreducible] pickChallenge commitW
theorem leaves_some {P : β → Prop} {q : Code E β} (h : Leaves P q) : Leaves (fun v => ∀ o ∈ v, P o) (some <$> q) :=
  Leaves.map (P := fun v => ∀ o ∈ v, P o) some (h.mono fun _ u _ e => Option.some.inj e ▸ u)
theorem Sound.step (h : Sound p s) (r x) : Leaves (fun y => Sound p y.2) (step s r x) := by
  have now := h.run r
  have own := h.secrets
  unfold Graupel.step
  dsimp only
  split
  case h_1 =>
    split_ifs with u
    exacts [leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => h.put (own ▸ u.2.1), h]
  case h_2 e => rw [e] at now; split_ifs; exacts [h.put now, h.put trivial]
  case h_3 e =>
    rw [e] at now
    split_ifs
    swap; · exact h.put trivial
    refine leaves_any _ fun y => ?_
    cases y
    · exact h.put trivial
    refine leaves_any _ fun _ => leaves_any _ fun α => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => ?_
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
      · refine leaves_any _ fun _ => h.store trivial ⟨old.1, fun a k m => ?_⟩
        obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 m
        exact old.2 a z mz
      · exact h.store trivial trivial
    · exact h
  case h_5 =>
    split
    · next e =>
      have old := h.batch _ _ e
      split_ifs
      swap; · exact h
      refine leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        h.store ⟨old.1, fun a k m => old.2 a k ?_⟩ ⟨old.1, fun a k m => old.2 a k ?_⟩ <;>
        beta_reduce at m <;> split_ifs at m <;> first | exact m | cases m
    · exact h
  case h_6 e =>
    rw [e] at now
    split_ifs
    rotate_left
    · exact h.store trivial trivial
    · exact h
    refine (leaves_forEach (P := fun _ _ v => ∀ o ∈ v, ∀ k ∈ o, GoodChallenge k.2) _ fun _ _ => leaves_any _ fun y => ?_).bind
      fun c good => ?_
    · cases y
      exacts [fun _ e => (nomatch e), leaves_some (leaves_pick _ _ _)]
    split_ifs
    · exact h.store trivial trivial
    refine leaves_any _ fun _ => leaves_any _ fun _ => h.put ⟨now.1, fun a k m => ?_⟩
    simp only [Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.pure_def,
      Option.some.injEq] at m
    obtain ⟨b, mb, o, mo, rfl⟩ := m
    obtain ⟨_, -, u⟩ := good a _ mo
    exact ⟨now.2 a b mb, u _ rfl _ rfl⟩
  case h_7 =>
    split_ifs
    exacts [leaves_any _ fun _ => leaves_any _ fun _ => h.put trivial, h.store trivial trivial, h]
  case h_8 => exact h
theorem Reached.sound (h : Reached p s) : Sound p s := by
  induction h with
  | start => exact ⟨rfl, fun _ => trivial, nofun⟩
  | step _ out ih => exact out _ (ih.step ..)
theorem decrypts : Decrypts := fun E κ T c p state right pos dealt reach i run t rid view live told a k m => by
  have own (j) := (reach j).sound.secrets
  have now := (reach i).sound.run run
  rw [told] at now
  obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 a k m
  rw [(dealt i).2.2.1] at made
  refine ⟨passes, good, ⟨α₀, made⟩, fun α block => ?_⟩
  have test := right.test α a.position k.2.2 i (block ▸ passes) good
  have sum := phase_sum (state := state) (c := c) (ok := κ.ok) pos ((dealt i).2.1 ▸ now.1)
    fun j _ => own j ▸ ⟨(dealt j).1, (dealt j).2.2.2⟩
  intro r v'
  unfold Opens plaintext
  rw [sum, sum, own, (dealt i).1, (dealt i).2.2.1, block]
  exact reads_phase E κ test.1 (test.2 _)
end Graupel.Release
