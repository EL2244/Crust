import MoulinHelped.Proof.CallWireRun
noncomputable section
namespace MoulinHelped.Fast.CallWire
open Classical Finset Shared.Games MoulinHelped.ByteBlame MoulinHelped.Linking.Keep
variable {G : Setup} {l : Link G}

def helpers (l : Link G) : Link G := { l with task := l.task.among (l.task.parties \ l.task.signers) }
theorem helpers_old (b : Road.Batch l.task) {j : Party G} : j ∈ (helpers l).task.parties ↔ j ∈ l.task.parties ∧ j ∉ l.task.signers := by
  obtain ⟨S', key, K, e⟩ := (Road.Batch.form b)
  show j ∈ (l.task.among (l.task.parties \ l.task.signers)).parties ↔ _
  rw [e]; exact mem_sdiff
theorem helpers_number (b : Road.Batch l.task) : (helpers l).task.number = l.task.number := by
  obtain ⟨S', key, K, e⟩ := (Road.Batch.form b)
  show (l.task.among (l.task.parties \ l.task.signers)).number = _
  rw [e]; rfl
end MoulinHelped.Fast.CallWire

namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.Fast.CallWire
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {t : Task G} {i : Party G} {n : ℕ × ℕ}
  {φ : β → Option ReadyBatch}

variable (g t) in
def Head (p : PostCommit G β) (q : Party G → PostCommit G (Option ReadyBatch)) (e : ℕ) : Prop := ∀ s f, p.run (oras g) = .send s f →
  (∀ y, s.step = .testValue y → e = 3) ∧ ∀ j ∈ t.parties \ G.corrupt, ∃ s' f', (q j).run (oras g) = .send s' f' ∧ s'.step = s.step
theorem akin_head {o p q due e} (h : Akin t (oras g) i o n φ p q due e) : Head g t p q e := by
  induction p with
  | ask x f ih => exact ih _ h
  | send s f =>
    intro _ _ e'; cases e'
    obtain ⟨-, -, -, -, h1, s', k', h2, -⟩ := h
    exact ⟨h1, fun j hj => ⟨_, _, (h2 j hj).1, (h2 j hj).2.2.1⟩⟩
  | _ => exact fun _ _ e => nomatch e
def Ending (P : β → Prop) : PostCommit G β → Prop
  | .done b => P b | .fail => True | .send _ f => ∀ r e, Ending P (f r e) | .ask _ f => ∀ y, Ending P (f y)
theorem ending_bind {γ : Type} {P : β → Prop} (p : PostCommit G γ) {k : γ → PostCommit G β} (h : ∀ b, Ending P (k b)) : Ending P (p >>= k) := by
  induction p with
  | ask x k' ih => exact fun y => ih y
  | send s k' ih => exact fun r e => ih r e
  | done b => exact h b
  | fail => trivial
theorem ending_true {P : β → Prop} (h : ∀ b, P b) (p : PostCommit G β) : Ending P p := by
  induction p with
  | ask x k ih => exact fun y => ih y
  | send s k ih => exact fun r e => ih r e
  | done b => exact h b
  | fail => trivial
theorem wrote_put {s : HiddenStore G} {l : Link G} {b b' p} (h : Wrote g s l b p) : Wrote g s (putLink l b') b p := h

end MoulinHelped.ByteBlame.Road
