import MoulinMajority.Proof.CallSteps
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
variable {G : Setup} {β : Type} {g : Fix'} {t : Task G} {i : Party G} {n : ℕ × ℕ}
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
theorem wrote_put {s : HiddenStore G} {l : Link G} {b b' p} (h : Wrote g s l b p) : Wrote g s (putLink l b') b p := h

end MoulinMajority.ByteBlame.Road
