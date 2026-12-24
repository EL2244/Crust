import Common.Ladder.Proof.Stock
import Common.Ladder.Witness.Forgery
/-! # The signing oracle of the games gives valid signatures -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function Sim

/-- In every world with a consistent hash, each signature of the stock signer under a short key passes the stock verifier. -/
def SignerIsCorrect : Prop := ∀ (W : World) (a : Rho × Mat) (s : Pair) (L : ℕ) (m : Bytes), W.Consistent →
  size s.1 ≤ 4 ∧ size s.2 ≤ 4 →
  W.Pr (do (← Stock.sign W.hash 55 L a s m).elim (pure True) (accepts W.hash 55 (.of a (image a.2 s)) m)) = 1

theorem attempt_eq {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (mu : Bytes) :
    Stock.attempt hash 55 A s mu = sample (boxInt 5 (-524287) 1048575) >>= fun y =>
      hash (mu ++ w1Encode (highBits (A.app (modq y)))) >>= fun o => hash (take 48 o) >>= fun o' =>
        pure (if Passes A (image A s) o' (modq y + scale (sampleInBall o') (modq s.1)) then
          some (sigOf A (image A s) o o' (modq y + scale (sampleInBall o') (modq s.1))) else none) := by
  simp only [Stock.attempt, challengeOf_eq, bind_assoc, pure_bind, Passes, sigOf, rest_eq, Accepted]
theorem mem_loop {W : World} {A : Mat} {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) {mu : Bytes} {L : ℕ} {st r σ}
    (hr : r ∈ (lawWith W.env.answer (firstSome (Stock.attempt W.hash 55 A s mu) L) st).support) (e : r.1 = some σ) :
    ∃ z o o' s₁, Passes A (image A s) o'.1 z ∧ σ = sigOf A (image A s) o.1 o'.1 z ∧ o'.2 = r.2 ∧
      o ∈ (lawWith W.env.answer (W.hash (point A (image A s) mu o'.1 z)) s₁).support ∧
      o' ∈ (lawWith W.env.answer (W.hash (take 48 o.1)) o.2).support := by
  induction L generalizing st with
  | zero => rw [mem_pure.1 hr] at e; cases e
  | succ L ih =>
    rw [firstSome, attempt_eq] at hr
    simp only [bind_assoc, pure_bind, mem_bind] at hr
    obtain ⟨y, -, o, ho, o', ho', hr⟩ := hr
    split_ifs at hr with c
    · obtain rfl := mem_pure.1 hr
      refine ⟨_, o, o', y.2, c, (Option.some.inj e).symm, rfl, ?_, ho'⟩
      have h := And.left (And.right c)
      rw [rest_eq] at h
      rwa [point, rest_eq, high_rest (Regularity.small_key o'.1 hs.2) h]
    · exact ih (by rw [attempt_eq]; exact hr)
theorem signerIsCorrect : SignerIsCorrect := fun W a s L m hW hs => by
  refine pr_eq_one _ fun st r hr => ?_
  obtain ⟨σ, hσ, hr⟩ := mem_bind.1 hr
  obtain ⟨mu, hmu, hσ⟩ := mem_bind.1 hσ
  cases e : σ.1 with
  | none => rw [e] at hr; rw [mem_pure.1 hr]; trivial
  | some v =>
    obtain ⟨z, o, o', s₁, c, rfl, e₂, ho, ho'⟩ := mem_loop hs hσ e
    rw [e, Option.elim_some, accepts_eq, ← e₂] at hr
    simp only [mem_bind, mem_pure] at hr
    obtain ⟨mu', hmu', u, hu, u', hu', rfl⟩ := hr
    have e1 : mu.1 = mu'.1 := digest_again hW hmu (e₂ ▸ Reach.of hσ) hmu'
    have e2 : o'.1 = u.1 := again hW ho' (Reach.of hmu') hu
    rw [← e1, ← e2, w1At_sigOf c] at hu'
    have e3 : o.1 = u'.1 := again hW ho ((Reach.of ho').trans ((Reach.of hmu').trans (Reach.of hu))) hu'
    simp only [sigOf, e3, and_true]
    exact ⟨And.left c, And.right (And.right (And.right c))⟩
end Common.Ladder.Witness
