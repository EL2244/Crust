import Nunatak.Proof.Near.Twin
/-! # One step of the two runs of the near hop

Each step of the first run (the detached game with the masks of attempt `τ` fixed in advance) is coupled with the step
of the second run (`nearTest`'s run on the sample `b`) so that the answers agree and the states stay twins, or the first run
has opened attempt `τ`. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- Two programs that start with one program couple along the couplings of their continuations on its results. -/
theorem coupled_bind_same' {α β γ : Type} {Rel : α → β → Prop} (p : Prog Empty (fun _ => Unit) γ)
    {f₁ : γ → Prog Empty (fun _ => Unit) α} {f₂ : γ → Prog Empty (fun _ => Unit) β}
    (h : ∀ c ∈ (law p).support, Coupled Rel 1 0 (law (f₁ c)) (law (f₂ c))) :
    Coupled Rel 1 0 (law (p >>= f₁)) (law (p >>= f₂)) := fun F F' h1 hF => by
  rw [Gyre.Online.law_bind, Gyre.Online.law_bind, mean_bind, mean_bind]
  simpa using mean_mono _ fun c hc => by simpa using h c hc F F' h1 hF

/-- The answer with fixed masks never stops the run. -/
theorem fixedAnswer_stops (H : Bytes → Out) (N τ : ℕ) (A : Mat) (s : Pair) (β : Masks) (j : ℕ) (J : Piece)
    (X : Piece → NoncePiece) (prev : Option ℕ) (P : Piece → AttemptPiece) (msg mu : Bytes) :
    Leaves (fun r => r.2.2.2 = false) (fixedAnswer H N τ A s β j J X prev P msg mu) :=
  leaves_bind_all_near fun _ => leaves_bind_all_near fun _ => leaves_bind_all_near fun _ => rfl

/-- **One step.** -/
theorem twin_step (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (a : Rho × Mat) (s : Pair) (β : Masks) (pk : PK)
    (b : Vec 6 Fq) (hb : ∀ p, maskImage a.2 (withMasks β p) = b) (x : Empty ⊕ Ask) (s₁ s₂ : State)
    (tw : Twin τ a.2 b s₁ s₂) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Twin τ a.2 b r.2 r'.2) ∨ r.2.Opened τ) 1 0
      (host H pk (fixedAnswer H N τ a.2 s β) x s₁) (host H pk (probeAnswer (.plain H expandA) N a s b τ) x s₂) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | nonce J X =>
    unfold host
    simp only [parties]
    exact coupled_bind_same' _ fun x _ => coupled_pure (Or.inl ⟨rfl, twin_nonce tw _⟩)
  | attempt n P msg =>
    unfold host
    simp only [parties]
    rw [show s₂.nonces[n]? = s₁.nonces[n]? by rw [tw.sameNonces]]
    rcases hn : s₁.nonces[n]? with _ | r
    · exact coupled_pure (Or.inl ⟨rfl, tw⟩)
    dsimp only
    by_cases hs : r.spent = true
    · rw [if_pos hs, if_pos hs]
      exact coupled_pure (Or.inl ⟨rfl, tw⟩)
    rw [if_neg hs, if_neg hs]
    have hs' : r.spent = false := by simpa using hs
    refine coupled_bind_same' _ fun mu _ => ?_
    by_cases hj : s₁.attempts.length = τ
    · have hj₂ : s₂.attempts.length = τ := tw.sameLength.trans hj
      have e2 : probeAnswer (.plain H expandA) N a s b τ s₂.attempts.length r.J r.X r.last P msg mu =
          ((refresh N r.J r.X r.last : Prog Empty (fun _ => Unit) _) >>= fun X =>
            probe (fixedHash H) false a.2 s b r.J X P mu >>= fun y => pure (X, P, y)) := by
        simp only [probeAnswer, if_pos hj₂]
        rfl
      rw [e2]
      simp only [fixedAnswer, if_pos hj, bind_assoc, pure_bind, probe, settle, Bool.false_eq_true, if_false]
      refine coupled_bind_same' _ fun X _ => coupled_bind_same' _ fun p _ => ?_
      have hH : (fun K => maskImage a.2 (update P r.J (withMasks β p) K)) = update (fun K => maskImage a.2 (P K)) r.J b := by
        funext K
        by_cases e : K = r.J
        · subst e; simp [hb]
        · simp [update_of_ne e]
      have hD : (fun K => dither'Of (update P r.J (withMasks β p) K)) =
          update (fun K => dither'Of (P K)) r.J (dither'Of p) := by
        funext K
        by_cases e : K = r.J
        · subst e; simp [dither'Of, withMasks]
        · simp [update_of_ne e]
      rw [hH, hD]
      refine coupled_bind_same' _ fun y _ => ?_
      have hP : ∀ K, K ≠ r.J → P K = update P r.J (withMasks β p) K := fun K e => (update_of_ne e _ _).symm
      have hbJ : maskImage a.2 (update P r.J (withMasks β p) r.J) = b := by simp [hb]
      by_cases hp : Passes (image a.2 s) y.2.2 y.1
      · simp only [hp, if_true]
        exact coupled_pure (Or.inl ⟨rfl, twin_attempt_here tw hn hs' hj X msg _ P y.1 _ _ false true hP hbJ⟩)
      · simp only [hp, if_false]
        exact coupled_pure (Or.inl ⟨rfl, twin_attempt_here tw hn hs' hj X msg _ P y.1 _ _ false true hP hbJ⟩)
    · have e : probeAnswer (.plain H expandA) N a s b τ s₂.attempts.length r.J r.X r.last P msg mu =
          fixedAnswer H N τ a.2 s β s₁.attempts.length r.J r.X r.last P msg mu := by
        rw [tw.sameLength]
        simp only [probeAnswer, fixedAnswer, if_neg hj]
        rfl
      rw [e]
      refine coupled_bind_same' _ fun c hc => coupled_pure (Or.inl ⟨rfl, ?_⟩)
      exact twin_attempt_other tw hn hs' hj c.1 ⟨n, msg, c.1, c.2.1, c.2.2.1.1.1, c.2.2.1.1.2, c.2.2.1.2, c.2.2.2⟩
        (law_support_leaves (fixedAnswer_stops ..) c hc) msg
  | reveal a' =>
  unfold host
  simp only [parties]
  by_cases ha : a' = τ
  · subst ha
    rcases h1 : s₁.attempts[a']? with _ | r₁
    · have h2 : s₂.attempts[a']? = none := by
        rw [List.getElem?_eq_none_iff, tw.sameLength]; exact List.getElem?_eq_none_iff.1 h1
      rw [h2]
      exact coupled_pure (Or.inl ⟨rfl, tw⟩)
    · obtain ⟨r₂, h2, n, hn, m⟩ := tw.here r₁ h1
      rw [Option.mem_def] at h2 hn
      have h2n : s₂.nonces[r₂.nonce]? = some n := by rw [tw.sameNonces, m.1]; exact hn
      rw [h2]
      dsimp only
      rw [hn, h2n]
      dsimp only
      by_cases hc : n.spent = false ∧ n.last = some a'
      · rw [if_pos hc, if_pos hc]
        exact coupled_pure (Or.inr (opened_reveal_here h1 hn hc.2 _ _))
      · rw [if_neg hc, if_neg hc]
        exact coupled_pure (Or.inl ⟨rfl, tw⟩)
  · rw [tw.others a' ha]
    rcases ht : s₁.attempts[a']? with _ | t
    · exact coupled_pure (Or.inl ⟨rfl, tw⟩)
    · dsimp only
      rw [show s₂.nonces[t.nonce]? = s₁.nonces[t.nonce]? by rw [tw.sameNonces]]
      rcases hr : s₁.nonces[t.nonce]? with _ | r
      · exact coupled_pure (Or.inl ⟨rfl, tw⟩)
      · dsimp only
        by_cases hc : r.spent = false ∧ r.last = some a'
        · rw [if_pos hc, if_pos hc]
          exact coupled_pure (Or.inl ⟨rfl, twin_reveal_other tw ha ht hr hc.1 hc.2⟩)
        · rw [if_neg hc, if_neg hc]
          exact coupled_pure (Or.inl ⟨rfl, tw⟩)
end Nunatak
