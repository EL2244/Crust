import ExactSeeds.SlotRuns.Proof.StepReplyPassRows
/-! A pass of Verdict meets the rule of the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

theorem Inv.allows (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T))
    (h : (pub ((m, st), L, T) ((m, x), (st', W), T)).Whole u) (s : ∀ c, u.Tests X.t c → x.Sound X.t u c) : Allows st' u := by
  intro k a φ q
  have o := I.order
  have t := I.tied
  have gu := Leads.grown h.1
  have act := (gu.check_lt q).1
  have sent : Sent X.Γ X.C st' u.req u.view := o.sent h
  have low {w₁ s₁ φ₁ rest} (ev : u.view = .tops w₁ :: .shifts s₁ :: .marks φ₁ :: rest) (hk : k = .first ∨ k = .early) :
      w₁ a = X.topOf (u.req.attempts.getD a default) st'.values ∧ st'.errors (u.req.attempts.getD a default) false = some 0 ∧
        (u.req, [.tops w₁], a, .shifts (s₁ a)) ∈ st'.seen ∧ (u.req, [.tops w₁, .shifts s₁], a, .marks (φ₁ a)) ∈ st'.seen := by
    rw [Pass.name gu act]
    have r := Pass.side o t h s q false (sh := s₁) (φ := φ₁) (by simp [ev]) (by simp [ev]) (by rw [ev]; rfl) (by rw [ev]; rfl)
      fun z b => by rcases hk with rfl | rfl <;> simp_all [Covers, OnSide]
    rw [ev] at r
    exact ⟨Pass.top o t h s q ev fun _ _ => by rcases hk with rfl | rfl <;> trivial, r⟩
  have nonce {w₁ s₁ φ₁ s₂ φ₂ rest} (ev : u.view = .tops w₁ :: .shifts s₁ :: .marks φ₁ :: .shifts s₂ :: .marks φ₂ :: rest)
      (hk : k = .first ∨ (k = .second ∧ X.Γ.short u.req = true)) :
      st'.errors (u.req.attempts.getD a default) true = some 0 ∧ (u.req, [.tops w₁, .shifts s₁, .marks φ₁], a, .shifts (s₂ a)) ∈ st'.seen ∧
        (u.req, [.tops w₁, .shifts s₁, .marks φ₁, .shifts s₂], a, .marks (φ₂ a)) ∈ st'.seen := by
    rw [Pass.name gu act]
    have z : ∃ a < u.req.attempts.length, φ₁ a = 0 := ⟨a, act.1, act.2 _ (by simp [ev])⟩
    have r := Pass.side o t h s q true (sh := s₂) (φ := φ₂) (by simp [ev]) (by simp [ev])
      (by rw [ev]; exact ExactSeeds.Proof.step_shift_true.2 ⟨_, _, _, rfl, z⟩)
      (by rw [ev]; exact ExactSeeds.Proof.step_mark_true.2 ⟨_, _, _, _, rfl, z⟩)
      fun z b => by rcases hk with rfl | ⟨rfl, hk⟩ <;> simp_all [Covers, OnSide]
    rw [ev] at r
    exact r
  have q' := q
  unfold Sight.check at q'
  split at q'
  · rename_i k' a' g sv
    cases q'
    obtain ⟨w₁, s₁, φ₁, s₂, φ₂, rest, ev, -⟩ := ExactSeeds.Proof.shape_of (gu.step.symm.trans sv) rfl
    cases k with
    | first =>
      rw [if_neg (by simp)]
      rw [ev] at sent ⊢
      exact ⟨sent, low ev (.inl rfl), nonce ev (.inl rfl)⟩
    | early => simpa [Sight.skips, sv] using gu.skips
    | second =>
      rw [if_neg (by simp)]
      obtain ⟨V, b, b'⟩ := Pass.low_row o t h s sv
      have r := fun c => nonce ev (.inr ⟨rfl, c⟩)
      rw [ev] at sent b b' ⊢
      exact ⟨sent, ⟨V, .inl b, b'⟩, r⟩
    | third =>
      rw [if_neg (by simp)]
      obtain ⟨V, b, b'⟩ := Pass.band_row o t h s sv
      rw [ev] at sent b b' ⊢
      exact ⟨sent, V, .inr b, b'⟩
  · rename_i sv
    split_ifs at q'
    cases q'
    obtain ⟨w₁, s₁, φ₁, s₂, ev, -⟩ := ExactSeeds.Proof.step_mark_true.1 (gu.step.symm.trans sv)
    have r := t.mark u 0 true h sv act
    rw [if_pos rfl]
    rw [ev] at sent r ⊢
    exact ⟨sent, low ev (.inr rfl), _, r⟩
  · cases q'
end ExactSeeds.SlotRuns.Proof.Setup
