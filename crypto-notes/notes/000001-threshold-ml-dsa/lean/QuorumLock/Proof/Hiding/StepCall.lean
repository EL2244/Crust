import QuorumLock.Proof.Hiding.StepTag
/-! # The coupling at a call of a lock hash -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {c : Coins P} {seed : P.Honest → P.Seed} {ts : TreeState P} {ist : IdealState P}
  {D : P.Input → Option (P.Salt × P.Payload)} {U : P.Label → Bool} {log : List P.LockInput}

theorem hlRead_eq (i : P.Honest) {s g sa kk ψ p u} (h1 : ts.ψ s = some ψ) (h2 : ts.voted s i = some (g, p, sa, u))
    (h3 : u kk = true) : hlRead c.φ c.H ts (cellOf c.φ c.H ψ s g sa i kk) =
      if ts.mz s i kk = false then some ((s, i, some kk), permK p kk) else none := by
  unfold hlRead cellOf
  simp only [i.2, not_false_eq_true, dite_true, Subtype.coe_eta, h1, h2, h3, true_and]

theorem hlRead_not {q : P.LockInput}
    (hn : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true →
      cellOf c.φ c.H ψ s g sa i k ≠ q) : hlRead c.φ c.H ts q = none := by
  obtain ⟨s, g, sa, i, kk, y⟩ := q
  unfold hlRead
  simp only
  split_ifs with hi
  · rfl
  · cases h1 : ts.ψ s with
    | none => rfl
    | some ψ =>
      cases h2 : ts.voted s ⟨i, hi⟩ with
      | none => rfl
      | some x =>
        obtain ⟨g', p, sa', u⟩ := x
        simp only
        rw [if_neg]
        rintro ⟨rfl, rfl, h3, rfl, -⟩
        exact hn s ⟨i, hi⟩ g' p sa' u ψ kk h1 h2 h3 rfl

theorem Coupled.full_of_key (h : Coupled c seed ts ist D U log) (s : P.Slot) (g : P.Msg) :
    Full (ist.1 s) g ↔ P.D ≤ (univ.filter fun j => ts.votes s j = some g).card := by
  unfold Full
  have : ∀ j, (ist.1 s j).map (·.1) = ts.votes s j := fun j => by
    simp only [TreeState.votes, ← h.pays s j]; cases ts.voted s j <;> rfl
  simp only [this]

theorem sim_hl_prog (h : Coupled c seed ts ist D U log) (i : P.Honest) {s g sa kk ψ p u} (h1 : ts.ψ s = some ψ)
    (h2 : ts.voted s i = some (g, p, sa, u)) (h3 : u kk = true) (hd : Determined c.H (ist.2.votes s) s g kk) :
    (c.step ist.2 (.lockHash (cellOf c.φ c.H ψ s g sa i kk))).1 = { out := (permK p kk (c.e (s, i, some kk))).2 } := by
  have hv : ist.2.voted s i = some (g, sa, u) := by rw [← h.voted s i, h2]; rfl
  have hc : ∃ (hi : i.1 ∉ P.Corrupt) (ψ' : P.Known) (u : P.Kind → Bool), ist.2.ψ s = some ψ' ∧
      ist.2.voted s ⟨i.1, hi⟩ = some (g, sa, u) ∧ u kk = true ∧
      P.val ψ (c.φ s) (c.H (s, g)) i.1 kk = P.val ψ' (c.φ s) (c.H (s, g)) i.1 kk ∧ Determined c.H (ist.2.votes s) s g kk :=
    ⟨i.2, ψ, u, h.ψ ▸ h1, hv, h3, rfl, hd⟩
  simp only [cellOf, Coins.step]
  refine (congrArg Prod.fst (dif_pos hc)).trans ?_
  rcases kk with j | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · simp [permK]
  · simp [permK]
  · have hdet : InSpan (fun i : P.Honest => P.x i.1) (ts.votes s) (fun g' => c.H (s, g'))
        (tensor (D := P.D) (mult (c.H (s, g))) 0) := by
      rcases hd with ⟨j, -, e⟩ | hd
      · cases e
      · rw [h.votes s]; exact hd
    have hf := h.full s g ⟨i, by simp [TreeState.votes, h2]⟩ hdet
    have hk := h.kp2 s i g p (by rw [← h.pays s i, h2]; rfl) ((h.full_of_key s g).2 hf)
    simp [permK, shiftP, hk]

theorem sim_hl_T (h : Coupled c seed ts ist D U log) (q : P.LockInput)
    (hn : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true →
      cellOf c.φ c.H ψ s g sa i k ≠ q) : (c.step ist.2 (.lockHash q)).1 = { out := (c.T (.inr q)).2 } := by
  obtain ⟨s, g, sa, i, kk, y⟩ := q
  simp only [Coins.step]
  rw [dif_neg]
  rintro ⟨hi, ψ, u, h1, h2, h3, rfl, -⟩
  have hvt := h.voted s ⟨i, hi⟩
  rw [h2] at hvt
  obtain ⟨⟨g', p, sa', u'⟩, hx, e⟩ := Option.map_eq_some_iff.1 hvt
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact hn s ⟨i, hi⟩ g' p sa' u' ψ kk (h.ψ ▸ h1) hx h3 rfl

theorem step_hl (h : Coupled c seed ts ist D U log) (q : P.LockInput) (hb : ¬ ValueHit c ist log (.lockHash q))
    (k : Answer P → Alg (Query P) (Answer P) Bool) :
    ∃ ts' D' U', stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (.ask (.lockHash q) k) ts) D U =
      stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (k (idealStep c ist (.lockHash q)).1) ts') D' U' ∧
      Coupled c seed ts' (idealStep c ist (.lockHash q)).2 D' U' (logAdd (.lockHash q) log) := by
  rw [ideal_hl]
  have hl : ∀ q' ∈ log, q' ∈ logAdd (.lockHash q) log := fun _ hq => List.mem_cons_of_mem _ hq
  by_cases hp : ∃ s i g p sa u ψ kk, ts.ψ s = some ψ ∧ ts.voted s i = some (g, p, sa, u) ∧ u kk = true ∧
      cellOf c.φ c.H ψ s g sa i kk = q
  · obtain ⟨s, i, g, p, sa, u, ψ, kk, h1, h2, h3, rfl⟩ := hp
    have hd : Determined c.H (ist.2.votes s) s g kk := by
      by_contra hd
      exact hb ⟨i.2, ψ, u, h.ψ ▸ h1, by rw [← h.voted s i, h2]; rfl, h3, rfl, hd⟩
    simp only [realTree, hlRead_eq i h1 h2 h3, sim_hl_prog h i h1 h2 h3 hd]
    cases hm : ts.mz s i kk with
    | false =>
      have h4 := h.mzF s i g p sa u ψ _ h1 h2 h3 hm
      refine ⟨_, _, _, ?_, h.plant h1 h2 h3 _ hl⟩
      simp only [if_true, stopped, if_pos h4]
      rfl
    | true =>
      have h4 := h.mzT s i g p sa u ψ _ h1 h2 h3 hm
      refine ⟨ts, _, U, ?_, h.plain (cellOf c.φ c.H ψ s g sa i kk) _ hl (Or.inl List.mem_cons_self) ?_⟩
      · simp only [Bool.true_eq_false, if_false, stopped, h4.1]
        rfl
      · intro s' i' g' p' sa' u' ψ' k' _ h2' _ h4' e
        obtain ⟨rfl, rfl, rfl, -⟩ := same_vote h2 h2' e
        rw [hm] at h4'; cases h4'
  · have hn : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true →
        cellOf c.φ c.H ψ s g sa i k ≠ q := fun s i g p sa u ψ k h1 h2 h3 e => hp ⟨s, i, g, p, sa, u, ψ, k, h1, h2, h3, e⟩
    refine ⟨ts, _, U, ?_, h.plain q _ hl (Or.inl List.mem_cons_self)
      fun s i g p sa u ψ k h1 h2 h3 _ => hn s i g p sa u ψ k h1 h2 h3⟩
    simp only [realTree, hlRead_not hn, sim_hl_T h q hn, stopped, h.getT q hn]

end QuorumLock
