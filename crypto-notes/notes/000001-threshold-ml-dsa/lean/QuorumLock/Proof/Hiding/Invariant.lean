import QuorumLock.Proof.Hiding.Planted
/-! # The invariant of the coupling -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

structure Coupled (c : Coins P) (seed : P.Honest → P.Seed) (ts : TreeState P) (ist : IdealState P) (D : P.Input → Option (P.Salt × P.Payload))
    (U : P.Label → Bool) (log : List P.LockInput) : Prop where
  ψ : ts.ψ = ist.2.ψ
  voted : ∀ s i, (ts.voted s i).map (fun x => (x.1, x.2.2.1, x.2.2.2)) = ist.2.voted s i
  pays : ∀ s i, (ts.voted s i).map (fun x => (x.1, x.2.1)) = ist.1 s i
  noψ : ∀ s i, ts.ψ s = none → ts.voted s i = none
  salt : ∀ s i g p sa u, ts.voted s i = some (g, p, sa, u) →
    sa = (c.e (s, i, none)).1 ∧ U (s, i, none) = true ∧ D (.inl (s, seed i, i.1, g, p)) = some (c.e (s, i, none))
  kp1 : ∀ s j p', ist.2.leaked s j = some p' → ∃ g, ist.1 s j = some (g, p')
  kp2 : ∀ s j g p, ist.1 s j = some (g, p) → Full (ist.1 s) g → ist.2.leaked s j = some p
  full : ∀ s g, (∃ j, ts.votes s j = some g) →
    InSpan (fun i : P.Honest => P.x i.1) (ts.votes s) (fun g' => c.H (s, g')) (tensor (D := P.D) (mult (c.H (s, g))) 0) →
    P.D ≤ (univ.filter fun j => ts.votes s j = some g).card
  mzT : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true → ts.mz s i k = true →
    D (.inr (cellOf c.φ c.H ψ s g sa i k)) = some (permK p k (c.e (s, i, some k))) ∧ U (s, i, some k) = true
  mzF : ∀ s i g p sa u ψ k, ts.ψ s = some ψ → ts.voted s i = some (g, p, sa, u) → u k = true → ts.mz s i k = false →
    D (.inr (cellOf c.φ c.H ψ s g sa i k)) = none ∧ U (s, i, some k) = false
  unused : ∀ s i l, ts.voted s i = none → U (s, i, l) = false
  dLog : ∀ q : P.LockInput, D (.inr q) ≠ none → q ∈ log ∨ ∃ hi : q.2.2.2.1 ∉ P.Corrupt, ts.voted q.1 ⟨q.2.2.2.1, hi⟩ ≠ none
  dVal : ∀ q o, D (.inr q) = some o → o = c.T (.inr q) ∨
    ∃ s i g p sa u ψ k, q = cellOf c.φ c.H ψ s g sa i k ∧ ts.ψ s = some ψ ∧ ts.voted s i = some (g, p, sa, u) ∧ u k = true
  sVal : ∀ q o, D (.inl q) = some o → o = c.T (.inl q) ∨
    ∃ s i g p sa u, q = (s, seed i, i.1, g, p) ∧ ts.voted s i = some (g, p, sa, u)
  sSeed : ∀ s i g p, D (.inl (s, seed i, i.1, g, p)) ≠ none → ∃ sa u, ts.voted s i = some (g, p, sa, u)

theorem Coupled.init (c : Coins P) (seed : P.Honest → P.Seed) :
    Coupled c seed ({} : TreeState P) IdealState.init (fun _ => none) (fun _ => false) [] where
  ψ := rfl
  voted _ _ := rfl
  pays _ _ := rfl
  noψ _ _ _ := rfl
  salt := by intro s i g p sa u h; cases h
  kp1 := by intro s j p' h; cases h
  kp2 := by intro s j g p h; cases h
  full := by intro s g ⟨j, hj⟩; cases hj
  mzT := by intro s i g p sa u ψ k _ h; cases h
  mzF := by intro s i g p sa u ψ k _ h; cases h
  unused _ _ _ _ := rfl
  dLog := by intro q h; exact absurd rfl h
  dVal := by intro q o h; cases h
  sVal := by intro q o h; cases h
  sSeed := by intro s i g p h; exact absurd rfl h

variable {c : Coins P} {seed : P.Honest → P.Seed} {ts : TreeState P} {ist : IdealState P} {D : P.Input → Option (P.Salt × P.Payload)}
  {U : P.Label → Bool} {log : List P.LockInput}

theorem Coupled.votes (h : Coupled c seed ts ist D U log) (s : P.Slot) : ts.votes s = ist.2.votes s := by
  funext i
  simp only [TreeState.votes, SimState.votes, ← h.voted s i]
  cases ts.voted s i <;> rfl

theorem cellOf_inj {φ : P.Slot → P.Free} {H : P.Slot × P.Msg → Fin P.K → P.F} {ψ ψ' : P.Known} {s s' : P.Slot} {g g' : P.Msg}
    {sa sa' : P.Salt} {i i' : P.Honest} {k k' : P.Kind} (h : cellOf φ H ψ s g sa i k = cellOf φ H ψ' s' g' sa' i' k') :
    s = s' ∧ g = g' ∧ sa = sa' ∧ i = i' ∧ k = k' := by
  simp only [cellOf, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, Subtype.ext h.2.2.2.1, h.2.2.2.2.1⟩

theorem ideal_hs (st : IdealState P) (q : P.SaltInput) : idealStep c st (.saltHash q) = ({ salt := (c.T (.inl q)).1 }, st) := rfl
theorem ideal_he (st : IdealState P) (s : P.Slot) (g : P.Msg) : idealStep c st (.multHash s g) = ({ mults := c.H (s, g) }, st) := rfl
theorem ideal_mat (st : IdealState P) (s : P.Slot) (ψ : P.Known) : idealStep c st (.deal s ψ) =
    if st.2.ψ s = none then ({}, (st.1, { st.2 with ψ := Function.update st.2.ψ s (some ψ) })) else ({}, st) := by
  simp only [idealStep, Query.toSim, Coins.step]; split_ifs <;> rfl
theorem ideal_hl (st : IdealState P) (q : P.LockInput) : idealStep c st (.lockHash q) = ((c.step st.2 (.lockHash q)).1, st) := by
  simp only [idealStep, Query.toSim]
  obtain ⟨s, g, sa, i, k, y⟩ := q
  simp only [Coins.step]; split_ifs <;> rfl
theorem ideal_tag (st : IdealState P) (s : P.Slot) (i : P.Honest) (j : P.Party) :
    idealStep c st (.tag s i j) = ((c.step st.2 (.tag s i j)).1, st) := by
  simp only [idealStep, Query.toSim, Coins.step]
  cases st.2.ψ s <;> cases st.2.voted s i <;> rfl

theorem step_he (h : Coupled c seed ts ist D U log) (s : P.Slot) (g : P.Msg) (k : Answer P → Alg (Query P) (Answer P) Bool) :
    realTree c.φ c.H seed (.ask (.multHash s g) k) ts = realTree c.φ c.H seed (k (idealStep c ist (.multHash s g)).1) ts ∧
      Coupled c seed ts (idealStep c ist (.multHash s g)).2 D U (logAdd (.multHash s g) log) := ⟨rfl, h⟩

theorem step_mat (h : Coupled c seed ts ist D U log) (s : P.Slot) (ψ : P.Known) (k : Answer P → Alg (Query P) (Answer P) Bool) :
    ∃ ts', realTree c.φ c.H seed (.ask (.deal s ψ) k) ts = realTree c.φ c.H seed (k (idealStep c ist (.deal s ψ)).1) ts' ∧
      Coupled c seed ts' (idealStep c ist (.deal s ψ)).2 D U (logAdd (.deal s ψ) log) := by
  rw [ideal_mat]
  by_cases h0 : ts.ψ s = none
  · have h0' : ist.2.ψ s = none := h.ψ ▸ h0
    simp only [if_pos h0']
    refine ⟨{ ts with ψ := Function.update ts.ψ s (some ψ) }, by simp [realTree, h0], ?_⟩
    have hno : ∀ i, ts.voted s i = none := fun i => h.noψ s i h0
    have hps : ∀ s' ψ', Function.update ts.ψ s (some ψ) s' = some ψ' → (∃ i, ts.voted s' i ≠ none) → ts.ψ s' = some ψ' := by
      intro s' ψ' hs ⟨i, hi⟩
      by_cases e : s' = s
      · subst e; exact absurd (hno i) hi
      · rwa [Function.update_of_ne e] at hs
    exact {
      ψ := by simp [h.ψ]
      voted := h.voted
      pays := h.pays
      noψ := by
        intro s' i hs
        by_cases e : s' = s
        · subst e; simp at hs
        · exact h.noψ s' i (by simpa [Function.update_of_ne e] using hs)
      salt := h.salt
      kp1 := h.kp1
      kp2 := h.kp2
      full := h.full
      mzT := fun s' i g p sa u ψ' k hs hv => h.mzT s' i g p sa u ψ' k (hps s' ψ' hs ⟨i, by rw [hv]; simp⟩) hv
      mzF := fun s' i g p sa u ψ' k hs hv => h.mzF s' i g p sa u ψ' k (hps s' ψ' hs ⟨i, by rw [hv]; simp⟩) hv
      unused := h.unused
      dLog := h.dLog
      dVal := by
        intro q o hq
        rcases h.dVal q o hq with e | ⟨s', i, g, p, sa, u, ψ', k, e1, e2, e3, e4⟩
        · exact Or.inl e
        · refine Or.inr ⟨s', i, g, p, sa, u, ψ', k, e1, ?_, e3, e4⟩
          by_cases e : s' = s
          · subst e; exact absurd (hno i) (by rw [e3]; simp)
          · show Function.update ts.ψ s (some ψ) s' = some ψ'; rw [Function.update_of_ne e]; exact e2
      sVal := h.sVal
      sSeed := h.sSeed }
  · have h0' : ¬ ist.2.ψ s = none := h.ψ ▸ h0
    simp only [if_neg h0']
    exact ⟨ts, by simp [realTree, h0], h⟩

theorem step_hs (h : Coupled c seed ts ist D U log) (q : P.SaltInput) (hb : ¬ SeedHit seed ist log (.saltHash q))
    (k : Answer P → Alg (Query P) (Answer P) Bool) :
    stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (.ask (.saltHash q) k) ts) D U =
      stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (k (idealStep c ist (.saltHash q)).1) ts)
        (Function.update D (.inl q) (some (c.T (.inl q)))) U ∧
      Coupled c seed ts (idealStep c ist (.saltHash q)).2 (Function.update D (.inl q) (some (c.T (.inl q)))) U
        (logAdd (.saltHash q) log) := by
  obtain ⟨s, sv, i, g, p⟩ := q
  have hns : ∀ (s' : P.Slot) (i' : P.Honest) (g' : P.Msg) (p' : P.Payload), (s, sv, i, g, p) ≠ (s', seed i', i'.1, g', p') := by
    intro s' i' g' p' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, e2, e3, -, -⟩ := e
    apply hb
    refine ⟨e3 ▸ i'.2, ?_⟩
    subst e3; rw [e2]
  have hv : (D (.inl (s, sv, i, g, p))).getD (c.T (.inl (s, sv, i, g, p))) = c.T (.inl (s, sv, i, g, p)) := by
    cases hd : D (.inl (s, sv, i, g, p)) with
    | none => rfl
    | some o =>
      rcases h.sVal _ o hd with e | ⟨s', i', g', p', sa, u, e, -⟩
      · exact e
      · exact absurd e (hns s' i' g' p')
  refine ⟨by simp only [realTree, stopped, hv]; rfl, ?_⟩
  rw [ideal_hs]
  have upd : ∀ (s' : P.Slot) (i' : P.Honest) (g' : P.Msg) (p' : P.Payload),
      Function.update D (.inl (s, sv, i, g, p)) (some (c.T (.inl (s, sv, i, g, p)))) (.inl (s', seed i', i'.1, g', p')) =
        D (.inl (s', seed i', i'.1, g', p')) := by
    intro s' i' g' p'
    exact Function.update_of_ne (fun e => hns s' i' g' p' (Sum.inl_injective e).symm) _ _
  exact {
    ψ := h.ψ, voted := h.voted, pays := h.pays, noψ := h.noψ
    salt := fun s' i' g' p' sa u hv' => by rw [upd]; exact h.salt s' i' g' p' sa u hv'
    kp1 := h.kp1, kp2 := h.kp2, full := h.full
    mzT := fun s' i' g' p' sa u ψ k h1 h2 h3 h4 => by
      rw [Function.update_of_ne (by simp)]; exact h.mzT s' i' g' p' sa u ψ k h1 h2 h3 h4
    mzF := fun s' i' g' p' sa u ψ k h1 h2 h3 h4 => by
      rw [Function.update_of_ne (by simp)]; exact h.mzF s' i' g' p' sa u ψ k h1 h2 h3 h4
    unused := h.unused
    dLog := fun q hq => h.dLog q (by rwa [Function.update_of_ne (by simp)] at hq)
    dVal := fun q o hq => h.dVal q o (by rwa [Function.update_of_ne (by simp)] at hq)
    sVal := by
      intro q o hq
      by_cases e : q = (s, sv, i, g, p)
      · subst e; simp at hq; exact Or.inl hq.symm
      · rw [Function.update_of_ne (fun e' => e (Sum.inl_injective e'))] at hq; exact h.sVal q o hq
    sSeed := fun s' i' g' p' hq => h.sSeed s' i' g' p' (by rwa [upd] at hq) }

end QuorumLock
