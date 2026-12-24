import QuorumLock.Proof.Hiding.StepCall
/-! # The invariant after a vote -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {c : Coins P} {seed : P.Honest → P.Seed} {ts : TreeState P} {ist : IdealState P}
  {D : P.Input → Option (P.Salt × P.Payload)} {U : P.Label → Bool} {log : List P.LockInput}

theorem upd2 {A B C : Type} [DecidableEq A] [DecidableEq B] (f : A → B → C) (a a' : A) (b b' : B) (v : C) :
    Function.update f a (Function.update (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases h1 : a' = a
  · subst h1
    by_cases h2 : b' = b
    · subst h2; simp
    · simp [h2]
  · simp [h1]

noncomputable def tsVote (c : Coins P) (ts : TreeState P) (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload) : TreeState P :=
  { ts with voted := Function.update ts.voted s (Function.update (ts.voted s) i
              (some (g, p, (c.e (s, i, none)).1, drawn c.H (ts.votes s) s i g))),
            mz := Function.update ts.mz s (Function.update (ts.mz s) i fun _ => false) }

noncomputable def istVote (c : Coins P) (ist : IdealState P) (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload) : IdealState P :=
  (Function.update ist.1 s (Function.update (ist.1 s) i (some (g, p))),
    { ist.2 with voted := Function.update ist.2.voted s (Function.update (ist.2.voted s) i
                   (some (g, (c.e (s, i, none)).1, drawn c.H (ist.2.votes s) s i g))),
                 leaked := Function.update ist.2.leaked s fun j =>
                   (leakOf (Function.update (ist.1 s) i (some (g, p))) g j).or (ist.2.leaked s j) })

theorem tsVote_vt (s s' : P.Slot) (i i' : P.Honest) (g : P.Msg) (p : P.Payload) : (tsVote c ts s i g p).voted s' i' =
    if s' = s ∧ i' = i then some (g, p, (c.e (s, i, none)).1, drawn c.H (ts.votes s) s i g) else ts.voted s' i' :=
  upd2 _ _ _ _ _ _

theorem tsVote_vs (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload) :
    (tsVote c ts s i g p).votes s = Function.update (ts.votes s) i (some g) := by
  funext j
  simp only [TreeState.votes, tsVote_vt, true_and]
  by_cases h : j = i
  · subst h; simp
  · simp [h, TreeState.votes]

theorem tsVote_vs_ne {s s' : P.Slot} (hs : s' ≠ s) (i : P.Honest) (g : P.Msg) (p : P.Payload) :
    (tsVote c ts s i g p).votes s' = ts.votes s' := by
  funext j; simp [TreeState.votes, tsVote_vt, hs]

theorem full_other (pv : P.Honest → Option (P.Msg × P.Payload)) (i : P.Honest) (hi : pv i = none) {g g' : P.Msg} (p : P.Payload)
    (hg : g' ≠ g) : Full (Function.update pv i (some (g, p))) g' ↔ Full pv g' := by
  unfold Full
  have : ∀ j, ((Function.update pv i (some (g, p)) j).map (·.1) = some g') ↔ ((pv j).map (·.1) = some g') := by
    intro j
    by_cases h : j = i
    · subst h; simp [hi, Ne.symm hg]
    · rw [Function.update_of_ne h]
  simp only [this]

theorem Coupled.vote (h : Coupled c seed ts ist D U log) {s i g p ψ} (hψ : ts.ψ s = some ψ) (hv : ts.voted s i = none)
    (hP : ¬ EarlyHit c ist log (.lock s i g p)) (hS : ¬ SpanHit c ist log (.lock s i g p)) :
    Coupled c seed (tsVote c ts s i g p) (istVote c ist s i g p)
      (Function.update D (.inl (s, seed i, i.1, g, p)) (some (c.e (s, i, none)))) (Function.update U (s, i, none) true)
      log := by
  have hok : ist.2.Accepts s i := ⟨by rw [← h.ψ, hψ]; simp, by rw [← h.voted s i, hv]; rfl⟩
  have hpi : ist.1 s i = none := by rw [← h.pays s i, hv]; rfl
  have old : ∀ {s' i' x}, ts.voted s' i' = some x → ¬ (s' = s ∧ i' = i) := by
    rintro s' i' x hx ⟨rfl, rfl⟩; rw [hv] at hx; cases hx
  have keep : ∀ {s' i' x}, ts.voted s' i' = some x → (tsVote c ts s i g p).voted s' i' = some x := by
    intro s' i' x hx; rw [tsVote_vt, if_neg (old hx), hx]
  have hmz : ∀ s' i' k, (tsVote c ts s i g p).mz s' i' k = if s' = s ∧ i' = i then false else ts.mz s' i' k := by
    intro s' i' k
    have := congrFun (upd2 ts.mz s s' i i' fun _ => false) k
    simp only [tsVote]; rw [this]; split_ifs <;> rfl
  exact {
    ψ := h.ψ
    voted := by
      intro s' i'
      simp only [tsVote_vt, istVote, upd2]
      split_ifs
      · simp [h.votes s]
      · exact h.voted s' i'
    pays := by
      intro s' i'
      simp only [tsVote_vt, istVote, upd2]
      split_ifs
      · rfl
      · exact h.pays s' i'
    noψ := by
      intro s' i' h1
      rw [tsVote_vt, if_neg]
      · exact h.noψ s' i' h1
      · rintro ⟨rfl, -⟩; exact absurd ((show ts.ψ s' = none from h1).symm.trans hψ) (by simp)
    salt := by
      intro s' i' g' p' sa u h1
      rw [tsVote_vt] at h1
      split_ifs at h1 with e
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl, -⟩ := h1
        simp
      · rw [Function.update_of_ne (fun e' => e (by simpa using e')), Function.update_of_ne (fun e' => e (by
          simp only [Sum.inl.injEq, Prod.mk.injEq] at e'; exact ⟨e'.1, Subtype.ext e'.2.2.1⟩))]
        exact h.salt s' i' g' p' sa u h1
    kp1 := by
      intro s' j p' h1
      simp only [istVote] at h1 ⊢
      by_cases e : s' = s
      · subst e
        simp only [Function.update_self] at h1 ⊢
        cases hl : leakOf (Function.update (ist.1 s') i (some (g, p))) g j with
        | some p'' =>
          rw [hl] at h1
          obtain rfl : p'' = p' := by simpa using h1
          unfold leakOf at hl
          split at hl
          · rename_i g1 p1 e1
            split_ifs at hl
            exact ⟨g1, by rw [e1, Option.some.inj hl]⟩
          · cases hl
        | none =>
          rw [hl] at h1
          obtain ⟨g', hg'⟩ := h.kp1 s' j p' (by simpa using h1)
          refine ⟨g', ?_⟩
          rw [Function.update_of_ne (fun e => by rw [e, hpi] at hg'; cases hg')]; exact hg'
      · simp only [Function.update_of_ne e] at h1 ⊢; exact h.kp1 s' j p' h1
    kp2 := by
      intro s' j g' p' h1 h2
      simp only [istVote] at h1 h2 ⊢
      by_cases e : s' = s
      · subst e
        simp only [Function.update_self] at h1 h2 ⊢
        by_cases eg : g' = g
        · subst eg; simp [leakOf, h1, h2]
        · have hj : j ≠ i := fun e => by subst e; simp at h1; exact eg h1.1.symm
          rw [Function.update_of_ne hj] at h1
          have hk := h.kp2 s' j g' p' h1 ((full_other _ i hpi p eg).1 h2)
          simp [leakOf, Function.update_of_ne hj, h1, eg, hk]
      · simp only [Function.update_of_ne e] at h1 h2 ⊢; exact h.kp2 s' j g' p' h1 h2
    full := by
      intro s' g' h1 h2
      by_cases e : s' = s
      · subst e
        rw [tsVote_vs, h.votes s'] at h1 h2 ⊢
        by_contra hlt
        exact hS ⟨hok, g', h1, not_le.1 hlt, h2⟩
      · rw [tsVote_vs_ne e] at h1 h2 ⊢; exact h.full s' g' h1 h2
    mzT := by
      intro s' i' g' p' sa u ψ' k h1 h2 h3 h4
      rw [hmz] at h4
      rw [tsVote_vt] at h2
      split_ifs at h4 h2 with e
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
      exact h.mzT s' i' g' p' sa u ψ' k h1 h2 h3 h4
    mzF := by
      intro s' i' g' p' sa u ψ' k h1 h2 h3 h4
      rw [hmz] at h4
      rw [tsVote_vt] at h2
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
      split_ifs at h4 h2 with e
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        refine ⟨?_, h.unused _ _ _ hv⟩
        by_contra hD
        rcases h.dLog _ hD with hl | ⟨hi, hne⟩
        · refine hP ⟨hok, ψ', h.ψ ▸ h1, k, ?_, hl⟩
          rw [← h.votes s']; simpa [drawn] using h3
        · exact hne hv
      · exact h.mzF s' i' g' p' sa u ψ' k h1 h2 h3 h4
    unused := by
      intro s' i' l h1
      rw [tsVote_vt] at h1
      split_ifs at h1 with e
      rw [Function.update_of_ne (fun e' => e (by simp only [Prod.mk.injEq] at e'; exact ⟨e'.1, e'.2.1⟩))]
      exact h.unused s' i' l h1
    dLog := by
      intro q hq
      rw [Function.update_of_ne (by simp)] at hq
      refine (h.dLog q hq).imp id fun ⟨hi, hne⟩ => ⟨hi, ?_⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
      rw [keep hx]; simp
    dVal := by
      intro q o hq
      rw [Function.update_of_ne (by simp)] at hq
      exact (h.dVal q o hq).imp id fun ⟨s', i', g', p', sa, u, ψ', k, e1, e2, e3, e4⟩ =>
        ⟨s', i', g', p', sa, u, ψ', k, e1, e2, keep e3, e4⟩
    sVal := by
      intro q o hq
      by_cases e : q = (s, seed i, i.1, g, p)
      · exact Or.inr ⟨s, i, g, p, _, _, e, by rw [tsVote_vt, if_pos ⟨rfl, rfl⟩]⟩
      · rw [Function.update_of_ne (fun e' => e (Sum.inl_injective e'))] at hq
        exact (h.sVal q o hq).imp id fun ⟨s', i', g', p', sa, u, e1, e2⟩ => ⟨s', i', g', p', sa, u, e1, keep e2⟩
    sSeed := by
      intro s' i' g' p' hq
      by_cases e : (s', seed i', i'.1, g', p') = (s, seed i, i.1, g, p)
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, e3, rfl, rfl⟩ := e
        obtain rfl : i' = i := Subtype.ext e3
        exact ⟨_, _, by rw [tsVote_vt, if_pos ⟨rfl, rfl⟩]⟩
      · rw [Function.update_of_ne (fun e' => e (Sum.inl_injective e'))] at hq
        obtain ⟨sa, u, hx⟩ := h.sSeed s' i' g' p' hq
        exact ⟨sa, u, keep hx⟩ }

end QuorumLock
