import Rime.BoundSessions.Proof.Sessions.LoosenMean
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Finset Shared.Games Common Rime.Tool
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) {g : (y : Y ρ W) → YAns ρ W y} {s : Dealt.State (Upper ρ W)}
  {t : State ρ W} {lk : Fin ρ.n × ℕ × ℕ → Share.Masked.Link ρ W} {i : Fin ρ.n} {l : ℕ × ℕ}
def Moves (g : (y : Y ρ W) → YAns ρ W y) (s : Dealt.State (Upper ρ W)) (t : State ρ W)
    (lk : Fin ρ.n × ℕ × ℕ → Share.Masked.Link ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) (y : Masked.Req ρ W) : Prop :=
  ∀ (F : (Option y.Rep × List (Note (Gs ρ W))) × Dealt.State (Upper ρ W) → ℝ≥0∞)
    (F' : (Option y.Rep × List (Note (Gs ρ W))) × State ρ W × Lo ρ W → ℝ≥0∞),
    (∀ r s' t' lk', Tied g s' t' lk' → F (r, s') ≤ F' (r, t', relink s' lk')) →
    avg (fixed (pull g) (Dealt.answer C' (.request i l free y) s)) F ≤
      avg (lawWith (low C' g) (request i free (t.keys i) t.next y (t.noted (i, l))) (relink s lk))
        fun r => F' (r.1.1, noting t i l r.1.2.1 r.1.2.2, r.2)
variable {C'}
theorem moves_none (h : Tied g s t lk) (no : s.group = none ∨ s.shares i = none) (free y) : Moves C' g s t lk i l free y := by
  intro F F' le
  have e := h.idle no l
  have stay := le (none, []) s t lk h
  rw [← noting_self t i l] at stay
  rw [up_none C' no]
  cases y with
  | offer => rw [request, mean_map, low_none C' no]; exact stay
  | commit u salt S hds => rw [request, if_neg (by rw [e]; exact fun o => nomatch o.1), mean_pure]; exact stay
  | reveal u S cms sealed ctx M =>
    have : (t.noted (i, l)).committed u = none := by rw [e]; rfl
    simp only [request, this, mean_pure]; exact stay
  | sign u sd tg =>
    have : (t.noted (i, l)).revealed u = none := by rw [e]; rfl
    simp only [request, this, mean_pure]; exact stay
variable {γ : Group (Gs ρ W)} {E k} (h : Tied g s t lk) (hγ : s.group = some γ) (hs : s.shares i = some (E, k))
include h hγ hs
theorem Tied.still {st : Masked.Link ρ W} {N : Noted ρ W} {ns n' lk'} (off : N.offered = st.offered)
    (e : st.committed = (s.links (i, l)).committed ∧ N.committed = (t.noted (i, l)).committed ∧
      st.revealed = (s.links (i, l)).revealed ∧ N.revealed = (t.noted (i, l)).revealed)
    (lks : ∀ y, y ≠ (i, t.next, 0) → lk' y = lk y) (le : t.next ≤ n') : Tied g (upper s i l st ns) (noting t i l N n') lk' := by
  have old {m u c} (r : Ref N m u c) : Ref (t.noted (i, l)) m u c := by
    cases c <;> simp only [Ref, e.2.1, e.2.2.2] at r <;> exact r
  refine h.touch hγ hs (u := 0) (c := false) ((h.kept hγ hs l).frame off e fun m u c r => congrArg _ (lks _ ?_)) lks
    (fun l' u c _ r => (h.below _ _ _ _ _ r).false) le fun m u c r => .inl ⟨old r, (h.below _ _ _ _ _ (old r)).ne⟩
  rintro ⟨⟩; exact (h.below _ _ _ _ _ r).false
theorem moves_offer (free) : Moves C' g s t lk i l free .offer := by
  intro F F' le
  have K := h.kept hγ hs l
  rw [up_some C' hγ hs, upper_offer, request, mean_map, low_some C' hγ hs lk l (s.links (i, l)), lower_offer]
  split_ifs
  · rw [avg_map, avg_map]
    refine avg_le_avg fun r _ => le _ _ _ _ (h.still hγ hs ?_ ⟨rfl, rfl, rfl, rfl⟩ (fun y q => update_of_ne q ..) le_rfl)
    exact congrArg (update · _ true) K.offered
  · rw [avg_pure, avg_pure]
    exact le _ _ _ _ (h.still hγ hs K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun y q => update_of_ne q ..) le_rfl)
theorem moves_commit (free u salt S hds) : Moves C' g s t lk i l free (.commit u salt S hds) := by
  intro F F' le
  have K := h.kept hγ hs l
  rw [up_some C' hγ hs, request, K.offered]
  by_cases c : (s.links (i, l)).offered u ∧ i ∈ S.1 ∧ hds i = u
  swap
  · rw [upper_commit_none _ _ _ _ c, if_neg c, avg_pure, mean_pure]
    exact le _ _ _ _ (h.still hγ hs K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) le_rfl)
  rw [upper_commit _ _ _ _ c, if_pos c, mean_map, low_some C' hγ hs lk l (s.links (i, l)), lower_commit]
  split_ifs
  swap
  · rw [avg_pure, avg_pure]
    exact le _ _ _ _ (h.still hγ hs K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun y q => update_of_ne q ..) (Nat.le_succ _))
  rw [avg_map, avg_map]
  refine avg_le_avg fun r _ => ?_
  dsimp only [Function.comp]
  by_cases v : ∀ j, ((eval (asksUp g i k) (Masked.values γ ⟨i, s.ks i, E⟩ u (⟨salt, S, (hds ·)⟩, r))).nonce j).isSome
  swap
  · simp only [if_neg v, reduceCtorEq, if_false]
    exact le _ _ _ _ (h.still hγ hs rfl ⟨rfl, rfl, rfl, rfl⟩ (fun y q => update_of_ne q ..) (Nat.le_succ _))
  simp only [if_pos v, reduceCtorEq, if_false]
  refine le _ _ _ _ (h.touch hγ hs (n := t.next) (u := u) (c := false) (K.commit rfl ⟨rfl, rfl, rfl, rfl⟩
    (fun m u' c' x _ => congrArg _ (update_of_ne ?_ ..)) (by simp) ?_) (fun y q => update_of_ne q ..)
    (fun l' u c _ x => (h.below _ _ _ _ _ x).false) (Nat.le_succ _) fun m u' c' x => ?_)
  · rintro ⟨⟩; exact (h.below _ _ _ _ _ x).false
  · rintro _ _ _ ⟨⟩; exact ⟨_, salt, r, rfl, by simp only [update_self], rfl⟩
  · cases c' with
    | true => exact .inl ⟨x, (h.below _ _ _ _ _ (show Ref _ m u' true from x)).ne⟩
    | false =>
      obtain ⟨S', hds', x⟩ := x
      by_cases q : u' = u
      · subst q
        simp only [Option.elim, update_self] at x
        cases x; exact .inr ⟨rfl, Nat.lt_succ_self _, rfl, rfl⟩
      · simp only [Option.elim, update_of_ne q] at x
        exact .inl ⟨⟨S', hds', x⟩, (h.below _ _ _ u' false ⟨S', hds', x⟩).ne⟩
theorem Tied.move {st : Masked.Link ρ W} {N : Noted ρ W} {ns lk' n u c} (was : Ref (t.noted (i, l)) n u c)
    (own : Kept (asksUp g i k) γ ⟨i, s.ks i, E⟩ st N fun m => lk' (i, m, 0)) (lks : ∀ y, y ≠ (i, n, 0) → lk' y = lk y)
    (refs : ∀ m u' c', Ref N m u' c' → Ref (t.noted (i, l)) m u' c' ∧ ¬ (u' = u ∧ c' = c) ∨ m = n ∧ u' = u ∧ c' = true) :
    Tied g (upper s i l st ns) (noting t i l N t.next) lk' :=
  h.touch hγ hs (u := u) (c := true) own lks (fun _ _ _ q x => q (h.apart _ _ _ _ _ _ _ _ x was).1) le_rfl fun m u' c' x =>
    (refs m u' c' x).imp (fun o => ⟨o.1, fun q => o.2 (h.apart _ _ _ _ _ _ _ _ (q ▸ o.1) was).2⟩)
      fun o => ⟨o.1, h.below _ _ _ _ _ was, o.2⟩
omit hγ hs in
theorem Tied.others {n u c x} (was : Ref (t.noted (i, l)) n u c) (m u' c') (r : Ref (t.noted (i, l)) m u' c')
    (q : ¬ (u' = u ∧ c' = c)) : (update lk (i, n, 0) x (i, m, 0)).other = (lk (i, m, 0)).other := by
  refine congrArg _ (update_of_ne ?_ ..)
  rintro ⟨⟩; exact q (h.apart _ _ _ _ _ _ _ _ r was).2
theorem moves_reveal (free u S cms sum ctx msg) : Moves C' g s t lk i l free (.reveal u S cms sum ctx msg) := by
  intro F F' le
  have K := h.kept hγ hs l
  have stay := le (none, []) _ _ _ (h.still (ns := []) hγ hs K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) le_rfl)
  rw [up_some C' hγ hs]
  rcases e : (s.links (i, l)).committed u with _ | ⟨v, S', hds⟩
  · rw [upper_reveal_none _ _ _ _ e, avg_pure]
    simp only [request, (K.uncommitted u).1 e, mean_pure]; exact stay
  obtain ⟨n, salt, r, x, o, rfl⟩ := K.committed u v S' hds e
  have was : Ref (t.noted (i, l)) n u false := ⟨_, _, x⟩
  rw [upper_reveal _ _ _ _ e, avg_pure]
  simp only [request, x]
  by_cases c : S' = S ∧ i ∈ S.1 ∧ ctx.length < 256
  swap
  · rw [if_neg c, if_neg c, mean_pure]; exact stay
  rw [if_pos c, if_pos c, mean_bind, low_some C' hγ hs lk l (s.links (i, l)), lower_reveal _ _ _ _ o _ _ _ _ _ _ c.2, avg_pure]
  have gone {x'} : Kept (asksUp g i k) γ ⟨i, s.ks i, E⟩ { s.links (i, l) with committed := update (s.links (i, l)).committed u none }
      { t.noted (i, l) with committed := update (t.noted (i, l)).committed u none } fun m => update lk (i, n, 0) x' (i, m, 0) :=
    K.commit K.offered ⟨rfl, rfl, rfl, rfl⟩ (h.others was) (by simp) nofun
  have lose {m u'} (y : Ref { t.noted (i, l) with committed := update (t.noted (i, l)).committed u none } m u' false) :
      Ref (t.noted (i, l)) m u' false ∧ ¬ (u' = u ∧ false = false) := by
    obtain ⟨a, b, y⟩ := y
    by_cases q : u' = u
    · subst q; simp at y
    · exact ⟨⟨a, b, (update_of_ne q ..).symm.trans y⟩, fun w => q w.1⟩
  dsimp only
  split_ifs with d
  swap
  · simp only [mean_pure]
    refine le _ _ _ _ (h.move hγ hs was gone (fun y q => update_of_ne q ..) fun m u' c' y => .inl ?_)
    cases c'
    exacts [lose y, ⟨y, fun w => nomatch w.2⟩]
  simp only [mean_bind, low_tags, avg_pure, mean_pure, h.keys i E k hs]
  refine le _ _ _ _ (h.move hγ hs was (gone.reveal K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ _ _ => rfl) (by simp) ?_)
    (fun y q => update_of_ne q ..) fun m u' c' y => ?_)
  · rintro _ _ ⟨⟩; exact ⟨n, _, rfl, by simp only [update_self], rfl⟩
  · cases c' with
    | false => exact .inl (lose y)
    | true =>
      obtain ⟨a, b, y⟩ := y
      by_cases q : u' = u
      · subst q
        simp only [update_self] at y
        cases y; exact .inr ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨⟨a, b, (update_of_ne q ..).symm.trans y⟩, fun w => q w.1⟩
theorem moves_sign (free u sd tg) : Moves C' g s t lk i l free (.sign u sd tg) := by
  intro F F' le
  have K := h.kept hγ hs l
  rw [up_some C' hγ hs]
  rcases e : (s.links (i, l)).revealed u with _ | ⟨v, c⟩
  · rw [upper_sign_none _ _ _ _ e, avg_pure]
    simp only [request, (K.unrevealed u).1 e, mean_pure]
    exact le (none, []) _ _ _ (h.still (ns := []) hγ hs K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) le_rfl)
  obtain ⟨n, z, x, o, rfl⟩ := K.revealed u v c e
  have was : Ref (t.noted (i, l)) n u true := ⟨_, _, x⟩
  have lose (m u' c') (y : Ref { t.noted (i, l) with revealed := update (t.noted (i, l)).revealed u none } m u' c') :
      Ref (t.noted (i, l)) m u' c' ∧ ¬ (u' = u ∧ c' = true) ∨ m = n ∧ u' = u ∧ c' = true := by
    cases c' with
    | false => exact .inl ⟨y, fun w => nomatch w.2⟩
    | true =>
      obtain ⟨a, b, y⟩ := y
      by_cases q : u' = u
      · subst q; simp at y
      · exact .inl ⟨⟨a, b, (update_of_ne q ..).symm.trans y⟩, fun w => q w.1⟩
  rw [upper_sign _ _ _ _ e, avg_pure]
  simp only [request, x, mean_bind, low_tags, avg_pure, h.keys i E k hs]
  split_ifs with d
  · rw [mean_map, low_some C' hγ hs lk l (s.links (i, l)), lower_sign _ _ _ _ o, avg_pure]
    exact le _ _ _ _ (h.move hγ hs was (K.reveal K.offered ⟨rfl, rfl, rfl, rfl⟩ (h.others was) (by simp) nofun)
      (fun y q => update_of_ne q ..) lose)
  · rw [mean_pure]
    exact le (none, []) _ _ _ (h.move (ns := []) hγ hs was
      (K.reveal K.offered ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ _ _ => rfl) (by simp) nofun) (fun _ _ => rfl) lose)
omit hγ hs in
theorem moves (free y) : Moves C' g s t lk i l free y := by
  rcases hγ : s.group with _ | γ
  · exact moves_none h (.inl hγ) free y
  rcases hs : s.shares i with _ | ⟨E, k⟩
  · exact moves_none h (.inr hs) free y
  cases y
  exacts [moves_offer h hγ hs _, moves_commit h hγ hs _ _ _ _ _, moves_reveal h hγ hs _ _ _ _ _ _ _,
    moves_sign h hγ hs _ _ _ _]
end Rime.BoundSessions.Loosen
