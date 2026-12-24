import Rime.Mldsa87.Proof.Stamped.DrawBase
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Batch Token)
variable {ρ : Row} {W : World ρ.n}
abbrev Place (ρ : Row) := Fin ρ.n × ℕ × ℕ
def Match (b : Token ρ W) (a : Tok ρ W) : Prop := a.u = b.u ∧ a.S = b.S ∧ a.body = b.body ∧ a.sd = b.sd ∧ a.cm = b.cm
structure Fit (used : Dig → Dig → Prop) (spent : Dig → Prop) (L : Place ρ → Stamped.Link ρ W) (L' : Place ρ → Link ρ W)
    (s : LS ρ W) : Prop where
  offer : ∀ x, (L' x).offer = (L x).offer
  none : ∀ x, (L x).other = none → (L' x).other = none
  live : ∀ x b c, (L x).other = some (b, c) → used b.u b.tau ∧ ¬ spent b.tau ∧
    (∀ x' b' c', (L x').other = some (b', c') → b'.tau = b.tau → x' = x) ∧ ∃ a, (L' x).other = some (a, c) ∧ Match b a
  offered : ∀ x u, (L x).offer = some u → (∃ r, (.handle r, u) ∈ s.1) ∧ (∀ τ, ¬ used u τ) ∧ ∀ x', (L x').offer = some u → x' = x
  gone : ∀ τ, spent τ → ∃ u, used u τ
  took : ∀ u τ, used u τ → (∃ r, (.handle r, u) ∈ s.1) ∧ ∃ gid i salt S, (.token gid i u salt S, τ) ∈ s.1
  nonce : ∀ i lab, (s.2 (i, .nonce lab)).isSome → ∃ u τ j, used u τ ∧ (.nonce τ j, lab) ∈ s.1
  seed : ∀ i τ, (s.2 (i, .seed τ)).isSome → ∃ u, used u τ
  abort : ∀ i τ, (s.2 (i, .abort τ)).isSome → spent τ
  coins : ∀ i lab, (s.2 (i, .coins lab)).isSome → ∃ τ X j, spent τ ∧ (.coin τ X j, lab) ∈ s.1
variable {used : Dig → Dig → Prop} {spent : Dig → Prop} {L : Place ρ → Stamped.Link ρ W} {L' : Place ρ → Link ρ W} {s s' : LS ρ W}
theorem Fit.grow (h : Fit used spent L L' s) (gr : Grow s s') (new : ∀ z, (s'.2 z).isSome → (s.2 z).isSome ∨
    (∃ u τ j lab, z.2 = .nonce lab ∧ used u τ ∧ (.nonce τ j, lab) ∈ s'.1) ∨ (∃ u τ, z.2 = .seed τ ∧ used u τ) ∨
    (∃ τ, z.2 = .abort τ ∧ spent τ) ∨ ∃ τ X j lab, z.2 = .coins lab ∧ spent τ ∧ (.coin τ X j, lab) ∈ s'.1) :
    Fit used spent L L' s' := { h with
  offered := fun x u e => let ⟨⟨r, m⟩, b⟩ := h.offered x u e; ⟨⟨r, gr.mem m⟩, b⟩
  took := fun u τ e => let ⟨⟨r, m⟩, a, b, c, d, m'⟩ := h.took u τ e; ⟨⟨r, gr.mem m⟩, a, b, c, d, gr.mem m'⟩
  nonce := fun i lab e => by
    rcases new _ e with o | ⟨u, τ, j, _, ⟨⟩, n⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, _, _, ⟨⟩, _⟩
    · obtain ⟨u, τ, j, a, b⟩ := h.nonce i lab o; exact ⟨u, τ, j, a, gr.mem b⟩
    · exact ⟨u, τ, j, n⟩
  seed := fun i d e => by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨u, _, ⟨⟩, m⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, _, _, ⟨⟩, _⟩
    exacts [h.seed i d o, ⟨u, m⟩]
  abort := fun i d e => by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, m⟩ | ⟨_, _, _, _, ⟨⟩, _⟩
    exacts [h.abort i d o, m]
  coins := fun i lab e => by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨τ, X, j, _, ⟨⟩, n⟩
    · obtain ⟨τ, X, j, a, b⟩ := h.coins i lab o; exact ⟨τ, X, j, a, gr.mem b⟩
    · exact ⟨τ, X, j, n⟩ }
theorem Fit.same (h : Fit used spent L L' s) (gr : Grow s s') (e : s'.2 = s.2) : Fit used spent L L' s' :=
  h.grow gr fun _ m => .inl (e ▸ m)
theorem Fit.other (h : Fit used spent L L' s) (x : Place ρ) (o : Option (Token ρ W × Option (Batch ρ)))
    (o' : Option (Tok ρ W × Option (Batch ρ))) (hn : o = .none → o' = .none)
    (hl : ∀ b c, o = some (b, c) → used b.u b.tau ∧ ¬ spent b.tau ∧
      (∀ x' b' c', (L x').other = some (b', c') → b'.tau = b.tau → x' = x) ∧ ∃ a, o' = some (a, c) ∧ Match b a) :
    Fit used spent (update L x ⟨(L x).offer, o⟩) (update L' x ⟨(L' x).offer, o'⟩) s := { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by by_cases e : y = x <;> simp only [e, update_self, update_of_ne, ne_eq, not_false_eq_true]; exacts [hn, h.none y]
  live := fun y b c => by
    by_cases e : y = x
    · subst e; simp only [update_self]; intro m
      obtain ⟨a, a', n, d⟩ := hl b c m
      refine ⟨a, a', fun x' b' c' m' t => ?_, d⟩
      by_contra ne; rw [update_of_ne ne] at m'; exact ne (n x' b' c' m' t)
    · simp only [update_of_ne e]; intro m
      obtain ⟨a, a', n, d⟩ := h.live y b c m
      refine ⟨a, a', fun x' b' c' m' t => ?_, d⟩
      by_cases e' : x' = x
      · subst e'; rw [update_self] at m'; exact ((hl b' c' m').2.2.1 y b c m t.symm).symm
      · rw [update_of_ne e'] at m'; exact n x' b' c' m' t
  offered := fun y u m => by
    have q : ∀ z, (update L x ⟨(L x).offer, o⟩ z).offer = (L z).offer := fun z => by by_cases e : z = x <;> simp [e]
    simp only [q] at m ⊢; exact h.offered y u m }
theorem Fit.drop (h : Fit used spent L L' s) (x : Place ρ) :
    Fit used spent (update L x ⟨(L x).offer, .none⟩) (update L' x ⟨(L' x).offer, .none⟩) s :=
  h.other x _ _ (fun _ => rfl) fun _ _ e => nomatch e
theorem Fit.offers (h : Fit used spent L L' s) (x : Place ρ) (o : Option Dig)
    (ho : ∀ u, o = some u → (∃ r, (.handle r, u) ∈ s.1) ∧ (∀ τ, ¬ used u τ) ∧ ∀ x', (L x').offer ≠ some u) :
    Fit used spent (update L x ⟨o, (L x).other⟩) (update L' x ⟨o, (L' x).other⟩) s :=
  have e (z) : (update L x ⟨o, (L x).other⟩ z).other = (L z).other := by by_cases e : z = x <;> simp [e]
  have e' (z) : (update L' x ⟨o, (L' x).other⟩ z).other = (L' z).other := by by_cases e : z = x <;> simp [e]
  { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by rw [e, e']; exact h.none y
  live := fun y b c => by simp only [e, e']; exact h.live y b c
  offered := fun y u => by
    by_cases c : y = x
    · subst c; simp only [update_self]; intro m
      obtain ⟨a, b, d⟩ := ho u m
      refine ⟨a, b, fun x' m' => ?_⟩
      by_contra ne; rw [update_of_ne ne] at m'; exact d x' m'
    · simp only [update_of_ne c]; intro m
      obtain ⟨a, b, d⟩ := h.offered y u m
      refine ⟨a, b, fun x' m' => ?_⟩
      by_cases c' : x' = x
      · subst c'; rw [update_self] at m'; exact ((ho u m').2.2 y m).elim
      · rw [update_of_ne c'] at m'; exact d x' m' }
theorem Fit.fresh (h : Fit used spent L L' s) (x : Place ρ) {r u} (a : Calls.Apart ((.handle r, u) :: s.1)) :
    Fit used spent (update L x ⟨some u, (L x).other⟩) (update L' x ⟨some u, (L' x).other⟩) ((.handle r, u) :: s.1, s.2) := by
  have new : ∀ r', (Point.handle r', u) ∉ s.1 := fun r' m => by
    have e := a.1 _ (List.mem_cons_of_mem _ m) _ List.mem_cons_self rfl
    have n := a.2
    rw [List.filterMap_cons, List.nodup_cons] at n
    exact n.1 (List.mem_filterMap.2 ⟨_, m, congrArg some (Point.handle.inj e)⟩)
  refine (h.same (s' := ((.handle r, u) :: s.1, s.2)) ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl).offers x _ ?_
  rintro _ ⟨⟩
  exact ⟨⟨r, List.mem_cons_self⟩, fun τ m => let ⟨r', m'⟩ := (h.took u τ m).1; new r' m',
    fun x' m => let ⟨r', m'⟩ := (h.offered x' u m).1; new r' m'⟩
theorem Fit.newTau (h : Fit used spent L L' s) (a : Calls.Apart s.1) {x u τ gid i salt S} (e : (L x).offer = some u)
    (m : (.token gid i u salt S, τ) ∈ s.1) (u') : ¬ used u' τ := fun o => by
  obtain ⟨-, _, _, _, _, m'⟩ := h.took u' τ o
  obtain rfl := (Point.token.inj (a.1 _ m _ m' rfl)).2.2.1
  exact (h.offered x u e).2.1 τ o
theorem Fit.take (h : Fit used spent L L' s) (x : Place ρ) {u τ gid i salt S} (e : (L x).offer = some u)
    (m : (.token gid i u salt S, τ) ∈ s.1) : Fit (fun v t => used v t ∨ v = u ∧ t = τ) spent (update L x ⟨.none, (L x).other⟩)
      (update L' x ⟨.none, (L' x).other⟩) s :=
  have h' := h.offers x .none fun _ e => nomatch e
  { h' with
  live := fun y b c n => let ⟨a, b⟩ := h'.live y b c n; ⟨.inl a, b⟩
  offered := fun y v n => by
    obtain ⟨a, b, c⟩ := h'.offered y v n
    refine ⟨a, fun t => ?_, c⟩
    rintro (o | ⟨rfl, -⟩)
    · exact b t o
    · by_cases q : y = x
      · subst q; simp at n
      · rw [update_of_ne q] at n; exact q ((h.offered x v e).2.2 y n)
  gone := fun v n => let ⟨t, a⟩ := h'.gone v n; ⟨t, .inl a⟩
  took := by
    rintro v t (o | ⟨rfl, rfl⟩)
    · exact h.took v t o
    · exact ⟨(h.offered x v e).1, _, _, _, _, m⟩
  nonce := fun i lab n => let ⟨v, t, j, a, b⟩ := h.nonce i lab n; ⟨v, t, j, .inl a, b⟩
  seed := fun i d n => let ⟨v, a⟩ := h.seed i d n; ⟨v, .inl a⟩ }
theorem Fit.spend (h : Fit used spent L L' s) {x b c} (e : (L x).other = some (b, c)) :
    Fit used (fun v => spent v ∨ v = b.tau) (update L x ⟨(L x).offer, .none⟩) (update L' x ⟨(L' x).offer, .none⟩) s :=
  have h' := h.drop x
  { h' with
  live := fun y b' c' n => by
    obtain ⟨a, a', d⟩ := h'.live y b' c' n
    refine ⟨a, fun o => o.elim a' fun t => ?_, d⟩
    by_cases q : y = x
    · subst q; simp at n
    · rw [update_of_ne q] at n; exact q ((h.live x b c e).2.2.1 y b' c' n t)
  gone := by
    rintro v (o | rfl)
    exacts [h.gone v o, ⟨_, (h.live x b c e).1⟩]
  abort := fun i d n => .inl (h.abort i d n)
  coins := fun i lab n => let ⟨t, X, j, a, b⟩ := h.coins i lab n; ⟨t, X, j, .inl a, b⟩ }

variable {n : ℕ} (i : Fin ρ.n) (pt : Fin n → Pt ρ W) (lab : Fin n → Dig) (c : Dig → Use)
def New (s₀ : LS ρ W) (m : ℕ) (s : LS ρ W) : Prop := Grow s₀ s ∧
  ∀ z, (s.2 z).isSome → (s₀.2 z).isSome ∨ ∃ j : Fin n, j < m ∧ z = (i, c (lab j)) ∧ (pt j, lab j) ∈ s.1
variable {i pt lab c} {s₀ : LS ρ W} {m : ℕ}
theorem New.start : New i pt lab c s 0 s := ⟨.refl _, fun _ h => .inl h⟩
theorem New.pass (h : New i pt lab c s₀ m s) (gr : Grow s s') (e : s'.2 = s.2) : New i pt lab c s₀ (m + 1) s' :=
  ⟨h.1.trans gr, fun z n => (h.2 z (e ▸ n)).imp_right fun ⟨j, a, b, d⟩ => ⟨j, by omega, b, gr.mem d⟩⟩
theorem New.empty {j : Fin n} (h : New i pt lab c s₀ j s) (hp : Injective pt) (hc : Injective c)
    (a : Calls.Apart ((pt j, lab j) :: s.1)) (old : ¬ (s₀.2 (i, c (lab j))).isSome) : s.2 (i, c (lab j)) = none := by
  by_contra n
  rcases h.2 _ (Option.isSome_iff_ne_none.2 n) with o | ⟨j', l, e, m⟩
  · exact old o
  · have := hp (a.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ m) (hc (Prod.mk.inj e).2))
    omega
theorem grow_update {z} (n : s.2 z = none) (v) {K} (h : s.1 <:+ K) : Grow s (K, update s.2 z (some v)) := ⟨h, fun z' w e => by
  have : z' ≠ z := fun q => by subst q; rw [n] at e; cases e
  exact (update_of_ne this _ _).trans e⟩
theorem New.draw {j : Fin n} (h : New i pt lab c s₀ j s) (n : s.2 (i, c (lab j)) = none) (v) :
    New i pt lab c s₀ (j + 1) ((pt j, lab j) :: s.1, update s.2 (i, c (lab j)) (some v)) := by
  refine ⟨h.1.trans (grow_update n v (List.suffix_cons _ _)), fun z e => ?_⟩
  by_cases q : z = (i, c (lab j))
  · exact .inr ⟨j, by omega, q, List.mem_cons_self⟩
  · exact (h.2 z (by simpa only [update_of_ne q] using e)).imp_right fun ⟨j', a, b, d⟩ => ⟨j', by omega, b, List.mem_cons_of_mem _ d⟩
end Rime.Mldsa87.Share.Draw
