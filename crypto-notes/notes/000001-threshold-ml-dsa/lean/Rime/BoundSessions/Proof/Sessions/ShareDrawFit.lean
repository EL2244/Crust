import Rime.BoundSessions.Proof.Sessions.ShareDrawBase
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Draw
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} (g : Fix ρ W) (G : Group (Gs ρ W))
abbrev Place (ρ : Row) := Fin ρ.n × ℕ × ℕ
abbrev Salt (ρ : Row) (W : World ρ.n) := Masked.Stamp ρ W × Seed
def tauAt (i : Fin ρ.n) (u : Dig) (salt : Salt ρ W) : Dig := g (.s (.token G.gid i u salt))
def Holds (T : Own ρ) (i : Fin ρ.n) (u : Dig) (salt : Salt ρ W) (a : Tok ρ) : Prop :=
  (∀ j, ∃ X, T (i, .nonce (g (.s (.nonce (tauAt g G i u salt) j)))) = some X ∧ gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some (a.x j)) ∧
  T (i, .sd (tauAt g G i u salt)) = some a.sd ∧ a.cm = (g (.s (.commit G.gid i a.sd))).1
structure Fit (used : Fin ρ.n → Dig → Salt ρ W → Prop) (spent : Dig → Salt ρ W → Prop) (L : Place ρ → Masked.Link ρ W)
    (L' : Place ρ → Link ρ W) (s : LS ρ W) : Prop where
  offer : ∀ x, (L' x).offer = (L x).offer
  none : ∀ x, (L x).other = none → (L' x).other = none
  live : ∀ x u salt c, (L x).other = some ((u, salt), c) → used x.1 u salt ∧
    (∀ x' c', (L x').other = some ((u, salt), c') → x' = x) ∧
    ∃ a, (L' x).other = some ((u, a), c) ∧ Holds g G s.2 x.1 u salt a
  gone : ∀ u salt, spent u salt → (∃ i, used i u salt) ∧ ∀ x c, (L x).other ≠ some ((u, salt), c)
  took : ∀ i u salt, used i u salt → (∃ d, (.handle salt.2, d) ∈ s.1) ∧ (.token G.gid i u salt, tauAt g G i u salt) ∈ s.1
  nonce : ∀ i lab, (s.2 (i, .nonce lab)).isSome → ∃ u salt j, used i u salt ∧ (.nonce (tauAt g G i u salt) j, lab) ∈ s.1
  sd : ∀ i d, (s.2 (i, .sd d)).isSome → ∃ u salt, used i u salt ∧ d = tauAt g G i u salt
  coins : ∀ i lab, (s.2 (i, .coins lab)).isSome →
    ∃ u salt X j, used i u salt ∧ spent u salt ∧ (.coin (tauAt g G i u salt) X j, lab) ∈ s.1
variable {g G} {used : Fin ρ.n → Dig → Salt ρ W → Prop} {spent : Dig → Salt ρ W → Prop} {L : Place ρ → Masked.Link ρ W}
  {L' : Place ρ → Link ρ W} {s s' : LS ρ W}
theorem Holds.grow {i u salt a} (h : Holds g G s.2 i u salt a) (gr : Grow s s') : Holds g G s'.2 i u salt a :=
  ⟨fun j => let ⟨X, e, e'⟩ := h.1 j; ⟨X, gr.2 _ _ e, e'⟩, gr.2 _ _ h.2.1, h.2.2⟩
theorem Fit.grow (h : Fit g G used spent L L' s) (gr : Grow s s') (new : ∀ z, (s'.2 z).isSome → (s.2 z).isSome ∨
    (∃ u salt j lab, z.2 = .nonce lab ∧ used z.1 u salt ∧ (.nonce (tauAt g G z.1 u salt) j, lab) ∈ s'.1) ∨
    (∃ u salt, z.2 = .sd (tauAt g G z.1 u salt) ∧ used z.1 u salt) ∨
    ∃ u salt X j lab, z.2 = .coins lab ∧ used z.1 u salt ∧ spent u salt ∧ (.coin (tauAt g G z.1 u salt) X j, lab) ∈ s'.1) :
    Fit g G used spent L L' s' where
  offer := h.offer
  none := h.none
  live x u salt c e := let ⟨a, b, t, c, d⟩ := h.live x u salt c e; ⟨a, b, t, c, d.grow gr⟩
  gone := h.gone
  took i u salt e := let ⟨⟨d, m⟩, b⟩ := h.took i u salt e; ⟨⟨d, gr.mem m⟩, gr.mem b⟩
  nonce i lab e := by
    rcases new _ e with o | ⟨u, salt, j, _, ⟨⟩, n⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩
    · obtain ⟨u, salt, j, a, b⟩ := h.nonce i lab o; exact ⟨u, salt, j, a, gr.mem b⟩
    · exact ⟨u, salt, j, n⟩
  sd i d e := by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨u, salt, n, m⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩
    · exact h.sd i d o
    · exact ⟨u, salt, m, Use.sd.inj n⟩
  coins i lab e := by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨u, salt, X, j, _, ⟨⟩, n⟩
    · obtain ⟨u, salt, X, j, a, b, c⟩ := h.coins i lab o; exact ⟨u, salt, X, j, a, b, gr.mem c⟩
    · exact ⟨u, salt, X, j, n⟩
theorem Fit.same (h : Fit g G used spent L L' s) (gr : Grow s s') (e : s'.2 = s.2) : Fit g G used spent L L' s' :=
  h.grow gr fun _ m => .inl (e ▸ m)
theorem Fit.other (h : Fit g G used spent L L' s) (x : Place ρ) (o : Option ((Dig × Salt ρ W) × Option (Session ρ W)))
    (o' : Option ((Dig × Tok ρ) × Option (Session ρ W))) (hn : o = .none → o' = .none)
    (hl : ∀ u salt c, o = some ((u, salt), c) → used x.1 u salt ∧ ¬ spent u salt ∧
      (∀ x' c', (L x').other = some ((u, salt), c') → x' = x) ∧ ∃ a, o' = some ((u, a), c) ∧ Holds g G s.2 x.1 u salt a) :
    Fit g G used spent (update L x ⟨(L x).offer, o⟩) (update L' x ⟨(L' x).offer, o'⟩) s := { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by by_cases e : y = x <;> simp only [e, update_self, update_of_ne, ne_eq, not_false_eq_true]; exacts [hn, h.none y]
  live := fun y u salt c => by
    by_cases e : y = x
    · subst e; simp only [update_self]; intro m
      obtain ⟨a, -, b, d⟩ := hl u salt c m
      refine ⟨a, fun x' c' m' => ?_, d⟩
      by_contra ne; rw [update_of_ne ne] at m'; exact ne (b x' c' m')
    · simp only [update_of_ne e]; intro m
      obtain ⟨a, b, d⟩ := h.live y u salt c m
      refine ⟨a, fun x' c' m' => ?_, d⟩
      by_cases e' : x' = x
      · subst e'; rw [update_self] at m'; exact ((hl u salt c' m').2.2.1 y c m).symm
      · rw [update_of_ne e'] at m'; exact b x' c' m'
  gone := fun u salt m => ⟨(h.gone u salt m).1, fun y c => by
    by_cases e : y = x
    · subst e; rw [update_self]; exact fun n => (hl u salt c n).2.1 m
    · rw [update_of_ne e]; exact (h.gone u salt m).2 y c⟩ }
theorem Fit.drop (h : Fit g G used spent L L' s) (x : Place ρ) :
    Fit g G used spent (update L x ⟨(L x).offer, .none⟩) (update L' x ⟨(L' x).offer, .none⟩) s :=
  h.other x _ _ (fun _ => rfl) fun _ _ _ e => nomatch e
theorem Fit.offers (h : Fit g G used spent L L' s) (x : Place ρ) (o : Option Dig) :
    Fit g G used spent (update L x ⟨o, (L x).other⟩) (update L' x ⟨o, (L' x).other⟩) s :=
  have e (z) : (update L x ⟨o, (L x).other⟩ z).other = (L z).other := by by_cases e : z = x <;> simp [e]
  have e' (z) : (update L' x ⟨o, (L' x).other⟩ z).other = (L' z).other := by by_cases e : z = x <;> simp [e]
  { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by rw [e, e']; exact h.none y
  live := fun y u salt c => by simp only [e, e']; exact h.live y u salt c
  gone := fun u salt m => by simp only [e]; exact h.gone u salt m }
theorem Fit.fresh (h : Fit g G used spent L L' s) (x : Place ρ) {r u} :
    Fit g G used spent (update L x ⟨some u, (L x).other⟩) (update L' x ⟨some u, (L' x).other⟩) ((.handle r, u) :: s.1, s.2) :=
  (h.same (s' := ((.handle r, u) :: s.1, s.2)) ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl).offers x _
theorem Fit.unused (h : Fit g G used spent L L' s) {r d} (a : Calls.Apart ((.handle r, d) :: s.1)) (i u) (stamp : Masked.Stamp ρ W) :
    ¬ used i u (stamp, r) := fun us => by
  obtain ⟨⟨d', m⟩, -⟩ := h.took i u (stamp, r) us
  have n := a.2
  rw [List.filterMap_cons, List.nodup_cons] at n
  exact n.1 (List.mem_filterMap.2 ⟨_, m, rfl⟩)
theorem Fit.take (h : Fit g G used spent L L' s) (i : Fin ρ.n) {u salt} (m : (.token G.gid i u salt, tauAt g G i u salt) ∈ s.1)
    (hr : ∃ d, (.handle salt.2, d) ∈ s.1) :
    Fit g G (fun i' v t => used i' v t ∨ i' = i ∧ u = v ∧ salt = t) spent L L' s :=
  { h with
  live := fun y v t c n => let ⟨a, b⟩ := h.live y v t c n; ⟨.inl a, b⟩
  gone := fun v t n => let ⟨⟨i, a⟩, b⟩ := h.gone v t n; ⟨⟨i, .inl a⟩, b⟩
  took := by
    rintro i' v t (o | ⟨rfl, rfl, rfl⟩)
    · exact h.took i' v t o
    · exact ⟨hr, m⟩
  nonce := fun i lab n => let ⟨v, t, j, a, b⟩ := h.nonce i lab n; ⟨v, t, j, .inl a, b⟩
  sd := fun i d n => let ⟨v, t, a, b⟩ := h.sd i d n; ⟨v, t, .inl a, b⟩
  coins := fun i lab n => let ⟨v, t, X, j, a, b⟩ := h.coins i lab n; ⟨v, t, X, j, .inl a, b⟩ }
theorem Fit.spend (h : Fit g G used spent L L' s) {i u salt} (a : used i u salt) (b : ∀ x c, (L x).other ≠ some ((u, salt), c)) :
    Fit g G used (fun v t => spent v t ∨ v = u ∧ t = salt) L L' s := { h with
  gone := by
    rintro v t (o | ⟨rfl, rfl⟩)
    · exact h.gone v t o
    · exact ⟨⟨i, a⟩, b⟩
  coins := fun i lab n => let ⟨v, t, X, j, a, b, c⟩ := h.coins i lab n; ⟨v, t, X, j, a, .inl b, c⟩ }
theorem tau_inj {K : Calls ρ W} (a : Calls.Apart K) {i u salt u' salt'} (m : (.token G.gid i u salt, tauAt g G i u salt) ∈ K)
    (m' : (.token G.gid i u' salt', tauAt g G i u' salt') ∈ K) (e : tauAt g G i u salt = tauAt g G i u' salt') :
    u = u' ∧ salt = salt' :=
  let q := Point.token.inj (a.1 _ m _ m' e); ⟨q.2.2.1, q.2.2.2⟩

variable (i : Fin ρ.n) (pt : Fin ρ.K → Pt ρ W) (lab : Fin ρ.K → Dig) (c : Dig → Use)
def New (s₀ : LS ρ W) (m : ℕ) (s : LS ρ W) : Prop := Grow s₀ s ∧
  ∀ z, (s.2 z).isSome → (s₀.2 z).isSome ∨ ∃ j : Fin ρ.K, j < m ∧ z = (i, c (lab j)) ∧ (pt j, lab j) ∈ s.1
variable {i pt lab c} {s₀ : LS ρ W} {m : ℕ}
theorem New.start : New i pt lab c s 0 s := ⟨.refl _, fun _ h => .inl h⟩
theorem New.pass (h : New i pt lab c s₀ m s) (gr : Grow s s') (e : s'.2 = s.2) : New i pt lab c s₀ (m + 1) s' :=
  ⟨h.1.trans gr, fun z n => (h.2 z (e ▸ n)).imp_right fun ⟨j, a, b, d⟩ => ⟨j, by omega, b, gr.mem d⟩⟩
theorem New.empty {j : Fin ρ.K} (h : New i pt lab c s₀ j s) (hp : Injective pt) (hc : Injective c)
    (a : Calls.Apart ((pt j, lab j) :: s.1)) (old : ¬ (s₀.2 (i, c (lab j))).isSome) : s.2 (i, c (lab j)) = none := by
  by_contra n
  rcases h.2 _ (Option.isSome_iff_ne_none.2 n) with o | ⟨j', l, e, m⟩
  · exact old o
  · have := hp (a.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ m) (hc (Prod.mk.inj e).2))
    omega
theorem New.draw {j : Fin ρ.K} (h : New i pt lab c s₀ j s) (n : s.2 (i, c (lab j)) = none) (v) :
    New i pt lab c s₀ (j + 1) ((pt j, lab j) :: s.1, update s.2 (i, c (lab j)) (some v)) := by
  refine ⟨h.1.trans ⟨List.suffix_cons _ _, fun z w e => ?_⟩, fun z e => ?_⟩
  · have : z ≠ (i, c (lab j)) := fun q => by subst q; rw [n] at e; cases e
    exact (update_of_ne this _ _).trans e
  · by_cases q : z = (i, c (lab j))
    · exact .inr ⟨j, by omega, q, List.mem_cons_self⟩
    · exact (h.2 z (by simpa only [update_of_ne q] using e)).imp_right fun ⟨j', a, b, d⟩ => ⟨j', by omega, b, List.mem_cons_of_mem _ d⟩
end Rime.BoundSessions.Share.Draw
