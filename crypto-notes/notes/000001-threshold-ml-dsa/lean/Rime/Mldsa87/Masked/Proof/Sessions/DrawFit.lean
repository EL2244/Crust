import Rime.Mldsa87.Masked.Proof.Sessions.DrawBase
open Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Draw
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} (g : Fix ρ W) (G : Group (Gs ρ W))
abbrev Place (ρ : Row) := Fin ρ.n × ℕ × ℕ
def tauAt (i : Fin ρ.n) (u : Dig) (salt : Key) : Dig := g (.s (.token G.gid i u salt))
def Holds (T : Own ρ) (i : Fin ρ.n) (u : Dig) (salt : Key) (a : Tok ρ) : Prop :=
  (∀ j, ∃ X, T (i, .nonce (g (.s (.nonce (tauAt g G i u salt) j)))) = some X ∧ gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some (a.x j)) ∧
  T (i, .abort (tauAt g G i u salt)) = some a.sd ∧ a.cm = (g (.s (.commit G.gid i a.sd))).1
structure Fit (used : Fin ρ.n → Dig → Key → Prop) (spent : Dig → Prop) (L : Place ρ → Masked.Link ρ W) (L' : Place ρ → Link ρ W)
    (s : LS ρ W) : Prop where
  offer : ∀ x, (L' x).offer = (L x).offer
  none : ∀ x, (L x).other = none → (L' x).other = none
  live : ∀ x u salt c, (L x).other = some ((u, salt), c) → used x.1 u salt ∧
    (∀ x' salt' c', (L x').other = some ((u, salt'), c') → x' = x) ∧
    ∃ a, (L' x).other = some ((u, a), c) ∧ Holds g G s.2 x.1 u salt a
  offered : ∀ x u, (L x).offer = some u → (∃ r, (.handle r, u) ∈ s.1) ∧ (∀ i salt, ¬ used i u salt) ∧
    ∀ x', (L x').offer = some u → x' = x
  gone : ∀ u, spent u → (∃ i salt, used i u salt) ∧ ∀ x salt c, (L x).other ≠ some ((u, salt), c)
  took : ∀ i u salt, used i u salt → (∃ r, (.handle r, u) ∈ s.1) ∧ (.token G.gid i u salt, tauAt g G i u salt) ∈ s.1
  nonce : ∀ i lab, (s.2 (i, .nonce lab)).isSome → ∃ u salt j, used i u salt ∧ (.nonce (tauAt g G i u salt) j, lab) ∈ s.1
  sd : ∀ i d, (s.2 (i, .abort d)).isSome → ∃ u salt, used i u salt ∧ d = tauAt g G i u salt
  coins : ∀ i lab, (s.2 (i, .coins lab)).isSome →
    ∃ u salt X j, used i u salt ∧ spent u ∧ (.coin (tauAt g G i u salt) X j, lab) ∈ s.1
variable {g G} {used : Fin ρ.n → Dig → Key → Prop} {spent : Dig → Prop} {L : Place ρ → Masked.Link ρ W} {L' : Place ρ → Link ρ W}
  {s s' : LS ρ W}
theorem Holds.grow {i u salt a} (h : Holds g G s.2 i u salt a) (gr : Grow s s') : Holds g G s'.2 i u salt a :=
  ⟨fun j => let ⟨X, e, e'⟩ := h.1 j; ⟨X, gr.2 _ _ e, e'⟩, gr.2 _ _ h.2.1, h.2.2⟩
theorem Fit.grow (h : Fit g G used spent L L' s) (gr : Grow s s') (new : ∀ z, (s'.2 z).isSome → (s.2 z).isSome ∨
    (∃ u salt j lab, z.2 = .nonce lab ∧ used z.1 u salt ∧ (.nonce (tauAt g G z.1 u salt) j, lab) ∈ s'.1) ∨
    (∃ u salt, z.2 = .abort (tauAt g G z.1 u salt) ∧ used z.1 u salt) ∨
    ∃ u salt X j lab, z.2 = .coins lab ∧ used z.1 u salt ∧ spent u ∧ (.coin (tauAt g G z.1 u salt) X j, lab) ∈ s'.1) :
    Fit g G used spent L L' s' where
  offer := h.offer
  none := h.none
  live x u salt c e := let ⟨a, b, t, c, d⟩ := h.live x u salt c e; ⟨a, b, t, c, d.grow gr⟩
  offered x u e := let ⟨⟨r, m⟩, b⟩ := h.offered x u e; ⟨⟨r, gr.mem m⟩, b⟩
  gone := h.gone
  took i u salt e := let ⟨⟨r, m⟩, b⟩ := h.took i u salt e; ⟨⟨r, gr.mem m⟩, gr.mem b⟩
  nonce i lab e := by
    rcases new _ e with o | ⟨u, salt, j, _, ⟨⟩, n⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩
    · obtain ⟨u, salt, j, a, b⟩ := h.nonce i lab o; exact ⟨u, salt, j, a, gr.mem b⟩
    · exact ⟨u, salt, j, n⟩
  sd i d e := by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨u, salt, n, m⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩
    · exact h.sd i d o
    · exact ⟨u, salt, m, Use.abort.inj n⟩
  coins i lab e := by
    rcases new _ e with o | ⟨_, _, _, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨u, salt, X, j, _, ⟨⟩, n⟩
    · obtain ⟨u, salt, X, j, a, b, c⟩ := h.coins i lab o; exact ⟨u, salt, X, j, a, b, gr.mem c⟩
    · exact ⟨u, salt, X, j, n⟩
theorem Fit.same (h : Fit g G used spent L L' s) (gr : Grow s s') (e : s'.2 = s.2) : Fit g G used spent L L' s' :=
  h.grow gr fun _ m => .inl (e ▸ m)
theorem Fit.other (h : Fit g G used spent L L' s) (x : Place ρ) (o : Option ((Dig × Key) × Option (Session ρ W)))
    (o' : Option ((Dig × Tok ρ) × Option (Session ρ W))) (hn : o = .none → o' = .none)
    (hl : ∀ u salt c, o = some ((u, salt), c) → used x.1 u salt ∧ ¬ spent u ∧
      (∀ x' salt' c', (L x').other = some ((u, salt'), c') → x' = x) ∧ ∃ a, o' = some ((u, a), c) ∧ Holds g G s.2 x.1 u salt a) :
    Fit g G used spent (update L x ⟨(L x).offer, o⟩) (update L' x ⟨(L' x).offer, o'⟩) s := { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by by_cases e : y = x <;> simp only [e, update_self, update_of_ne, ne_eq, not_false_eq_true]; exacts [hn, h.none y]
  live := fun y u salt c => by
    by_cases e : y = x
    · subst e; simp only [update_self]; intro m
      obtain ⟨a, -, b, d⟩ := hl u salt c m
      refine ⟨a, fun x' salt' c' m' => ?_, d⟩
      by_contra ne; rw [update_of_ne ne] at m'; exact ne (b x' salt' c' m')
    · simp only [update_of_ne e]; intro m
      obtain ⟨a, b, d⟩ := h.live y u salt c m
      refine ⟨a, fun x' salt' c' m' => ?_, d⟩
      by_cases e' : x' = x
      · subst e'; rw [update_self] at m'; exact ((hl u salt' c' m').2.2.1 y salt c m).symm
      · rw [update_of_ne e'] at m'; exact b x' salt' c' m'
  offered := fun y u m => by
    have q : ∀ z, (update L x ⟨(L x).offer, o⟩ z).offer = (L z).offer := fun z => by by_cases e : z = x <;> simp [e]
    simp only [q] at m ⊢; exact h.offered y u m
  gone := fun u m => ⟨(h.gone u m).1, fun y salt c => by
    by_cases e : y = x
    · subst e; rw [update_self]; exact fun n => (hl u salt c n).2.1 m
    · rw [update_of_ne e]; exact (h.gone u m).2 y salt c⟩ }
theorem Fit.drop (h : Fit g G used spent L L' s) (x : Place ρ) :
    Fit g G used spent (update L x ⟨(L x).offer, .none⟩) (update L' x ⟨(L' x).offer, .none⟩) s :=
  h.other x _ _ (fun _ => rfl) fun _ _ _ e => nomatch e
theorem Fit.offers (h : Fit g G used spent L L' s) (x : Place ρ) (o : Option Dig)
    (ho : ∀ u, o = some u → (∃ r, (.handle r, u) ∈ s.1) ∧ (∀ i salt, ¬ used i u salt) ∧ ∀ x', (L x').offer ≠ some u) :
    Fit g G used spent (update L x ⟨o, (L x).other⟩) (update L' x ⟨o, (L' x).other⟩) s :=
  have e (z) : (update L x ⟨o, (L x).other⟩ z).other = (L z).other := by by_cases e : z = x <;> simp [e]
  have e' (z) : (update L' x ⟨o, (L' x).other⟩ z).other = (L' z).other := by by_cases e : z = x <;> simp [e]
  { h with
  offer := fun y => by by_cases e : y = x <;> simp [e, h.offer]
  none := fun y => by rw [e, e']; exact h.none y
  live := fun y u salt c => by simp only [e, e']; exact h.live y u salt c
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
      · rw [update_of_ne c'] at m'; exact d x' m'
  gone := fun u m => by simp only [e]; exact h.gone u m }
theorem Fit.fresh (h : Fit g G used spent L L' s) (x : Place ρ) {r u} (a : Calls.Apart ((.handle r, u) :: s.1)) :
    Fit g G used spent (update L x ⟨some u, (L x).other⟩) (update L' x ⟨some u, (L' x).other⟩) ((.handle r, u) :: s.1, s.2) := by
  have new : ∀ r', (Point.handle r', u) ∉ s.1 := fun r' m => by
    have e := a.1 _ (List.mem_cons_of_mem _ m) _ List.mem_cons_self rfl
    have n := a.2
    rw [List.filterMap_cons, List.nodup_cons] at n
    exact n.1 (List.mem_filterMap.2 ⟨_, m, congrArg some (Point.handle.inj e)⟩)
  refine (h.same (s' := ((.handle r, u) :: s.1, s.2)) ⟨List.suffix_cons _ _, fun _ _ => id⟩ rfl).offers x _ ?_
  rintro _ ⟨⟩
  exact ⟨⟨r, List.mem_cons_self⟩, fun i salt m => let ⟨r', m'⟩ := (h.took i u salt m).1; new r' m',
    fun x' m => let ⟨r', m'⟩ := (h.offered x' u m).1; new r' m'⟩
theorem Fit.take (h : Fit g G used spent L L' s) (x : Place ρ) {u salt} (e : (L x).offer = some u)
    (m : (.token G.gid x.1 u salt, tauAt g G x.1 u salt) ∈ s.1) :
    Fit g G (fun i v t => used i v t ∨ i = x.1 ∧ u = v ∧ salt = t) spent (update L x ⟨.none, (L x).other⟩)
      (update L' x ⟨.none, (L' x).other⟩) s :=
  have h' := h.offers x .none fun _ e => nomatch e
  { h' with
  live := fun y v t c n => let ⟨a, b⟩ := h'.live y v t c n; ⟨.inl a, b⟩
  offered := fun y v n => by
    obtain ⟨a, b, c⟩ := h'.offered y v n
    refine ⟨a, fun i t => ?_, c⟩
    rintro (o | ⟨-, rfl, -⟩)
    · exact b i t o
    · by_cases q : y = x
      · subst q; simp at n
      · rw [update_of_ne q] at n; exact q ((h.offered x u e).2.2 y n)
  gone := fun v n => let ⟨⟨i, t, a⟩, b⟩ := h'.gone v n; ⟨⟨i, t, .inl a⟩, b⟩
  took := by
    rintro i v t (o | ⟨rfl, rfl, rfl⟩)
    · exact h.took i v t o
    · exact ⟨(h.offered x u e).1, m⟩
  nonce := fun i lab n => let ⟨v, t, j, a, b⟩ := h.nonce i lab n; ⟨v, t, j, .inl a, b⟩
  sd := fun i d n => let ⟨v, t, a, b⟩ := h.sd i d n; ⟨v, t, .inl a, b⟩
  coins := fun i lab n => let ⟨v, t, X, j, a, b⟩ := h.coins i lab n; ⟨v, t, X, j, .inl a, b⟩ }
theorem Fit.spend (h : Fit g G used spent L L' s) {i u salt} (a : used i u salt) (b : ∀ x t c, (L x).other ≠ some ((u, t), c)) :
    Fit g G used (fun v => spent v ∨ v = u) L L' s := { h with
  gone := by
    rintro v (o | rfl)
    · exact h.gone v o
    · exact ⟨⟨i, salt, a⟩, b⟩
  coins := fun i lab n => let ⟨v, t, X, j, a, b, c⟩ := h.coins i lab n; ⟨v, t, X, j, a, .inl b, c⟩ }
theorem tau_inj {K : Calls ρ W} (a : Calls.Apart K) {i u salt u' salt'} (m : (.token G.gid i u salt, tauAt g G i u salt) ∈ K)
    (m' : (.token G.gid i u' salt', tauAt g G i u' salt') ∈ K) (e : tauAt g G i u salt = tauAt g G i u' salt') : u = u' :=
  (Point.token.inj (a.1 _ m _ m' e)).2.2.1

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
end Rime.Mldsa87.MaskedForm.Share.Draw
