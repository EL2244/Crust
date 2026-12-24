import Rime.Proof.OpenSessions.Pad.Draw
import Rime.Proof.OpenSessions.Pad.Host
open Common.Hop
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Q τ α α' β β' : Type} {R : Q → Type} {w : (x : Q) → τ → PMF (R x × τ)}
def Walk (w : (x : Q) → τ → PMF (R x × τ)) (p : M ℓ W R α) (p' : M ℓ W R α') (I : α → α' → Prop) : Prop :=
  ∀ K t, Cpl w w (p K) t (p' K) t fun r t r' t' => r.2 = r'.2 ∧ t = t' ∧ I r.1 r'.1
variable {I : α → α' → Prop} {J : β → β' → Prop}
theorem Walk.pure {a : α} {a' : α'} (h : I a a') : Walk w (Pure.pure a : M ℓ W R α) (Pure.pure a') I := fun _ _ => Cpl.pure ⟨rfl, rfl, h⟩
theorem Walk.bind {p : M ℓ W R α} {p'} {f : α → M ℓ W R β} {f' : α' → M ℓ W R β'} (h : Walk w p p' I)
    (k : ∀ a a', I a a' → Walk w (f a) (f' a') J) : Walk w (p >>= f) (p' >>= f') J := fun K t =>
  Cpl.bind (f := fun r => f r.1 r.2) (f' := fun r => f' r.1 r.2) (h K t) fun ⟨a, K⟩ t ⟨a', _⟩ _ ⟨e, e', i⟩ => by
    cases e; cases e'; exact k a a' i K t
theorem Walk.same {p : M ℓ W R α} {f : α → M ℓ W R β} {f' : α → M ℓ W R β'} (k : ∀ a, Walk w (f a) (f' a) J) :
    Walk w (p >>= f) (p >>= f') J :=
  Walk.bind (I := Eq) (fun _ t => (Cpl.refl _ t).mono fun _ _ _ _ ⟨e, e'⟩ => ⟨e ▸ rfl, e', e ▸ rfl⟩) fun a _ e => e ▸ k a
theorem Walk.ite' {c : Prop} [Decidable c] {a b : M ℓ W R α} {a' b' : M ℓ W R α'} (h : Walk w a a' I) (k : Walk w b b' I) :
    Walk w (if c then a else b) (if c then a' else b') I := by split <;> assumption
variable {m : Sim ℓ W R} (hm : Shaped m) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (sh : Share (setting ℓ W))
def Like (i : Parties ℓ) (s s' : Link ℓ W) : Prop := s'.offer = s.offer ∧ (s.other = none ∧ s'.other = none ∨
  ∃ k k' c, s.other = some (k, c) ∧ s'.other = some (k', c) ∧ Alike C' i k k')
theorem shows_alike {k k'} (h : Alike C' sh.i k k') (pick) : shows (anew m) C' g sh k' pick = shows m C' g sh k pick := by
  obtain ⟨x, rfl, c | rfl⟩ := h
  · unfold shows; simp only [if_pos c]; rfl
  · rfl
include hm
theorem walk_offer {f : Off ℓ → M ℓ W R β} {f' : Off ℓ → M ℓ W R β'} (k : ∀ a, Walk w (f a) (f' a) J) :
    Walk w (offer m g sh >>= f) (offer (anew m) g sh >>= f') J :=
  Walk.bind (I := Eq) (fun K t F F' le => (Cpl.refl _ t F F' fun a t _ _ ⟨e, e'⟩ => e ▸ e' ▸ le a t a t ⟨rfl, rfl, rfl⟩).trans
    (offer_anew hm g sh F' K t).le) fun a _ e => e ▸ k a
theorem walk_step (room y) {s s' : Link ℓ W} (h : Like C' sh.i s s') :
    Walk w (step m C' g sh room y s) (step (anew m) C' g sh room y s') fun r r' =>
      r.1.1 = r'.1.1 ∧ r.1.2.2 = r'.1.2.2 ∧ r.2 = r'.2 ∧ Like C' sh.i r.1.2.1 r'.1.2.1 := by
  obtain ⟨o, ot⟩ := s
  obtain ⟨o', ot'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  cases y with
  | offer =>
    simp only [step]
    split
    · exact walk_offer hm g sh fun b => .pure ⟨rfl, rfl, rfl, rfl, h⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
  | commit u salt S =>
    simp only [step]
    split
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
    split
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
    refine Walk.bind (I := fun r r' => r = none ∧ r' = none ∨ ∃ k k', r = some k ∧ r' = some k' ∧ Alike C' sh.i k k')
      (commit_anew hm C' g sh _ salt S) fun r r' i => ?_
    rcases i with ⟨rfl, rfl⟩ | ⟨k, k', rfl, rfl, i⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
    · refine walk_offer hm g sh fun b => .pure ⟨?_, rfl, rfl, rfl, .inr ⟨k, k', none, rfl, rfl, i⟩⟩
      obtain ⟨x, rfl, -⟩ := i; rfl
  | reveal u pick cms sealed ctx M =>
    have stay := h
    rcases h with ⟨rfl, rfl⟩ | ⟨k, k', c, rfl, rfl, i⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
    cases c with
    | some c => exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
    | none =>
      have e3 (k c) : m.renew g sh.i k c = pure (some k) := by rw [hm]; rfl
      have e4 (k c) : (anew m).renew g sh.i k c = pure (some k) := e3 k c
      have e5 := shows_alike (m := m) C' g sh i pick
      have i' := i
      obtain ⟨x, rfl, -⟩ := i
      simp only [step, e3, e4, ite_self, pure_bind, e5]
      split
      swap
      · exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
      split
      swap
      · exact .pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      refine .same fun mu => .same fun ct => ?_
      split
      swap
      · exact .pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      refine .same fun sig => ?_
      cases sig with
      | none => exact .pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      | some sig => exact .same fun r => .pure ⟨rfl, rfl, rfl, rfl, .inr ⟨_, _, _, rfl, rfl, i'⟩⟩
  | sign u sd sig =>
    have stay := h
    rcases h with ⟨rfl, rfl⟩ | ⟨k, k', c, rfl, rfl, i⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
    cases c with
    | none => exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
    | some c =>
      have e1 : m.results = eager m.f := by rw [hm]; rfl
      have e2 : (anew m).results = eager (anew m).f := e1
      have e3 (x pad U) : eager (anew m).f g sh { k with sd := x } c pad U = eager m.f g sh k c pad U := rfl
      have e4 (x r) : answers g sh { k with sd := x } c r = answers g sh k c r := rfl
      have e5 (x fl r) : outcomes (anew m) g sh { k with sd := x } c fl r = outcomes m g sh k c fl r := rfl
      obtain ⟨x, rfl, -⟩ := i
      simp only [step, e1, e2, ite_self, e3, e4, e5]
      split
      swap
      · exact .pure ⟨rfl, rfl, rfl, rfl, stay⟩
      refine .same fun v => ?_
      split
      swap
      · exact .pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      refine .same fun _ => .same fun fl => .same fun r => ?_
      exact Walk.ite' (.same fun _ => .pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩) (.pure ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
omit hm in
def Kin (s s' : State ℓ W) : Prop := s' = { s with links := s'.links } ∧ ∀ l, Like C' l.1 (s.links l) (s'.links l)
theorem cpl_anew (y) {s s' : State ℓ W} (h : Kin C' s s') (t : τ) :
    Cpl w w (answer m C' y s) t (answer (anew m) C' y s') t fun r t r' t' => r.1 = r'.1 ∧ t = t' ∧ Kin C' r.2 r'.2 := by
  obtain ⟨e, h⟩ := h
  generalize s'.links = L at e h
  subst e
  have same {β γ : Type} (p : Prog Q R β) {f f' : β → γ × State ℓ W} (k : ∀ b, (f b).1 = (f' b).1 ∧ Kin C' (f b).2 (f' b).2) :
      Cpl w w (f <$> p) t (f' <$> p) t fun r t r' t' => r.1 = r'.1 ∧ t = t' ∧ Kin C' r.2 r'.2 :=
    Cpl.map (Cpl.refl p t) fun b _ _ _ ⟨e, e'⟩ => e ▸ ⟨(k b).1, e', (k b).2⟩
  cases y with
  | s y => exact same _ fun _ => ⟨rfl, rfl, h⟩
  | f y => exact same _ fun _ => ⟨rfl, rfl, h⟩
  | tries => exact Cpl.ite (fun _ => same _ fun _ => ⟨rfl, rfl, h⟩) fun _ => .pure ⟨rfl, rfl, rfl, h⟩
  | deal img =>
    simp only [answer]
    split
    · exact same _ fun _ => ⟨rfl, rfl, h⟩
    · exact .pure ⟨rfl, rfl, rfl, h⟩
  | load i E k =>
    simp only [answer]
    split
    swap
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    refine Cpl.ite (fun _ => Cpl.ite (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, rfl, h⟩) fun _ => .pure ⟨rfl, rfl, rfl, h⟩
    refine Cpl.bind (Cpl.refl _ t) fun ok _ _ _ ⟨e, e'⟩ => ?_
    subst e e'
    refine Cpl.pure ?_
    split <;> exact ⟨rfl, rfl, rfl, h⟩
  | name gid vs =>
    simp only [answer]
    refine .pure ⟨trivial, rfl, ?_⟩
    split
    · split <;> exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
  | request i l free y =>
    simp only [answer]
    split
    swap
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    rename_i g E _ _
    refine Cpl.map (walk_step hm C' g ⟨i, s.ks i, E⟩ _ y (h (i, l)) s.kept t)
      fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ _ ⟨⟨⟨_, _, _⟩, _⟩, _⟩ _ ⟨e, e', e1, e2, e3, u⟩ => ?_
    cases e; cases e1; cases e2; cases e3
    refine ⟨rfl, e', rfl, fun l' => ?_⟩
    by_cases e : l' = (i, l)
    · subst e; simpa only [update_self] using u
    · simpa only [update_of_ne e] using h l'
omit hm
theorem low_anew {m : Sim ℓ W (Low ℓ W)} (hm : Shaped m) (c E) (hE : ∀ ok (s : State ℓ W) L, E ok s → E ok { s with links := L })
    (B : Player ℓ W) : (low C' m c E).chance B ≤ (low C' (anew m) c E).chance B := by
  rw [low_eq, low_eq]
  refine on_le _ (fun _ s s' => Kin C' s.1 s'.1) (fun g F F' le => ?_) (fun g y s s' F F' h le => ?_) (fun g o s s' h => ?_) B
  · rw [avg_first, avg_first]
    exact avg_mono _ fun _ => avg_mono _ fun _ => avg_mono _ fun _ => le _ _ _ ⟨rfl, fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
  · rw [Law.nest, Law.nest, avg_serve, avg_serve]
    exact cpl_anew hm C' y h () _ _ fun ⟨_, _⟩ _ ⟨_, _⟩ _ ⟨e, _, i⟩ => by cases e; exact le _ _ _ i
  · rw [← avg_ind, ← avg_ind, avg_serve, avg_serve, h.1]
    have up {a b : Prop} (i : a → b) : indB (decide a) ≤ indB (decide b) := by
      by_cases c : a
      · simp only [c, i c, le_refl]
      · simp only [c, decide_false, indB]; exact zero_le
    have two {β : Type} (o : Option β) {a b a' b'} {I : Bool → Unit → Bool → Unit → Prop} {w : (x : _) → Unit → PMF (Low ℓ W x × Unit)}
        (h : Cpl w w a () a' () I) (k : ∀ y, Cpl w w (b y) () (b' y) () I) : Cpl w w (o.elim a b) () (o.elim a' b') () I := by
      cases o <;> [exact h; exact k _]
    refine two (I := fun b _ b' _ => indB b ≤ indB b') s.1.group (.pure (up (hE _ _ _))) (fun G => ?_) _ _ fun _ _ _ _ i => i
    refine Cpl.bind (Cpl.refl _ _) fun ok _ _ _ ⟨e, _⟩ => ?_
    subst e
    refine Cpl.bind (Cpl.refl _ _) fun r _ _ _ ⟨e, _⟩ => ?_
    subst e
    exact .pure (up (hE _ { s.1 with kept := r.2 } _))
end Rime.Sess.Pair
