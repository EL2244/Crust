import Rime.BoundSessions.Proof.Sessions.ShareHideLe
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Host R σ} {h' : Host R' σ'} {ρ : Row} {W : World ρ.n}
variable {m : Sim ρ W R} {m' : Sim ρ W R'} {I : Tie ρ σ σ'}
def Link.Rel (l l' : Link ρ W) : Prop := l'.offer = l.offer ∧
  (l'.other = l.other ∨ ∃ u a a', l.other = some ((u, a), none) ∧ l'.other = some ((u, a'), none) ∧ a'.cm = a.cm)
def commitsIn (l : List (Note (Gs ρ W))) : ℕ := l.countP (· matches .commit)
def After (I : Tie ρ σ σ') (A : Mat) (st : Stem ρ) (n : ℕ) (S : Set (Wait ρ)) (l : Link ρ W) {β : Type}
    (r : (β × Link ρ W × List (Note (Gs ρ W))) × Kept ρ W) (u : σ) (r' : (β × Link ρ W × List (Note (Gs ρ W))) × Kept ρ W) (u' : σ') :
    Prop := r'.1.1 = r.1.1 ∧ r'.1.2.2 = r.1.2.2 ∧ r'.2 = r.2 ∧ r.1.2.1.Rel r'.1.2.1 ∧
  (∀ v a, r.1.2.1.other = some ((v, a), none) → l.other = some ((v, a), none) ∨ (a.n = n ∧ 0 < commitsIn r.1.2.2)) ∧
  ∃ S', I r.2.cells (n + commitsIn r.1.2.2) S' u u' ∧ (∀ w ∈ S, (∀ v a, l.other = some ((v, a), none) → w.a.n ≠ a.n) → w ∈ S') ∧
    ∀ v a a', r.1.2.1.other = some ((v, a), none) → r'.1.2.1.other = some ((v, a'), none) → ⟨A, st, a, a'⟩ ∈ S'
variable {A : Mat} {st : Stem ρ} {n : ℕ} {S : Set (Wait ρ)} {l l' : Link ρ W} {β : Type} {K : Kept ρ W} {t : σ} {t' : σ'}
theorem After.kept (F : Fits h h' m m' I) (b : β) (o : Option Dig) (N : List (Note (Gs ρ W))) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨A, st, a, a'⟩ : Wait ρ) ∈ S)
    (i : I K.cells n S t t') : After I A st n S l ((b, ⟨o, l.other⟩, N), K) t ((b, ⟨o, l'.other⟩, N), K) t' :=
  ⟨rfl, rfl, rfl, ⟨rfl, hl.2⟩, fun _ _ e => .inl e, S, F.mono _ _ _ _ _ _ _ i (Nat.le_add_right ..) le_rfl, fun _ e _ => e, hw⟩
theorem After.gone (F : Fits h h' m m' I) (b : β) (N : List (Note (Gs ρ W))) (hl : l.Rel l') (i : I K.cells n S t t') :
    After I A st n S l ((b, ⟨l.offer, none⟩, N), K) t ((b, ⟨l'.offer, none⟩, N), K) t' :=
  ⟨rfl, rfl, rfl, ⟨hl.1, .inl rfl⟩, fun _ _ e => (by cases e), S, F.mono _ _ _ _ _ _ _ i (Nat.le_add_right ..) le_rfl,
    fun _ e _ => e, fun _ _ _ e => by cases e⟩
theorem Calm.after {α : Type} {p : KS ρ W R α} {p' : KS ρ W R' α} {γ : Type} {f : α → KS ρ W R γ} {f' : α → KS ρ W R' γ}
    {J : γ × Kept ρ W → σ → γ × Kept ρ W → σ' → Prop} (q : Calm h h' I n S p p') (i : I K.cells n S t t')
    (k : ∀ a K₁ u u', K₁.cells = K.cells → I K₁.cells n S u u' → Le h h' (f a K₁) u (f' a K₁) u' J) :
    Le h h' ((p >>= f) K) t ((p' >>= f') K) t' J :=
  Le.bind (q K t t' i) fun r u r' u' ⟨e, c, j⟩ => by subst e; exact k r'.1 r'.2 u u' c (c ▸ j)
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (room : Room)
attribute [local irreducible] accept Masked.picks digest Share.share Share.offer look onF given cts each
theorem After.same (_ : Fits h h' m m' I) (b : β) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨A, st, a, a'⟩ : Wait ρ) ∈ S)
    (i : I K.cells n S t t') : Le h h' ((Pure.pure (b, l, []) : KS ρ W R _) K) t ((Pure.pure (b, l', []) : KS ρ W R' _) K) t'
      (After I A st n S l) :=
  Le.pure ⟨rfl, rfl, rfl, hl, fun _ _ e => .inl e, S, i, fun _ e _ => e, hw⟩
theorem Fits.commit (F : Fits h h' m m' I) (hi : I K.cells n S t t') (hn : ∀ w ∈ S, w.a.n < n)
    (hq : room.commit → n < W.qC) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨g.A, (g.gid, i), a, a'⟩ : Wait ρ) ∈ S) (u salt) :
    Le h h' (Share.step m g i E k room n (.commit u salt) l K) t (Share.step m' g i E k room n (.commit u salt) l' K) t' (After I g.A (g.gid, i) n S l) := by
  simp only [Share.step]
  split
  · rename_i c
    refine Le.bind (Le.map (F.close g.A (g.gid, i) _ n S t t' hi hn (hq c.2)) (J' := fun o u o' u' => o.2 = K ∧ o'.2 = K ∧
      ((o.1 = none ∧ o'.1 = none ∧ I K.cells (n + 1) S u u') ∨ ∃ a a', o.1 = some a ∧ o'.1 = some a' ∧ a.n = n ∧
        a'.cm = a.cm ∧ a'.sw = a.sw ∧ I K.cells (n + 1) (insert ⟨g.A, (g.gid, i), a, a'⟩ S) u u')) fun _ _ _ _ j => ⟨rfl, rfl, j⟩)
      fun ⟨o, K₁⟩ v ⟨o', K₂⟩ v' ⟨e1, e2, j⟩ => ?_
    cases e1; cases e2
    rcases j with ⟨rfl, rfl, j⟩ | ⟨a, a', rfl, rfl, en, ec, es, j⟩
    · exact Le.pure ⟨rfl, rfl, rfl, ⟨rfl, hl.2⟩, fun _ _ e => .inl e, S, j, fun _ e _ => e, hw⟩
    · simp only [Option.elim, ec, es]
      refine (Calm.modify (fun K => K.note (.tok n) a.cm) fun _ => rfl).after j fun _ K₁ v v' _ j =>
        F.offer.after j fun u' K₂ v v' _ j => Le.pure ⟨rfl, rfl, rfl, ⟨rfl, .inr ⟨_, _, _, rfl, rfl, ec⟩⟩, ?_, _, j,
          fun _ e _ => .inr e, ?_⟩
      · intro _ _ e; cases e; exact .inr ⟨en, Nat.one_pos⟩
      · intro _ _ _ e e'; cases e; cases e'; exact .inl rfl
  · exact After.same F _ hl hw hi
theorem Fits.opens (F : Fits h h' m m' I) (hi : I K.cells n S t t') (hn : ∀ w ∈ S, w.a.n < n)
    (_hq : room.commit → n < W.qC) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨g.A, (g.gid, i), a, a'⟩ : Wait ρ) ∈ S) (u T cms sealed hds ctx M) (v a a') (e : l.other = some ((v, a), none))
    (e' : l'.other = some ((v, a'), none)) (ec : a'.cm = a.cm) :
    Le h h' (Share.step m g i E k room n (.reveal u T cms sealed hds ctx M) l K) t (Share.step m' g i E k room n (.reveal u T cms sealed hds ctx M) l' K) t' (After I g.A (g.gid, i) n S l) := by
  simp only [Share.step, e, e', ec]
  split
  · split
    · refine (F.onF _).after hi fun mu K₁ v v' _ j => (F.look _).after j fun ct K₂ v v' _ j => ?_
      split
      · refine Le.bind (Le.map (F.shown _ _ n S v v' j hn (hw _ _ _ e e')) (J' := fun b u b' u' => b' = b ∧ b.2 = K₂ ∧
          I (update K₂.cells ((g.gid, i), b.1.sd) (some (b.1.cm, b.1.sw - highs g.A b.1.x))) n {w ∈ S | w.a.n ≠ a.n} u u')
          fun _ _ _ _ j => ⟨by rw [j.1], rfl, j.2⟩) fun ⟨b, K₃⟩ v b' v' ⟨e1, e2, j⟩ => ?_
        cases e1; cases e2
        exact Le.pure ⟨rfl, rfl, rfl, ⟨hl.1, .inl rfl⟩, fun _ _ e => (by cases e), _, j,
          fun w hw hn => ⟨hw, hn _ _ e⟩, fun _ _ _ e => by cases e⟩
      · exact Le.pure (After.gone F _ _ hl j)
    · exact Le.pure (After.gone F _ _ hl hi)
  · exact After.same F _ hl hw hi
theorem Fits.sign (F : Fits h h' m m' I) (hi : I K.cells n S t t') (_hn : ∀ w ∈ S, w.a.n < n)
    (_hq : room.commit → n < W.qC) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨g.A, (g.gid, i), a, a'⟩ : Wait ρ) ∈ S) (u sd) :
    Le h h' (Share.step m g i E k room n (.sign u sd) l K) t (Share.step m' g i E k room n (.sign u sd) l' K) t' (After I g.A (g.gid, i) n S l) := by
  rcases hl.2 with e | ⟨v, a, a', e, e', ec⟩
  · rcases e0 : l.other with _ | ⟨a, _ | c⟩
    · simp only [Share.step, e, e0]; exact After.same F _ hl hw hi
    · simp only [Share.step, e, e0]; exact After.same F _ hl hw hi
    · simp only [Share.step, e, e0]
      split
      · refine Calm.after (Calm.each fun j => ?_) hi fun o K₁ v v' _ j => ?_
        · exact Calm.ite (F.look _) (.pure _)
        split
        · refine (Calm.modify (fun K => { K with signed := (i, a.2, c, fun j => (o j).2) :: K.signed }) fun _ => rfl).after j
            fun _ K₂ v v' _ j => (F.onF _).after j fun p K₃ v v' _ j => ?_
          split
          · refine (F.look _).after j fun X K₄ v v' _ j => (Calm.sample _).after j fun u K₅ v v' _ j => ?_
            refine Calm.after (Calm.each fun j => ?_) j fun z K₆ v v' _ j => Le.pure (After.gone F _ _ hl j)
            exact Calm.elim _ (.pure _) fun _ => F.share _ _ _ _ _ _ _ _ _
          · exact Le.pure (After.gone F _ _ hl j)
        · exact Le.pure (After.gone F _ _ hl j)
      · exact After.same F _ hl hw hi
  · simp only [Share.step, e, e']; exact After.same F _ hl hw hi
theorem Fits.step (F : Fits h h' m m' I) (hi : I K.cells n S t t') (hn : ∀ w ∈ S, w.a.n < n)
    (hq : room.commit → n < W.qC) (hl : l.Rel l')
    (hw : ∀ v a a', l.other = some ((v, a), none) → l'.other = some ((v, a'), none) → (⟨g.A, (g.gid, i), a, a'⟩ : Wait ρ) ∈ S) (x : Req ρ W) :
    Le h h' (Share.step m g i E k room n (x) l K) t (Share.step m' g i E k room n (x) l' K) t' (After I g.A (g.gid, i) n S l) := by
  cases x with
  | offer =>
    simp only [Share.step]
    split
    · exact F.offer.after hi fun u K₁ v v' _ j => Le.pure (After.kept F _ _ _ hl hw j)
    · exact After.same F _ hl hw hi
  | commit u salt => exact F.commit g i E k room hi hn hq hl hw u salt
  | reveal u T cms sealed hds ctx M =>
    rcases hl.2 with e | ⟨v, a, a', e, e', ec⟩
    · rcases e0 : l.other with _ | ⟨⟨v, a⟩, _ | c⟩
      · simp only [Share.step, e, e0]; exact After.same F _ hl hw hi
      · exact F.opens g i E k room hi hn hq hl hw u T cms sealed hds ctx M v a a e0 (e.trans e0) rfl
      · simp only [Share.step, e, e0]; exact After.same F _ hl hw hi
    · exact F.opens g i E k room hi hn hq hl hw u T cms sealed hds ctx M v a a' e e' ec
  | sign u sd => exact F.sign g i E k room hi hn hq hl hw u sd
end Rime.BoundSessions.Share
