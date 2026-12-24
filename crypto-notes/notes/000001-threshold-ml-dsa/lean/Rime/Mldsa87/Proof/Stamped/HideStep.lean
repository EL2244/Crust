import Rime.Mldsa87.Proof.Stamped.HideLe
noncomputable section
namespace Rime.Mldsa87.Share.Veil
open Classical Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Host R σ} {h' : Host R' σ'} {ρ : Row} {W : World ρ.n}
variable {m : Sim ρ W R} {m' : Sim ρ W R'} {I : Tie ρ W σ σ'}
def Akin (l l' : Link ρ W) : Prop := l'.offer = l.offer ∧
  (l'.other = l.other ∨ ∃ a sd pad, l.other = some (a, none) ∧ l'.other = some ({ a with sd := sd, pad := pad }, none))
def commitsIn (l : List (Note (Gs ρ W))) : ℕ := l.countP (· matches .commit)
def After (I : Tie ρ W σ σ') (st : Stem ρ) (n : ℕ) (S : Set (Wait ρ W)) (l : Link ρ W) {β : Type}
    (r : (β × Link ρ W × List (Note (Gs ρ W))) × Kept ρ W) (u : σ) (r' : (β × Link ρ W × List (Note (Gs ρ W))) × Kept ρ W) (u' : σ') :
    Prop := r'.1.1 = r.1.1 ∧ r'.1.2.2 = r.1.2.2 ∧ r'.2 = r.2 ∧ Akin r.1.2.1 r'.1.2.1 ∧
  (∀ a, r.1.2.1.other = some (a, none) → l.other = some (a, none) ∨ (a.n = n ∧ 0 < commitsIn r.1.2.2)) ∧
  ∃ S', At I r.2.book (n + commitsIn r.1.2.2) S' u u' ∧ (∀ w ∈ S, (∀ a, l.other = some (a, none) → w.a.n ≠ a.n) → w ∈ S') ∧
    ∀ a a', r.1.2.1.other = some (a, none) → r'.1.2.1.other = some (a', none) → ⟨st, a, a'⟩ ∈ S'
variable {st : Stem ρ} {n : ℕ} {S : Set (Wait ρ W)} {l l' : Link ρ W} {β : Type} {K : Kept ρ W} {t : σ} {t' : σ'}
def Waits (st : Stem ρ) (S : Set (Wait ρ W)) (l l' : Link ρ W) : Prop :=
  ∀ a a', l.other = some (a, none) → l'.other = some (a', none) → (⟨st, a, a'⟩ : Wait ρ W) ∈ S
theorem After.kept (F : Fits h h' m m' I) (b : β) (o : Option Dig) (N : List (Note (Gs ρ W))) (hl : Akin l l') (hw : Waits st S l l')
    (i : At I K.book n S t t') : After I st n S l ((b, ⟨o, l.other⟩, N), K) t ((b, ⟨o, l'.other⟩, N), K) t' :=
  ⟨rfl, rfl, rfl, ⟨rfl, hl.2⟩, fun _ e => .inl e, S, F.up i (Nat.le_add_right ..) le_rfl, fun _ e _ => e, hw⟩
theorem After.gone (F : Fits h h' m m' I) (b : β) (N : List (Note (Gs ρ W))) (hl : Akin l l') (i : At I K.book n S t t') :
    After I st n S l ((b, ⟨l.offer, none⟩, N), K) t ((b, ⟨l'.offer, none⟩, N), K) t' :=
  ⟨rfl, rfl, rfl, ⟨hl.1, .inl rfl⟩, fun _ e => (by cases e), S, F.up i (Nat.le_add_right ..) le_rfl,
    fun _ e _ => e, fun _ _ e => by cases e⟩
theorem Calm.after {α : Type} {p : KS ρ W R α} {p' : KS ρ W R' α} {γ : Type} {f : α → KS ρ W R γ} {f' : α → KS ρ W R' γ}
    {J : γ × Kept ρ W → σ → γ × Kept ρ W → σ' → Prop} (q : Calm h h' I n S p p') (i : At I K.book n S t t')
    (k : ∀ a K₁ u u', At I K₁.book n S u u' → Le h h' (f a K₁) u (f' a K₁) u' J) :
    Le h h' ((p >>= f) K) t ((p' >>= f') K) t' J :=
  Le.bind (q K t t' i) fun r u r' u' ⟨e, c, j⟩ => by subst e; exact k r'.1 r'.2 u u' (c ▸ j)
section
variable {α α' γ : Type} {J : γ × Kept ρ W → σ → γ × Kept ρ W → σ' → Prop}
theorem Le.start {a : α} {a' : α'} {f : α → Prog Q R (γ × Kept ρ W)} {f' : α' → Prog Q' R' (γ × Kept ρ W)}
    (l : Le h h' (f a) t (f' a') t' J) : Le h h' (Pure.pure a >>= f) t (Pure.pure a' >>= f') t' J := l
theorem Le.get {f : Kept ρ W → KS ρ W R γ} {f' : Kept ρ W → KS ρ W R' γ} (l : Le h h' (f K K) t (f' K K) t' J) :
    Le h h' ((MonadState.get >>= f) K) t ((MonadState.get >>= f') K) t' J := l
theorem Le.modify {φ : Kept ρ W → Kept ρ W} {f : PUnit → KS ρ W R γ} {f' : PUnit → KS ρ W R' γ}
    (l : Le h h' (f () (φ K)) t (f' () (φ K)) t' J) : Le h h' ((_root_.modify φ >>= f) K) t ((_root_.modify φ >>= f') K) t' J := l
end
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (room : Room)
attribute [local irreducible] narrow low shown Stamped.muOf Share.answers Share.offer look onF given each
theorem After.same (b : β) (hl : Akin l l') (hw : Waits st S l l') (i : At I K.book n S t t') :
    Le h h' ((Pure.pure (b, l, []) : KS ρ W R _) K) t ((Pure.pure (b, l', []) : KS ρ W R' _) K) t' (After I st n S l) :=
  Le.pure ⟨rfl, rfl, rfl, hl, fun _ e => .inl e, S, i, fun _ e _ => e, hw⟩
variable (F : Fits h h' m m' I) (hi : At I K.book n S t t') (hn : ∀ w ∈ S, w.a.n.val < n) (hl : Akin l l') (hw : Waits (g.gid, i) S l l')
include F hi hn hl hw
theorem Fits.commit (u salt T) : Le h h' (Share.step m g i E k room n (.commit u salt T) l K) t
    (Share.step m' g i E k room n (.commit u salt T) l' K) t' (After I (g.gid, i) n S l) := by
  simp only [Share.step, hl.1]
  split
  · rename_i c
    refine (Calm.sample _).after hi fun o K₁ v v' j => ?_
    cases o with
    | none => exact Le.pure ⟨rfl, rfl, rfl, ⟨rfl, hl.2⟩, fun _ e => .inl e, S, F.up j (Nat.le_succ _) le_rfl, fun _ e _ => e, hw⟩
    | some b =>
      refine Le.bind (Le.map (F.close (g.gid, i) _ ⟨n, c.1⟩ S v v' j.2 hn) (J' := fun o w o' w' => o.2 = K₁ ∧ o'.2 = K₁ ∧
        o'.1.2.1 = o.1.2.1 ∧ I K₁.book.cells (n + 1) (insert ⟨(g.gid, i), ⟨⟨n, c.1⟩, u, T, b, o.1.1, o.1.2.1, o.1.2.2⟩,
          ⟨⟨n, c.1⟩, u, T, b, o'.1.1, o.1.2.1, o'.1.2.2⟩⟩ S) w w') fun _ _ _ _ j => ⟨rfl, rfl, j.1, j.2 u T b⟩)
        fun ⟨⟨sd, cm, pad⟩, K₂⟩ w ⟨⟨sd', cm', pad'⟩, K₃⟩ w' ⟨e1, e2, e3, j'⟩ => ?_
      dsimp only at e1 e2 e3 j'
      obtain rfl := e1.symm; obtain rfl := e2.symm; obtain rfl := e3.symm
      have j₂ : At I { K₁.book with made := (⟨n, c.1⟩, i, cm) :: K₁.book.made } (n + 1) _ w w' := ⟨j.1, j'⟩
      refine Le.modify ?_
      refine Calm.after F.offer j₂ fun u' K₂ v v' j => ?_
      refine Le.pure ⟨rfl, rfl, rfl, ⟨rfl, .inr ⟨_, _, _, rfl, rfl⟩⟩, ?_, _, j, fun _ e _ => .inr e, ?_⟩
      · intro _ e; cases e; exact .inr ⟨rfl, Nat.one_pos⟩
      · intro _ _ e e'; cases e; cases e'; exact .inl rfl
  · exact After.same _ hl hw hi
theorem Fits.opens (u cms total) (a sd pad) (e : l.other = some (a, none)) (e' : l'.other = some ({ a with sd := sd, pad := pad }, none)) :
    Le h h' (Share.step m g i E k room n (.bind u cms total) l K) t (Share.step m' g i E k room n (.bind u cms total) l' K) t'
      (After I (g.gid, i) n S l) := by
  simp only [Share.step, e, e']
  split
  · split
    · show Le h h' (m.plan _ _ _ _ K >>= _) t (m'.plan _ _ _ _ K >>= _) t' _
      rw [F.plan.1, F.plan.2]
      refine Le.start ?_
      refine Le.get ?_
      refine Le.bind (Le.map (F.shown _ K.book _ n S t t' hi.2 hn (hw _ _ e e')) (f := (·, K)) (f' := (·, K))
        (J' := fun (b : (Seed × Dig) × Kept ρ W) u b' u' => b' = b ∧ b.2 = K ∧
        I (update K.book.cells ((g.gid, i), b.1.1) (some (a.cm, b.1.2))) n {w ∈ S | w.a.n ≠ a.n} u u')
        fun _ _ _ _ j => ⟨by rw [j.1], rfl, j.2⟩) fun ⟨b, K₃⟩ v b' v' ⟨e1, e2, j⟩ => ?_
      cases e1; cases e2
      dsimp only at hi
      exact Le.pure ⟨rfl, rfl, rfl, ⟨hl.1, .inl rfl⟩, fun _ e => (by cases e), _,
        ⟨⟨hi.1.1, by simp only [Book.bound, Book.due, hi.1.1, List.filterMap_nil, List.foldl_nil, hi.1.2]⟩, j⟩,
        fun w hw hn => ⟨hw, hn _ e⟩, fun _ _ e => by cases e⟩
    · exact Le.pure (After.gone F _ _ hl hi)
  · exact After.same _ hl hw hi
omit hn in
theorem Fits.sign (u sd ctr ctx M) : Le h h' (Share.step m g i E k room n (.sign u sd ctr ctx M) l K) t
    (Share.step m' g i E k room n (.sign u sd ctr ctx M) l' K) t' (After I (g.gid, i) n S l) := by
  rcases hl.2 with e | ⟨a, sd', pad, e, e'⟩
  · rcases e0 : l.other with _ | ⟨a, _ | c⟩
    · simp only [Share.step, e, e0]; exact After.same _ hl hw hi
    · simp only [Share.step, e, e0]; exact After.same _ hl hw hi
    · simp only [Share.step, e, e0]
      split
      · refine Calm.after (Calm.each fun j => ?_) hi fun o K₁ v v' j => ?_
        · exact Calm.ite (F.look _) (.pure _)
        split
        · refine (F.look _).after j fun D K₂ v v' j => (F.onF _).after j fun mu K₃ v v' j => (F.look _).after j fun ct K₄ v v' j =>
            Calm.after (Calm.modify _ ?_) j fun _ K₅ v v' j => ?_
          · exact fun _ => rfl
          split
          · refine Calm.after (Calm.each fun _ => ?_) j fun d K₆ v v' j => ?_
            · exact F.look _
            split
            · refine (Calm.sample _).after j fun ab K₇ v v' j => ?_
              split
              · exact Le.pure (After.gone F _ _ hl j)
              · exact (F.answers _ _ _ _ _ _ _ _ _ _).after j fun r K₈ v v' j => Le.pure (After.gone F _ _ hl j)
            · exact Le.pure (After.gone F _ _ hl j)
          · exact Le.pure (After.gone F _ _ hl j)
        · exact Le.pure (After.gone F _ _ hl j)
      · exact After.same _ hl hw hi
  · simp only [Share.step, e, e']; exact After.same _ hl hw hi
theorem Fits.step (x : Req ρ W) :
    Le h h' (Share.step m g i E k room n x l K) t (Share.step m' g i E k room n x l' K) t' (After I (g.gid, i) n S l) := by
  cases x with
  | offer =>
    simp only [Share.step]
    split
    · exact F.offer.after hi fun u K₁ v v' j => Le.pure (After.kept F _ _ _ hl hw j)
    · exact After.same _ hl hw hi
  | commit u salt T => exact F.commit g i E k room hi hn hl hw u salt T
  | bind u cms total =>
    rcases hl.2 with e | ⟨a, sd, pad, e, e'⟩
    · rcases e0 : l.other with _ | ⟨a, _ | c⟩
      · simp only [Share.step, e, e0]; exact After.same _ hl hw hi
      · exact F.opens g i E k room hi hn hl hw u cms total a a.sd a.pad e0 (e.trans e0)
      · simp only [Share.step, e, e0]; exact After.same _ hl hw hi
    · exact F.opens g i E k room hi hn hl hw u cms total a sd pad e e'
  | sign u sd ctr ctx M => exact F.sign g i E k room hi hl hw u sd ctr ctx M
end Rime.Mldsa87.Share.Veil
