import Sylvanite.Witness.Fields
/-!
The property `Pays` that an attacker in any game pays for its last queries, and proofs that the wrappers of the
claims' reductions keep it.
-/
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme
open Sylvanite.Comp hiding pure

section
variable {Q : Type} {R : Q → Type} {α γ : Type}

theorem Tr.imp {pre pre' : Q → γ → Prop} {step step' : ∀ q, R q → γ → γ → Prop} {P : α → γ → Prop}
    (h₁ : ∀ q g, pre q g → pre' q g) (h₂ : ∀ q r g g', step' q r g g' → step q r g g')
    {c : Comp Q R α} {g} (h : Tr pre step P c g) : Tr pre' step' P c g := by
  induction c generalizing g with
  | pure a => exact h
  | query q k ih => exact ⟨h₁ _ _ h.1, fun r g' e => ih r (h.2 r g' (h₂ _ _ _ _ e))⟩
  | sample p k ih => exact fun b m => ih b (h b m)

theorem Tr.of_always {step : ∀ q, R q → γ → γ → Prop} {P : α → Prop} {c : Comp Q R α}
    (h : Always P c) (g) : Tr (fun _ _ => True) step (fun a _ => P a) c g := by
  induction c generalizing g with
  | pure a => exact h
  | query q k ih => exact ⟨trivial, fun r g' _ => ih r (h r) g'⟩
  | sample p k ih => exact fun b m => ih b (h b m) g
end

variable {Q Q' G α : Type} {R : Q → Type} {R' : Q' → Type} {RG RG' : G → Type} {M : Model Q R}
  {Leak : Type}

/-- `paidPre` for any game, with hash queries in `ok` and calls in `legal`. -/
def paysPre (n : ℕ) (parse : Q → Option (Bytes × Bytes × Bytes)) (ok : Q → Prop) (legal : G → Prop) :
    (M.E ⊕ Q) ⊕ G → Spent → Prop
  | .inl (.inl _), _ => True
  | .inl (.inr q), g => ok q ∧ ∀ p ∈ parse q, g.2 p.2.1 < g.1.cnt 0 p.2.1 * n
  | .inr q, _ => legal q

def spend (parse : Q → Option (Bytes × Bytes × Bytes)) (q : Q) (m : Bytes → ℕ) : Bytes → ℕ :=
  fun t => m t + if (parse q).map (·.2.1) = some t then 1 else 0

/-- `paidStep` for any game, whose calls move the book along `bk`. -/
def paysStep (parse : Q → Option (Bytes × Bytes × Bytes)) (bk : ∀ q, RG q → Book → Book → Prop) :
    ∀ q : (M.E ⊕ Q) ⊕ G, SumR (SumR M.RE R) RG q → Spent → Spent → Prop
  | .inl (.inl _), _, g, g' => g' = g
  | .inl (.inr q), _, g, g' => g' = (g.1, spend parse q g.2)
  | .inr q, r, g, g' => bk q r g.1 g'.1 ∧ g'.2 = g.2

def Pays (n : ℕ) (parse : Q → Option (Bytes × Bytes × Bytes)) (ok : Q → Prop) (legal : G → Prop)
    (bk : ∀ q, RG q → Book → Book → Prop) (A : M.Adv G RG α) : Prop :=
  Tr (paysPre n parse ok legal) (paysStep parse bk) (fun _ _ => True) A ({}, 0)

def noteB (S : Scheme Q R Leak) (q : Srv) (r : q.Ans Leak) (b b' : Book) : Prop := b' = S.note b q r

variable {n : ℕ} {parse : Q → Option (Bytes × Bytes × Bytes)} {ok : Q → Prop} {legal : G → Prop}
  {bk : ∀ q, RG q → Book → Book → Prop} {A : M.Adv G RG α}

theorem Paid.pays {S : Scheme Q R Leak} {A : M.Adv Srv (Srv.Ans Leak) α} (h : Paid S parse A) :
    Pays S.nOut parse (fun _ => True) (fun _ => True) (noteB S) A :=
  Tr.imp (by rintro ((e | q) | q) g h; exacts [trivial, ⟨trivial, h⟩, trivial])
    (by rintro ((e | q) | q) r g g' h; exacts [h, h, Prod.ext h.1 h.2]) h

theorem Pays.map {β} (h : Pays n parse ok legal bk A) (f : α → β) :
    Pays n parse ok legal bk (f <$> A) := Tr.map h fun _ _ _ => trivial

theorem Pays.seeing {φ : ∀ q, RG' q → RG q} {bk' : ∀ q, RG' q → Book → Book → Prop}
    (e : ∀ q r b b', bk' q r b b' → bk q (φ q r) b b') (h : Pays n parse ok legal bk A) :
    Pays n parse ok legal bk' (Model.seeing φ A) := by
  refine (Tr.subst (I := Eq) ?_ h rfl).mono fun _ _ _ => trivial
  rintro ((x | q) | q) g _ hp rfl
  · exact ⟨trivial, fun r g' s => ⟨g', s, rfl⟩⟩
  · exact ⟨hp, fun r g' s => ⟨g', s, rfl⟩⟩
  · exact ⟨hp, fun r g' s => ⟨g', ⟨e _ _ _ _ s.1, s.2⟩, rfl⟩⟩

theorem Pays.own {A : Rom.Adv G RG α} {parse ok} (h : Pays n parse ok legal bk A) :
    Pays n parse ok legal bk (ownSpare A) := by
  refine Tr.map (Tr.sim (I := fun _ g g₁ => g₁.1 = g.1 ∧ g₁.2 ≤ g.2) ?_ h ⟨rfl, le_rfl⟩)
    fun _ _ _ => trivial
  rintro ((x | q) | q) L g g₁ hp ⟨e, l⟩
  · exact x.elim
  · dsimp only
    split_ifs
    · exact .coin _ fun _ => ⟨_, rfl, e, fun t => (l t).trans (Nat.le_add_right ..)⟩
    · exact ⟨⟨hp.1, fun p m => e ▸ (l _).trans_lt (hp.2 p m)⟩, fun r g' s =>
        ⟨_, rfl, s ▸ e, s ▸ fun t => Nat.add_le_add_right (l t) _⟩⟩
  · exact ⟨hp, fun r g' s => ⟨(g'.1, g.2), ⟨e ▸ s.1, rfl⟩, rfl, s.2 ▸ l⟩⟩

theorem Pays.typed {Q₁ : Type} {R₁ : Q₁ → Type} {A : Rom.Adv G RG α}
    {parse : Bytes ⊕ Q₁ → Option (Bytes × Bytes × Bytes)} {ok}
    (ι : ∀ q : Bytes ⊕ Q₁, Comp Bytes (Bridge.RB Bytes Block) (SumR (Bridge.RB Bytes Block) R₁ q))
    (h : Pays n (fun b => parse (.inl b)) ok legal bk A) :
    Pays n parse (·.isLeft) legal bk (typedAdv ι A) := by
  refine (Tr.subst (I := Eq) ?_ h rfl).mono fun _ _ _ => trivial
  rintro ((x | q) | q) g _ hp rfl
  · exact x.elim
  · exact ⟨⟨rfl, hp.2⟩, fun r g' s => ⟨g', s, rfl⟩⟩
  · exact ⟨hp, fun r g' s => ⟨g', s, rfl⟩⟩

theorem Pays.rewrite {m : ∀ q, Comp Q R (R q)} (e : ∀ q, ok q → m q = Comp.ask q)
    (h : Pays n parse ok legal bk A) : Pays n parse ok legal bk (rewrite m A) := by
  refine (Tr.subst (I := Eq) ?_ h rfl).mono fun _ _ _ => trivial
  rintro ((x | q) | q) g _ hp rfl
  · exact ⟨trivial, fun r g' s => ⟨g', s, rfl⟩⟩
  · dsimp only; rw [e q hp.1]; exact ⟨hp, fun r g' s => ⟨g', s, rfl⟩⟩
  · exact ⟨hp, fun r g' s => ⟨g', s, rfl⟩⟩

/-- The parts of the ghost state that matter agree. -/
def SameCredit (g g₁ : Spent) : Prop := g₁.1.seen = g.1.seen ∧ g₁.1.cnt = g.1.cnt ∧ g₁.2 = g.2

theorem note_alike (S : Scheme Q R Leak) {b b₁ : Book} (h : b₁.seen = b.seen) (h' : b₁.cnt = b.cnt)
    (q r) : (S.note b₁ q r).seen = (S.note b q r).seen ∧ (S.note b₁ q r).cnt = (S.note b q r).cnt := by
  cases q <;> simp only [note, Book.answer, h, h'] <;> (repeat' split) <;> simp_all

variable (S : Scheme Q R Leak) (L : S.Last)

/-! ### Password adversaries -/

def pwLegal : Pw → Prop | .cli _ => False | _ => True

/-- Watched and carried sessions give no credit. -/
def pwBook : ∀ q : Pw, q.Ans Leak → Book → Book → Prop
  | .srv q, r, b, b' => b' = S.note b q r
  | .watch .., _, b, b' | .start .., _, b, b' => b'.cnt = b.cnt
  | _, _, b, b' => b' = b

theorem Pays.pwPrf (X : S.ClientSim) (g p) {A : M.Adv Pw (Pw.Ans Leak) Bytes}
    (h : Pays n parse ok pwLegal (pwBook S) A) :
    Pays n parse ok (fun _ => True) (noteB S) (pwPrf X g p A) := by
  refine Tr.map (Tr.sim (I := fun _ => SameCredit) ?_ h ⟨rfl, rfl, rfl⟩) fun _ _ _ => trivial
  rintro ((x | q) | q) s g g₁ hp a
  · exact ⟨trivial, fun r g' e => ⟨g, rfl, e ▸ a⟩⟩
  · exact ⟨⟨hp.1, fun p m => a.2.1 ▸ a.2.2 ▸ hp.2 p m⟩, fun r g' e =>
      ⟨_, rfl, e ▸ ⟨a.1, a.2.1, by rw [a.2.2]⟩⟩⟩
  · rcases q with q | D | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | q
    · exact ⟨trivial, fun r g' e => ⟨(S.note g.1 q r, g.2), ⟨rfl, rfl⟩,
        (e.1 ▸ note_alike S a.1 a.2.1 q r).1, (e.1 ▸ note_alike S a.1 a.2.1 q r).2, e.2.trans a.2.2⟩⟩
    · show Tr _ _ _ (ite _ _ _) _
      split_ifs
      · exact ⟨g, ⟨rfl, rfl⟩, a⟩
      · exact fun _ _ => ⟨g, ⟨rfl, rfl⟩, a⟩
    · show Tr _ _ _ (s.pw.elim _ _) _
      cases s.pw
      · exact ⟨g, ⟨rfl, rfl⟩, a⟩
      · exact ⟨trivial, fun r g' e => ⟨g, ⟨rfl, rfl⟩, e.1 ▸ a.1, e.1 ▸ a.2.1, e.2.trans a.2.2⟩⟩
    iterate 2
      show Tr _ _ _ (s.pw.elim _ _) _
      cases s.pw
      · exact ⟨g, ⟨rfl, rfl⟩, a⟩
      · exact ⟨trivial, fun r g' e =>
          ⟨(g'.1, g.2), ⟨e.1 ▸ a.2.1, rfl⟩, rfl, rfl, e.2.trans a.2.2⟩⟩
    · exact hp.elim

end Sylvanite.Witness
