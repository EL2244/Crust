import Nunatak.Engine.Statement.Delivers
import Nunatak.Engine.Proof.Facts.Claims
import Common.Tools.Law
/-! # Runs under fixed oracles

The value of a program with no draw under fixed oracles (`ev`), and properties of all paths of a program whose calls of a
second family are answered by fixed functions (`On`). A property that holds in this way for all fixed functions holds on
every path under random oracles (`leaves_aside`). -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common

section Ev
variable {Q α β : Type} {R : Q → Type} (o : (x : Q) → R x)

/-- The value of a program when each call `x` is answered by `o x`. It is read for programs with no draw. -/
def ev : Prog Q R α → α
  | .ret a => a
  | .draw p k => ev (k p.support_nonempty.choose)
  | .ask x k => ev (k (o x))

@[simp] theorem ev_pure (a : α) : ev o (pure a : Prog Q R α) = a := rfl
@[simp] theorem ev_bind (p : Prog Q R α) (f : α → Prog Q R β) : ev o (p >>= f) = ev o (f (ev o p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
@[simp] theorem ev_map (f : α → β) (p : Prog Q R α) : ev o (f <$> p) = f (ev o p) := ev_bind o p _
@[simp] theorem ev_call (x : Q) : ev o (call x : Prog Q R (R x)) = o x := rfl
theorem ev_ite (c : Prop) [Decidable c] (p q : Prog Q R α) :
    ev o (if c then p else q) = if c then ev o p else ev o q := by split <;> rfl

theorem ev_of_answer {p : Prog Q R α} {a : α} (h : Facts.answerOf o p = some a) : ev o p = a := by
  induction p with
  | ret b => exact Option.some.inj h
  | draw l k _ => exact absurd h (by simp [Facts.answerOf])
  | ask x k ih => exact ih _ h
theorem answer_ev {p : Prog Q R α} (h : NoDraw p) : Facts.answerOf o p = some (ev o p) := by
  induction p with
  | ret b => rfl
  | draw l k _ => exact h.elim
  | ask x k ih => exact ih _ (h _)

theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Q R α) := trivial
theorem noDraw_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial
theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw l k _ => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem noDraw_map {p : Prog Q R α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : NoDraw p) (hq : NoDraw q) :
    NoDraw (if c then p else q) := by split <;> assumption

theorem leaves_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    Leaves P (p >>= f) ↔ Leaves (fun a => Leaves P (f a)) p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret b => exact i b h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} : Leaves P (f <$> p) ↔ Leaves (fun a => P (f a)) p :=
  leaves_bind
/-- A property of every path has probability 1 in every environment. -/
theorem pr_of_leaves (E : Env Q R) {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : E.Pr (P <$> p) = 1 := by
  have h0 : E.Pr (Not <$> (P <$> p)) = 0 := by
    refine le_antisymm ?_ (Env.pr_nonneg _ _)
    have e : (Not <$> (P <$> p) : Prog Q R Prop) = (fun a => ¬ P a) <$> p := by simp
    rw [e]
    have i : ∀ a ∈ (E.law p).support, ¬ P a → False := by
      intro a ha hn
      obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
      exact hn (lawWith_leaves h s r hr)
    refine (Env.pr_mono_map E p (B := fun _ => False) i).trans ?_
    unfold Env.Pr
    rw [Env.law_map]
    simp [PMF.map_apply]
  rw [Env.pr_not] at h0
  linarith
end Ev

section On
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (o : (z : Z') → V' z)

/-- An answer that the fixed functions `o` allow: any answer to a call of the first family, and `o z` to a call `z` of the second. -/
def Fits : (x : Z ⊕ Z') → Two V V' x → Prop
  | .inl _, _ => True
  | .inr z, v => v = o z
/-- Each result meets `P`, whatever the program draws and the first family answers, when `o` answers the second family. -/
def On (P : α → Prop) : Prog (Z ⊕ Z') (Two V V') α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, On P (k b)
  | .ask x k => ∀ v, Fits o x v → On P (k v)

@[simp] theorem on_pure {P : α → Prop} (a : α) : On o P (pure a : Prog (Z ⊕ Z') (Two V V') α) ↔ P a := Iff.rfl
theorem on_bind {P : β → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} {f : α → Prog (Z ⊕ Z') (Two V V') β} :
    On o P (p >>= f) ↔ On o (fun a => On o P (f a)) p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' fun v => imp_congr_right fun _ => ih v
theorem on_map {P : β → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} {f : α → β} :
    On o P (f <$> p) ↔ On o (fun a => P (f a)) p := on_bind o
theorem on_mono {P P' : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} (h : On o P p) (i : ∀ a, P a → P' a) : On o P' p := by
  induction p with
  | ret b => exact i b h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b hb => ih b (h b hb)
theorem on_and {P P' : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} (h : On o P p) (h' : On o P' p) :
    On o (fun a => P a ∧ P' a) p := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b hb => ih b (h b hb) (h' b hb)
theorem on_true (p : Prog (Z ⊕ Z') (Two V V') α) : On o (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact fun b _ => ih b
theorem on_seq {P : α → Prop} {P' : β → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} {f : α → Prog (Z ⊕ Z') (Two V V') β}
    (h : On o P p) (hf : ∀ a, P a → On o P' (f a)) : On o P' (p >>= f) := (on_bind o).2 (on_mono o h hf)
theorem on_ite {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog (Z ⊕ Z') (Two V V') α} (hp : c → On o P p)
    (hq : ¬ c → On o P q) : On o P (if c then p else q) := by
  split
  exacts [hp ‹_›, hq ‹_›]
theorem on_sample {P : β → Prop} (l : PMF β) : On o P (sample l : Prog (Z ⊕ Z') (Two V V') β) ↔ ∀ b, P b := Iff.rfl
theorem on_call {z : Z'} {P : V' z → Prop} : On o P (call (R := Two V V') (Sum.inr z)) ↔ P (o z) :=
  ⟨fun h => h (o z) rfl, fun h v hv => by rw [show v = o z from hv]; exact h⟩

theorem leaves_keeps (ν : (z : Z') → PMF (V' z)) {P : α → Prop} (p : Prog (Z ⊕ Z') (Two V V') α)
    (T : (z : Z') → Option (V' z)) (h : ∀ o : (z : Z') → V' z, (∀ z v, T z = some v → o z = v) → On o P p) :
    Leaves (fun r => P r.1) (p.serve (keeps ν) T) := by
  induction p generalizing T with
  | ret a => exact h (fun z => (T z).getD (ν z).support_nonempty.choose) fun z v e => by simp [e]
  | draw l k ih => exact fun b => ih b T fun o ho => h o ho b
  | ask x k ih =>
    show Leaves _ (keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2)
    rw [leaves_bind]
    rcases x with z | z
    · exact fun v => ih v T fun o ho => h o ho v trivial
    · cases e : T z with
      | some v =>
        simp only [keeps, e]
        exact ih v T fun o ho => h o ho v (ho z v e).symm
      | none =>
        simp only [keeps, e]
        intro v
        refine ih v (update T z (some v)) fun o ho => h o (fun z' v' e' => ho z' v' ?_) v (ho z v (by simp)).symm
        rw [update_of_ne (by rintro rfl; simp [e] at e')]
        exact e'
/-- A property of all paths under every fixed function holds on every path under random oracles. -/
theorem leaves_aside (ν : (z : Z') → PMF (V' z)) {P : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α}
    (h : ∀ o : (z : Z') → V' z, On o P p) : Leaves P (aside ν p) :=
  leaves_map.2 (leaves_keeps ν p _ fun o _ => h o)

/-- A program with no draw, whose calls go on to the second family, returns its value under `o`. -/
theorem on_serve {σ : Type} {P : α × σ → Prop} {p : Prog Z' V' α} (hp : NoDraw p) (s : σ) :
    On o P (p.serve (fun y (s : σ) => ((·, s) <$> call (R := Two V V') (Sum.inr y) : Prog (Z ⊕ Z') (Two V V') _)) s) ↔
      P (ev o p, s) := by
  induction p with
  | ret a => rfl
  | draw l k _ => exact hp.elim
  | ask x k ih =>
    show On o P (((·, s) <$> call (R := Two V V') (Sum.inr x) : Prog (Z ⊕ Z') (Two V V') _) >>= fun r => (k r.1).serve _ r.2) ↔ _
    rw [on_bind, on_map, on_call]
    exact ih _ (hp _)
end On
end Nunatak.Engine.Delivery
