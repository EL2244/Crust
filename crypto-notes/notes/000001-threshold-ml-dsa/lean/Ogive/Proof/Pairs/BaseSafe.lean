import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.Eval
/-! # A logic for code on names -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting} {α β σ ι : Type}
abbrev Answers (slots : Bool) (Γ : Setting) := (x : Op slots Γ) → x.Reply

/-- Each call meets the duty D as long as the trace meets C, and then the result and the last trace meet P. -/
def Tri (ans : Answers slots Γ) (D : Trace slots Γ → Op slots Γ → Prop) (C : Trace slots Γ → Prop) :
    Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop
  | .ret a, ℓ, P => P a ℓ
  | .draw p k, ℓ, P => ∀ b ∈ p.support, Tri ans D C (k b) ℓ P
  | .ask x k, ℓ, P => D ℓ x ∧ (C (x :: ℓ) → Tri ans D C (k (ans x)) (x :: ℓ) P)
/-- Safe with no duty. -/
abbrev Sure (A : Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) : Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop :=
  Tri (answers A s g v) (fun _ _ => True) (Clean · g v)
theorem safe_iff {A s} {g : Table slots Γ} {v} {p : Below slots Γ α} {ℓ P} :
    Safe A s g v p ℓ P ↔ Tri (answers A s g v) (Lawful · g) (Clean · g v) p ℓ P := by
  induction p generalizing ℓ with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => imp_congr_right fun _ => ih _
variable {ans : Answers slots Γ} {D D' : Trace slots Γ → Op slots Γ → Prop} {C : Trace slots Γ → Prop} {ℓ : Trace slots Γ}
section
variable {p : Below slots Γ α} {P P' : α → Trace slots Γ → Prop}
@[simp] theorem tri_pure {a : α} : Tri ans D C (pure a) ℓ P ↔ P a ℓ := Iff.rfl
theorem tri_bind {f : α → Below slots Γ β} {Q : β → Trace slots Γ → Prop} :
    Tri ans D C (p >>= f) ℓ Q ↔ Tri ans D C p ℓ fun a ℓ' => Tri ans D C (f a) ℓ' Q := by
  show Tri ans D C (p.bind f) ℓ Q ↔ _
  induction p generalizing ℓ with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => imp_congr_right fun _ => ih _
theorem tri_map {j : α → β} {Q : β → Trace slots Γ → Prop} : Tri ans D C (j <$> p) ℓ Q ↔ Tri ans D C p ℓ fun a => Q (j a) := tri_bind
theorem tri_call {x : Op slots Γ} {Q} : Tri ans D C (Common.call x) ℓ Q ↔ D ℓ x ∧ (C (x :: ℓ) → Q (ans x) (x :: ℓ)) := Iff.rfl
theorem tri_sample {q : PMF α} : Tri ans D C (sample q) ℓ P ↔ ∀ b ∈ q.support, P b ℓ := Iff.rfl
/-- The post may use that the trace has grown and, if it met C at the start, that it meets C. -/
theorem Tri.strengthen (h : Tri ans D C p ℓ P) (i : ∀ a ℓ', ℓ <:+ ℓ' → (C ℓ → C ℓ') → P a ℓ' → P' a ℓ') : Tri ans D C p ℓ P' := by
  induction p generalizing ℓ with
  | ret a => exact i a ℓ List.suffix_rfl id h
  | draw q k ih => exact fun b m => ih b (h b m) i
  | ask x k ih => exact ⟨h.1, fun c => ih _ (h.2 c) fun a ℓ' e k => i a ℓ' ((List.suffix_cons x ℓ).trans e) fun _ => k c⟩
theorem Tri.mono (h : Tri ans D C p ℓ P) (i : ∀ a ℓ', P a ℓ' → P' a ℓ') : Tri ans D C p ℓ P' := h.strengthen fun a ℓ' _ _ => i a ℓ'
theorem Tri.of_clean (c : C ℓ) (h : Tri ans D C p ℓ fun a ℓ' => ℓ <:+ ℓ' → C ℓ' → P a ℓ') : Tri ans D C p ℓ P :=
  h.strengthen fun _ _ e k i => i e (k c)
theorem Tri.duty (h : Tri ans D C p ℓ P) (i : ∀ ℓ x, D ℓ x → D' ℓ x) : Tri ans D' C p ℓ P := by
  induction p generalizing ℓ with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨i _ _ h.1, fun c => ih _ (h.2 c)⟩
theorem Tri.both (h : Tri ans D C p ℓ P) (h' : Tri ans D' C p ℓ P') : Tri ans (fun ℓ x => D ℓ x ∧ D' ℓ x) C p ℓ fun a ℓ' => P a ℓ' ∧ P' a ℓ' := by
  induction p generalizing ℓ with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact ⟨⟨h.1, h'.1⟩, fun c => ih _ (h.2 c) (h'.2 c)⟩
theorem Tri.and (h : Tri ans D C p ℓ P) (h' : Tri ans D C p ℓ P') : Tri ans D C p ℓ fun a ℓ' => P a ℓ' ∧ P' a ℓ' := (h.both h').duty fun _ _ => And.left
/-- The duties from one proof, and the post from both. -/
theorem Tri.add (h : Tri ans D C p ℓ P) (h' : Tri ans (fun _ _ => True) C p ℓ P') : Tri ans D C p ℓ fun a ℓ' => P a ℓ' ∧ P' a ℓ' :=
  (h.both h').duty fun _ _ => And.left
theorem Tri.free (p : Below slots Γ α) (ℓ) : Tri ans (fun _ _ => True) C p ℓ fun _ _ => True := by
  induction p generalizing ℓ with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b ℓ
  | ask x k ih => exact ⟨trivial, fun _ => ih _ _⟩
theorem Tri.exact (n : NoDraw p) : Tri ans (fun _ _ => True) C p ℓ fun a ℓ' => a = eval ans p ∧ ℓ' = asked ans p ++ ℓ := by
  induction p generalizing ℓ with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact n.elim
  | ask x k ih => exact ⟨trivial, fun _ => (ih _ (n _)).mono fun a ℓ' h => ⟨h.1, h.2.trans (by simp [asked])⟩⟩
/-- Code with no draw: the post at its value and its trace. -/
theorem Tri.of_eval (n : NoDraw p) (c : C ℓ) (d : Tri ans D C p ℓ fun _ _ => True)
    (h : C (asked ans p ++ ℓ) → P (eval ans p) (asked ans p ++ ℓ)) : Tri ans D C p ℓ P :=
  (d.add (Tri.exact n)).strengthen fun _ _ _ k ⟨_, e, e'⟩ => by subst e e'; exact h (k c)
theorem Tri.sure_of_eval (n : NoDraw p) (c : C ℓ) (h : C (asked ans p ++ ℓ) → P (eval ans p) (asked ans p ++ ℓ)) :
    Tri ans (fun _ _ => True) C p ℓ P := .of_eval n c (.free p ℓ) h
/-- A duty that all calls of the code meet on each longer trace. -/
theorem Tri.of_asked (n : NoDraw p) (d : ∀ x ∈ asked ans p, ∀ ℓ', ℓ <:+ ℓ' → D ℓ' x) : Tri ans D C p ℓ fun _ _ => True := by
  induction p generalizing ℓ with
  | ret a => trivial
  | draw q k ih => exact n.elim
  | ask x k ih => exact ⟨d x (by simp [asked]) ℓ List.suffix_rfl, fun _ => ih _ (n _) fun y m ℓ' e =>
      d y (by simp [asked, m]) ℓ' ((List.suffix_cons x ℓ).trans e)⟩
variable {A s} {g : Table slots Γ} {v}
theorem Safe.of_sure (h : Safe A s g v p ℓ fun _ _ => True) (h' : Sure A s g v p ℓ P) : Safe A s g v p ℓ P :=
  safe_iff.2 (((safe_iff.1 h).add h').mono fun _ _ => And.right)
theorem Safe.add (h : Safe A s g v p ℓ P) (h' : Sure A s g v p ℓ P') : Safe A s g v p ℓ fun a ℓ' => P a ℓ' ∧ P' a ℓ' := safe_iff.2 ((safe_iff.1 h).add h')
theorem Safe.mono (h : Safe A s g v p ℓ P) (i : ∀ a ℓ', P a ℓ' → P' a ℓ') : Safe A s g v p ℓ P' := safe_iff.2 ((safe_iff.1 h).mono i)
theorem Safe.and (h : Safe A s g v p ℓ P) (h' : Safe A s g v p ℓ P') : Safe A s g v p ℓ fun a ℓ' => P a ℓ' ∧ P' a ℓ' :=
  safe_iff.2 ((safe_iff.1 h).and (safe_iff.1 h'))
end

/-! ## Code with a shadow -/
section
variable {t : Shadow (.pairs slots) Γ} {x : Code slots Γ α} {P : α × Shadow (.pairs slots) Γ → Trace slots Γ → Prop}
  {Q : β × Shadow (.pairs slots) Γ → Trace slots Γ → Prop} {U : Unit × Shadow (.pairs slots) Γ → Trace slots Γ → Prop}
theorem code_pure (a : α) : (pure a : Code slots Γ α) t = pure (a, t) := rfl
theorem code_bind (f : α → Code slots Γ β) : (x >>= f) t = x t >>= fun r => f r.1 r.2 := rfl
theorem code_map (j : α → β) : (j <$> x) t = (fun r => (j r.1, r.2)) <$> x t := rfl
theorem code_get : (get : Code slots Γ _) t = pure (t, t) := rfl
theorem code_modify (j) : (modify j : Code slots Γ _) t = pure (⟨⟩, j t) := rfl
theorem code_op (y : Op slots Γ) : op y t = .ask y fun r => .ret (r, t) := rfl
theorem code_discard : (discard x) t = (fun r => ((), r.2)) <$> x t := rfl
theorem code_ite (c : Prop) [Decidable c] (y : Code slots Γ α) : (if c then x else y) t = if c then x t else y t := by split_ifs <;> rfl
theorem code_elim (o : Option β) (y : β → Code slots Γ α) : (o.elim x y) t = o.elim (x t) fun b => y b t := by cases o <;> rfl
theorem tri_codePure {a : α} : Tri ans D C ((pure a : Code slots Γ α) t) ℓ P ↔ P (a, t) ℓ := Iff.rfl
theorem tri_codeBind {f : α → Code slots Γ β} : Tri ans D C ((x >>= f) t) ℓ Q ↔ Tri ans D C (x t) ℓ fun r ℓ' => Tri ans D C (f r.1 r.2) ℓ' Q := tri_bind
theorem tri_codeMap {j : α → β} : Tri ans D C ((j <$> x) t) ℓ Q ↔ Tri ans D C (x t) ℓ fun r => Q (j r.1, r.2) := tri_bind
theorem tri_discard : Tri ans D C (discard x t) ℓ U ↔ Tri ans D C (x t) ℓ fun r => U ((), r.2) := tri_bind
theorem tri_get {P} : Tri ans D C ((get : Code slots Γ _) t) ℓ P ↔ P (t, t) ℓ := Iff.rfl
theorem tri_modify {j} : Tri ans D C ((modify j : Code slots Γ _) t) ℓ U ↔ U ((), j t) ℓ := Iff.rfl
theorem tri_op {y : Op slots Γ} {P} : Tri ans D C (op y t) ℓ P ↔ D ℓ y ∧ (C (y :: ℓ) → P (ans y, t) (y :: ℓ)) := Iff.rfl
theorem tri_mark {e} : Tri ans D C (mark e t) ℓ U ↔ D ℓ (.mark e) ∧ (C (.mark e :: ℓ) → U ((), t) (.mark e :: ℓ)) := Iff.rfl
theorem tri_check {c} : Tri ans D C (check c t) ℓ U ↔ D ℓ (.check c) ∧ (C (.check c :: ℓ) → U ((), t) (.check c :: ℓ)) := Iff.rfl
theorem tri_ite {c : Prop} [Decidable c] {y : Code slots Γ α} :
    Tri ans D C ((if c then x else y) t) ℓ P ↔ (c → Tri ans D C (x t) ℓ P) ∧ (¬ c → Tri ans D C (y t) ℓ P) := by split_ifs with h <;> simp [h]
theorem tri_elim {o : Option β} {y : β → Code slots Γ α} :
    Tri ans D C ((o.elim x y) t) ℓ P ↔ (o = none → Tri ans D C (x t) ℓ P) ∧ ∀ b, o = some b → Tri ans D C (y b t) ℓ P := by cases o <;> simp
/-- A loop with an invariant that may read the number of the pass and the values so far. -/
theorem tri_each {n : ℕ} {f : Fin n → Code slots Γ α} (I : ℕ → Shadow (.pairs slots) Γ → Trace slots Γ → Prop) (R : Fin n → α → Prop)
    (step : ∀ i : Fin n, ∀ t ℓ, I i t ℓ → Tri ans D C (f i t) ℓ fun r ℓ' => R i r.1 ∧ I (i + 1) r.2 ℓ') (h : I 0 t ℓ) :
    Tri ans D C (each n f t) ℓ fun r ℓ' => (∀ i, R i (r.1 i)) ∧ I n r.2 ℓ' := by
  induction n generalizing I t ℓ with
  | zero => exact ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    refine tri_codeBind.2 ((step 0 t ℓ h).mono fun r ℓ' e => tri_codeBind.2 ?_)
    refine (ih (fun m => I (m + 1)) (fun i => R i.succ) (fun i => step i.succ) e.2).mono fun r' ℓ'' e' => ⟨fun i => ?_, e'.2⟩
    cases i using Fin.cases; exacts [e.1, e'.1 _]
theorem tri_forM {l : List ι} {f : ι → Code slots Γ Unit} (I : List ι → Shadow (.pairs slots) Γ → Trace slots Γ → Prop)
    (step : ∀ i l' t ℓ, (i :: l') <:+ l → I (i :: l') t ℓ → Tri ans D C (f i t) ℓ fun r ℓ' => I l' r.2 ℓ') (h : I l t ℓ) :
    Tri ans D C (l.forM f t) ℓ fun r ℓ' => I [] r.2 ℓ' := by
  induction l generalizing t ℓ with
  | nil => exact h
  | cons i l ih => exact tri_codeBind.2 ((step i l t ℓ List.suffix_rfl h).mono fun r ℓ' e =>
      ih (fun j l' t ℓ m => step j l' t ℓ (m.trans (List.suffix_cons i l))) e)
end

/-! ## Code that may refuse -/
section
variable {t : Shadow (.pairs slots) Γ} {x : OptionT (Code slots Γ) α} {P : Option α × Shadow (.pairs slots) Γ → Trace slots Γ → Prop}
  {Q : Option β × Shadow (.pairs slots) Γ → Trace slots Γ → Prop}
theorem tri_optionBind {f : α → OptionT (Code slots Γ) β} : Tri ans D C ((x >>= f).run t) ℓ Q ↔
    Tri ans D C (x.run t) ℓ fun r ℓ' => r.1.elim (Q (none, r.2) ℓ') fun a => Tri ans D C ((f a).run r.2) ℓ' Q :=
  tri_bind.trans ⟨fun h => h.mono fun | (none, _), _, h | (some _, _), _, h => h, fun h => h.mono fun | (none, _), _, h | (some _, _), _, h => h⟩
theorem tri_optionPure {a : α} : Tri ans D C ((pure a : OptionT (Code slots Γ) α).run t) ℓ P ↔ P (some a, t) ℓ := Iff.rfl
theorem tri_fail : Tri ans D C ((failure : OptionT (Code slots Γ) α).run t) ℓ P ↔ P (none, t) ℓ := Iff.rfl
theorem tri_needRun {o : Option α} : Tri ans D C ((need o : OptionT (Code slots Γ) α).run t) ℓ P ↔ P (o, t) ℓ := Iff.rfl
theorem tri_need {o : Option α} {f : α → OptionT (Code slots Γ) β} : Tri ans D C ((need o >>= f).run t) ℓ Q ↔
    (o = none → Q (none, t) ℓ) ∧ ∀ a, o = some a → Tri ans D C ((f a).run t) ℓ Q := by
  rw [tri_optionBind, tri_needRun]; cases o <;> simp
theorem tri_test {c : Prop} {f : Unit → OptionT (Code slots Γ) β} : Tri ans D C ((test c >>= f).run t) ℓ Q ↔
    (¬ c → Q (none, t) ℓ) ∧ (c → Tri ans D C ((f ()).run t) ℓ Q) := by
  rw [test, tri_need]; by_cases h : c <;> simp [h, Unique.forall_iff]
theorem tri_lift {y : Code slots Γ α} : Tri ans D C ((OptionT.lift y).run t) ℓ P ↔ Tri ans D C (y t) ℓ fun r => P (some r.1, r.2) := tri_bind
theorem tri_liftBind {y : Code slots Γ α} {f : α → OptionT (Code slots Γ) β} : Tri ans D C ((OptionT.lift y >>= f).run t) ℓ Q ↔
    Tri ans D C (y t) ℓ fun r ℓ' => Tri ans D C ((f r.1).run r.2) ℓ' Q := tri_optionBind.trans tri_lift
theorem tri_mk {y : Code slots Γ (Option α)} : Tri ans D C ((OptionT.mk y).run t) ℓ P ↔ Tri ans D C (y t) ℓ P := Iff.rfl
theorem tri_orElse {s : σ} {y : OptionT (Code slots Γ) (α × σ)} {P} : Tri ans D C (orElse s y t) ℓ P ↔
    Tri ans D C (y.run t) ℓ fun r => P (r.1.elim (none, s) fun a => (some a.1, a.2), r.2) := tri_bind
end
end Ogive.Pairs.Sym
